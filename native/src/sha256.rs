//! SHA-256 (FIPS 180-4), in-crate so the engine needs no dependency for it: the strict whitelist (hygiene.rs)
//! names legacy proofs files by their SHA-256, and `pente proofs-mode` prints the same digest `sha256sum` does.
//! The NIST test vectors, a 10^6-byte message fed in odd chunk sizes, and (an ignored test) a message longer than
//! 2^32 bits check it; the message length is a u64 count of bytes, encoded as `len * 8` (u64, big-endian) in the
//! padding.
use std::io::Read;

const H0: [u32; 8] = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];

const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

/// An incremental SHA-256: `update` with the message in any pieces, then `finish`.
#[derive(Clone)]
pub struct Sha256 {
    state: [u32; 8],
    buf: [u8; 64],
    nbuf: usize,
    /// message bytes so far
    len: u64,
}

impl Default for Sha256 {
    fn default() -> Sha256 {
        Sha256::new()
    }
}

/// The padding's length field for a message of `len` bytes: its length in bits, u64 big-endian (FIPS 180-4 5.1.1).
#[inline]
fn length_field(len: u64) -> [u8; 8] {
    len.wrapping_mul(8).to_be_bytes()
}

impl Sha256 {
    pub fn new() -> Sha256 {
        Sha256 { state: H0, buf: [0; 64], nbuf: 0, len: 0 }
    }

    fn compress(state: &mut [u32; 8], block: &[u8]) {
        let mut w = [0u32; 64];
        for (i, c) in block.chunks_exact(4).enumerate() {
            w[i] = u32::from_be_bytes([c[0], c[1], c[2], c[3]]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ (!e & g);
            let t1 = h.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        for (s, v) in state.iter_mut().zip([a, b, c, d, e, f, g, h]) {
            *s = s.wrapping_add(v);
        }
    }

    pub fn update(&mut self, mut data: &[u8]) {
        self.len = self.len.wrapping_add(data.len() as u64);
        if self.nbuf > 0 {
            let k = (64 - self.nbuf).min(data.len());
            self.buf[self.nbuf..self.nbuf + k].copy_from_slice(&data[..k]);
            self.nbuf += k;
            data = &data[k..];
            if self.nbuf < 64 {
                return;
            }
            let block = self.buf;
            Sha256::compress(&mut self.state, &block);
            self.nbuf = 0;
        }
        let mut blocks = data.chunks_exact(64);
        for b in &mut blocks {
            Sha256::compress(&mut self.state, b);
        }
        let rest = blocks.remainder();
        self.buf[..rest.len()].copy_from_slice(rest);
        self.nbuf = rest.len();
    }

    pub fn finish(mut self) -> [u8; 32] {
        let lf = length_field(self.len);
        // 0x80, zeros to 56 mod 64, then the length field (`update` would count the padding into `len`: written
        // through the buffer directly)
        let mut pad = [0u8; 72];
        pad[0] = 0x80;
        let n = if self.nbuf < 56 { 56 - self.nbuf } else { 120 - self.nbuf };
        let len = self.len;
        self.update(&pad[..n]);
        self.update(&lf);
        debug_assert_eq!(self.nbuf, 0);
        self.len = len;
        let mut out = [0u8; 32];
        for (o, s) in out.chunks_exact_mut(4).zip(self.state) {
            o.copy_from_slice(&s.to_be_bytes());
        }
        out
    }
}

/// The SHA-256 of `data`.
pub fn digest(data: &[u8]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(data);
    h.finish()
}

/// The SHA-256 of everything `r` yields (read in 1 MB pieces).
pub fn of_reader(mut r: impl Read) -> std::io::Result<[u8; 32]> {
    let mut h = Sha256::new();
    let mut buf = vec![0u8; 1 << 20];
    loop {
        let k = r.read(&mut buf)?;
        if k == 0 {
            return Ok(h.finish());
        }
        h.update(&buf[..k]);
    }
}

/// The SHA-256 of the file at `path` (what `sha256sum` prints for it).
pub fn file(path: &str) -> std::io::Result<[u8; 32]> {
    of_reader(std::fs::File::open(path)?)
}

/// A digest as 64 lowercase hex digits.
pub fn hex(d: &[u8; 32]) -> String {
    d.iter().map(|b| format!("{b:02x}")).collect()
}

/// 64 hex digits (either case) as a digest.
pub fn parse_hex(s: &str) -> Option<[u8; 32]> {
    if s.len() != 64 || !s.bytes().all(|c| c.is_ascii_hexdigit()) {
        return None;
    }
    let mut d = [0u8; 32];
    for (i, b) in d.iter_mut().enumerate() {
        *b = u8::from_str_radix(&s[2 * i..2 * i + 2], 16).ok()?;
    }
    Some(d)
}

/// A reader that passes everything it reads through to a hasher (`Table::load_proofs_with` hashes an untagged
/// file during its first pass instead of reading it a third time).
pub struct Tee<'a, R: Read> {
    pub inner: &'a mut R,
    pub hash: &'a mut Sha256,
}

impl<R: Read> Read for Tee<'_, R> {
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        let k = self.inner.read(buf)?;
        self.hash.update(&buf[..k]);
        Ok(k)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const MILLION_A: &str = "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0";

    /// FIPS 180-4 / NIST CAVS example messages.
    #[test]
    fn nist_vectors() {
        assert_eq!(hex(&digest(b"")), "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
        assert_eq!(hex(&digest(b"abc")), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
        assert_eq!(hex(&digest(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")), "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1");
        assert_eq!(
            hex(&digest(b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu")),
            "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"
        );
        let a = vec![b'a'; 1_000_000];
        assert_eq!(hex(&digest(&a)), MILLION_A);
    }

    /// The same digest whatever the pieces `update` gets (chunk sizes cycling 1..=130 cross every block boundary).
    #[test]
    fn chunked_updates() {
        let a = vec![b'a'; 1_000_000];
        let mut h = Sha256::new();
        let (mut i, mut k) = (0usize, 1usize);
        while i < a.len() {
            let e = (i + k).min(a.len());
            h.update(&a[i..e]);
            i = e;
            k = k % 130 + 1;
        }
        assert_eq!(hex(&h.finish()), MILLION_A);
        // messages of every length around the padding boundaries agree between one-shot and byte-wise feeding
        for n in 0..200usize {
            let m: Vec<u8> = (0..n).map(|i| (i * 7 + 3) as u8).collect();
            let mut h = Sha256::new();
            for b in &m {
                h.update(std::slice::from_ref(b));
            }
            assert_eq!(h.finish(), digest(&m), "length {n}");
        }
    }

    /// The length field is the bit length as a u64, so messages of 2^29 bytes or more (2^32 bits) keep their high bits.
    #[test]
    fn length_field_is_64_bits() {
        assert_eq!(length_field(3), [0, 0, 0, 0, 0, 0, 0, 24]);
        assert_eq!(length_field((1 << 29) + 3), [0, 0, 0, 1, 0, 0, 0, 24]);
        assert_eq!(length_field(4_546_968_902), (4_546_968_902u64 * 8).to_be_bytes());
    }

    #[test]
    fn file_hex_and_parse() {
        let dir = std::env::temp_dir().join(format!("pente-sha-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let p = dir.join("x.bin");
        let data: Vec<u8> = (0..3_000_017u32).map(|i| (i ^ (i >> 7)) as u8).collect();
        std::fs::write(&p, &data).unwrap();
        let d = file(p.to_str().unwrap()).unwrap();
        assert_eq!(d, digest(&data));
        let h = hex(&d);
        assert_eq!(h.len(), 64);
        assert!(h.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c)));
        assert_eq!(parse_hex(&h), Some(d));
        assert_eq!(parse_hex(&h.to_uppercase()), Some(d));
        assert_eq!(parse_hex(&h[1..]), None);
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// A message longer than 2^32 bits (2^29 + 3 bytes of a fixed pattern, in odd-sized pieces) against the digest
    /// `sha256sum` / Python's hashlib give for the same bytes. Ignored by default (512 MB of hashing): run with
    /// `cargo test --release --lib sha256 -- --ignored`.
    #[test]
    #[ignore]
    fn longer_than_2_pow_32_bits() {
        // the pattern: a 1 MiB block of x -> (x * 2654435761) >> 13, low byte, repeated; then 3 bytes 1, 2, 3
        let block: Vec<u8> = (0..1u64 << 20).map(|x| ((x.wrapping_mul(2_654_435_761) >> 13) & 0xff) as u8).collect();
        let mut h = Sha256::new();
        let mut piece = 1usize;
        for _ in 0..512 {
            let mut i = 0;
            while i < block.len() {
                let e = (i + piece).min(block.len());
                h.update(&block[i..e]);
                i = e;
                piece = piece * 3 % 100_003 + 1;
            }
        }
        h.update(&[1, 2, 3]);
        assert_eq!(hex(&h.finish()), LONG_DIGEST);
    }
    /// Python: hashlib.sha256() over the same bytes (see `longer_than_2_pow_32_bits`)
    const LONG_DIGEST: &str = "9440d77a3cebeec9136b5dd67f02a2475bad348cea5e680a53bba78ce9abecce";
}
