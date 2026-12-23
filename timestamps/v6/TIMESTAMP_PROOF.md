# Cryptographic Timestamp Proof — paper_brocard-factorial-powers (v6)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_brocard-factorial-powers (v6)`
- **Proof Package Generated:** `2026-12-23 00:28:25 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `3836fa60e4cf09acf4d1131f5374c525499783383fe98533962b02d9b77ef9d3`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 00:28:19 UTC** (signed by DigiCert, serial `0xE20BDAC285426BEFA16144EC0229CB1B`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 00:28 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `brocard_problem_solved_v6.pdf` | 676,718 | `4e40f71431380e6ac16c8ed71195b3e0ac70be3c8c579270b2a455fff26f79e9` |
| `brocard_problem_solved_v6.tex` | 95,255 | `47f7d5a6a51a79f83c309b36d8997fcaab4bfe73a3c9b3a0f3bd4c89bbc28595` |
| `brocard_problem_solved_v6_source.zip` | 30,029 | `3e961508a7ce0198ea133b319b99e97867989fb45c4f6bb3bfd92bb65223e4d6` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `3836fa60e4cf09acf4d1131f5374c525499783383fe98533962b02d9b77ef9d3`) at **`2026-12-23 00:28:19 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `brocard_problem_solved_v6.pdf.tsr` certifies `brocard_problem_solved_v6.pdf` (SHA-256 `4e40f71431380e6ac16c8ed71195b3e0ac70be3c8c579270b2a455fff26f79e9`) at **`2026-12-23 00:28:19 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `3836fa60e4cf09acf4d1131f5374c525499783383fe98533962b02d9b77ef9d3`) — **Pending Bitcoin confirmation — submitted 2026-12-23 00:28 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `brocard_problem_solved_v6.pdf.ots` certifies `brocard_problem_solved_v6.pdf` (SHA-256 `4e40f71431380e6ac16c8ed71195b3e0ac70be3c8c579270b2a455fff26f79e9`) — **Pending Bitcoin confirmation — submitted 2026-12-23 00:28 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25547727
- **GitHub:** https://github.com/david44hello/paper_brocard-factorial-powers/tree/v6
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25547727`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_brocard-factorial-powers/tree/v6`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_brocard-factorial-powers`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_brocard-factorial-powers (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `brocard_problem_solved_v6.pdf` and `brocard_problem_solved_v6.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
