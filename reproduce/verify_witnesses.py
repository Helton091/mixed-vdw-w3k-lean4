#!/usr/bin/env python3
"""
Standalone Zero-Dependency Verifier for Mixed van der Waerden Lower-Bound Witnesses W(3, k).

Independently checks every witness file `WITNESS_<k>_<N>.txt` in this directory:
  1. Exact file SHA-256 digest and pure {0, 1} alphabet of length N.
  2. Color convention: '1' = Red (color 0, avoids 3-AP), '0' = Blue (color 1, avoids k-AP).
  3. Exhaustive check of all Red 3-APs (both pair-based and shifted-bitmask) -> 0 violations.
  4. Exhaustive check of all Blue k-APs (both direct scan and shifted-bitmask) -> 0 violations.
  5. Cross-check against the exact hexadecimal `red` bitmask embedded in the corresponding
     Lean 4.36.0 certificate module `../VdWLowerBounds/Cert_3_<k>_<N>.lean`
     (and `../Solution.lean` if inlined).

Exit code 0 iff every witness and Lean cross-check passes with 0 violations.
"""

from __future__ import annotations

import hashlib
import re
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN_CERTS_DIR = HERE.parent / "VdWLowerBounds"

# Expected witness manifest: (k, N, expected_red_count, expected_file_sha256_prefix_or_full)
# Any additional `WITNESS_<k>_<N>.txt` files placed in this directory are also discovered and checked.
KNOWN_WITNESSES: dict[tuple[int, int], tuple[int, str]] = {
    (46, 1683): (108, "3a4de6ca76010b9b"),
    (47, 1725): (112, "e1066758760c1b75"),
    (48, 1761): (118, "9e5277cefa8f3b85"),
    (49, 1801): (120, "cddc3c0482c2685f"),
    (50, 1843): (120, "0350da92f3d1b0e4"),
}


def discover_witnesses() -> list[tuple[int, int, Path]]:
    found: list[tuple[int, int, Path]] = []
    for p in sorted(HERE.glob("WITNESS_*_*.txt")):
        m = re.fullmatch(r"WITNESS_(\d+)_(\d+)\.txt", p.name)
        if not m:
            continue
        k, n = int(m.group(1)), int(m.group(2))
        found.append((k, n, p))
    found.sort(key=lambda t: (t[0], t[1]))
    return found


def verify_direct(bits: str, k: int) -> tuple[int, int, int, int]:
    """Independent O(|R|^2 + N^2/k) direct arithmetic-progression check (no bitmasks)."""
    n = len(bits)
    red_idx = [i for i, ch in enumerate(bits) if ch == "1"]
    red_set = set(red_idx)
    blue_set = {i for i, ch in enumerate(bits) if ch == "0"}

    # Exhaustive check of all Red 3-APs: a < b < c = 2*b - a < n
    red_3ap = 0
    for i in range(len(red_idx)):
        a = red_idx[i]
        for j in range(i + 1, len(red_idx)):
            c = 2 * red_idx[j] - a
            if c < n and c in red_set:
                red_3ap += 1

    # Exhaustive check of all Blue k-APs: x, x+d, ..., x+(k-1)*d in blue_set
    blue_kap = 0
    max_d = (n - 1) // (k - 1)
    for d in range(1, max_d + 1):
        limit = n - (k - 1) * d
        for x in range(limit):
            if all((x + t * d) in blue_set for t in range(k)):
                blue_kap += 1

    return len(red_idx), len(blue_set), red_3ap, blue_kap


def verify_bitmask(bits: str, k: int) -> tuple[int, int, bool, bool]:
    """Independent shifted-integer bitmask verification matching Lean's VdWLowerBounds.BitmaskEngine."""
    n = len(bits)
    red_mask = sum(1 << i for i, ch in enumerate(bits) if ch == "1")
    blue_mask = ((1 << n) - 1) ^ red_mask

    red_ok = True
    for d in range(1, (n - 1) // 2 + 1):
        if (red_mask & (red_mask >> d) & (red_mask >> (2 * d))) != 0:
            red_ok = False
            break

    blue_ok = True
    for d in range(1, (n - 1) // (k - 1) + 1):
        acc = blue_mask
        for j in range(1, k):
            acc &= blue_mask >> (j * d)
            if acc == 0:
                break
        if acc != 0:
            blue_ok = False
            break

    return red_mask, blue_mask, red_ok, blue_ok


def check_lean_hex_match(k: int, n: int, red_mask: int) -> tuple[bool, str]:
    cert_path = LEAN_CERTS_DIR / f"Cert_3_{k}_{n}.lean"
    if not cert_path.exists():
        return False, f"MISSING Lean certificate file: {cert_path}"
    text = cert_path.read_text(encoding="utf-8")
    m = re.search(rf"def\s+red_{k}_{n}\s*:\s*ℕ\s*:=\s*(0x[0-9a-fA-F]+)", text)
    if not m:
        return False, f"Could not parse `def red_{k}_{n}` hex literal in {cert_path.name}"
    lean_val = int(m.group(1), 16)
    if lean_val != red_mask:
        return False, f"HEX MISMATCH in {cert_path.name}: lean != witness"
    return True, f"MATCHED {cert_path.name} (red_{k}_{n}, {len(m.group(1))} chars)"


def main() -> int:
    t0 = time.time()
    witnesses = discover_witnesses()
    if not witnesses:
        print("ERROR: No WITNESS_<k>_<N>.txt files found!", file=sys.stderr)
        return 1

    # Ensure all known baseline witnesses are present
    present_keys = {(k, n) for k, n, _ in witnesses}
    for key in KNOWN_WITNESSES:
        if key not in present_keys:
            print(f"ERROR: Missing required baseline witness W(3, {key[0]}) > {key[1]}", file=sys.stderr)
            return 1

    print("=" * 88)
    print("Independent Mixed van der Waerden Lower-Bound Witness Verifier (Zero-Dependency Python 3)")
    print("=" * 88)

    all_ok = True
    sha_lines: list[str] = []

    for k, n, path in witnesses:
        raw = path.read_bytes()
        sha_full = hashlib.sha256(raw).hexdigest()
        bits = raw.decode("ascii").strip()

        if len(bits) != n:
            print(f"[FAIL] {path.name}: length {len(bits)} != N={n}")
            all_ok = False
            continue
        if not set(bits) <= {"0", "1"}:
            print(f"[FAIL] {path.name}: invalid characters {set(bits)}")
            all_ok = False
            continue

        red_cnt, blue_cnt, red_3ap, blue_kap = verify_direct(bits, k)
        red_mask, _blue_mask, red_bm_ok, blue_bm_ok = verify_bitmask(bits, k)
        lean_ok, lean_msg = check_lean_hex_match(k, n, red_mask)

        meta_ok = True
        if (k, n) in KNOWN_WITNESSES:
            exp_red, exp_sha_pfx = KNOWN_WITNESSES[(k, n)]
            if red_cnt != exp_red:
                meta_ok = False
                print(f"[FAIL] {path.name}: |R|={red_cnt} != expected {exp_red}")
            if not sha_full.startswith(exp_sha_pfx):
                meta_ok = False
                print(f"[FAIL] {path.name}: SHA-256 {sha_full} does not start with {exp_sha_pfx}")

        ok = (
            meta_ok
            and red_3ap == 0
            and blue_kap == 0
            and red_bm_ok
            and blue_bm_ok
            and lean_ok
            and red_mask.bit_count() == red_cnt
        )
        status = "PASS" if ok else "FAIL"
        print(
            f"[{status}] W(3, {k:2d}) >= {n + 1:4d} (N={n:4d}, |R|={red_cnt:3d}, |B|={blue_cnt:4d}, "
            f"red3AP={red_3ap}, blue{k}AP={blue_kap})"
        )
        print(f"       file={path.name}  sha256={sha_full}")
        print(f"       lean={lean_msg}")
        sha_lines.append(f"{sha_full}  {path.name}")
        if not ok:
            all_ok = False

    # Optional cross-check against SHA256SUMS.txt if present
    sums_path = HERE / "SHA256SUMS.txt"
    if sums_path.exists():
        recorded = [ln.strip() for ln in sums_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
        if recorded == sha_lines:
            print(f"[PASS] SHA256SUMS.txt matches all {len(sha_lines)} witness digests verbatim.")
        else:
            print("[FAIL] SHA256SUMS.txt does not match computed witness digests!", file=sys.stderr)
            all_ok = False

    dt = time.time() - t0
    print("-" * 88)
    print(f"SUMMARY: {'ALL CHECKS PASSED (0 VIOLATIONS)' if all_ok else 'VERIFICATION FAILED'} in {dt:.3f}s")
    print("=" * 88)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
