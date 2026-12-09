#!/usr/bin/env python3
"""
Measure file-size distribution of an extracted SQLite source tree.

By default uses the Fossil manifest F-record list (the tracked file set),
which excludes the three Fossil export metadata files not in F records:
  manifest (192,242 B), manifest.tags (66 B), manifest.uuid (65 B).

Usage:
  python3 -I scripts/hdd-bench/sqlite-source-sizes/measure-sqlite-src.py <src-dir>

Options:
  --all-archive    Include all files found on disk (not just F-listed).
  --exclude-fuzz   Exclude test/*.db binary fuzz database files.
  --buckets N,...  Comma-separated bucket boundaries (default: 0,512,4096,32768,131072,1048576).
  --verify         Verify manifest per-file checksums (slow for large trees).
"""
import sys, os, hashlib, argparse, statistics


def fossil_unescape(s):
    """Decode Fossil F-record filename escaping (\\s→space, \\n→newline, \\\\→backslash)."""
    result, i = [], 0
    while i < len(s):
        if s[i] == '\\' and i + 1 < len(s):
            c = s[i + 1]
            if c == 's':
                result.append(' '); i += 2; continue
            elif c == 'n':
                result.append('\n'); i += 2; continue
            elif c == '\\':
                result.append('\\'); i += 2; continue
        result.append(s[i]); i += 1
    return ''.join(result)


def parse_manifest(src_dir):
    """Return list of (name, sha, perm) from the Fossil manifest F records."""
    manifest_path = os.path.join(src_dir, 'manifest')
    if not os.path.exists(manifest_path):
        return None
    entries = []
    with open(manifest_path, 'r', encoding='utf-8', errors='replace') as f:
        for line in f:
            line = line.rstrip('\n')
            if not line.startswith('F '):
                continue
            parts = line[2:].split(' ')
            name = fossil_unescape(parts[0])
            sha = parts[1] if len(parts) > 1 else ''
            perm = parts[2] if len(parts) > 2 else ''
            entries.append((name, sha, perm))
    return entries


def verify_checksums(src_dir, entries):
    """Verify file content against manifest hashes. Returns (ok, fail, missing)."""
    ok = fail = missing = 0
    for name, sha, _perm in entries:
        path = os.path.join(src_dir, name)
        if not os.path.exists(path):
            missing += 1; continue
        with open(path, 'rb') as fh:
            content = fh.read()
        if len(sha) == 40:
            computed = hashlib.sha1(content).hexdigest()
        elif len(sha) == 64:
            computed = hashlib.sha3_256(content).hexdigest()
        else:
            fail += 1; continue
        if computed.lower() == sha.lower():
            ok += 1
        else:
            fail += 1
    return ok, fail, missing


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('src_dir', help='Extracted SQLite source directory')
    ap.add_argument('--all-archive', action='store_true',
                    help='Include all files on disk, not just F-listed')
    ap.add_argument('--exclude-fuzz', action='store_true',
                    help='Exclude test/*.db binary fuzz database files')
    ap.add_argument('--buckets', default='0,512,4096,32768,131072,1048576',
                    help='Comma-separated bucket lower bounds (default: %(default)s)')
    ap.add_argument('--verify', action='store_true',
                    help='Verify per-file manifest checksums')
    args = ap.parse_args()

    bounds = sorted(int(x) for x in args.buckets.split(','))
    bounds_ext = bounds + [float('inf')]

    # Determine file list
    if args.all_archive:
        # All regular files on disk
        files = []
        for root, dirs, fnames in os.walk(args.src_dir):
            dirs.sort()
            for fname in sorted(fnames):
                p = os.path.join(root, fname)
                if not os.path.islink(p):
                    if args.exclude_fuzz and fname.endswith('.db') and '/test/' in p:
                        continue
                    files.append(os.path.getsize(p))
        print(f'Source: all archive files (--all-archive)')
    else:
        # F-listed files only
        manifest_entries = parse_manifest(args.src_dir)
        if manifest_entries is None:
            print('ERROR: manifest not found; use --all-archive', file=sys.stderr)
            sys.exit(1)

        if args.verify:
            ok, fail, missing = verify_checksums(args.src_dir, manifest_entries)
            status = 'ALL PASS' if fail == 0 and missing == 0 else f'OK={ok} FAIL={fail} MISSING={missing}'
            print(f'Checksum verification: {status}')

        sha1_count = sum(1 for _, h, _ in manifest_entries if len(h) == 40)
        sha3_count = sum(1 for _, h, _ in manifest_entries if len(h) == 64)
        regular = sum(1 for _, _, p in manifest_entries if p == '')
        executable = sum(1 for _, _, p in manifest_entries if p == 'x')
        symlinks = sum(1 for _, _, p in manifest_entries if p == 'l')
        print(f'Source: Fossil manifest F records')
        print(f'  Regular: {regular}  Executable: {executable}  Symlink: {symlinks}')
        print(f'  Hashes: SHA3-256={sha3_count}  SHA1={sha1_count}')

        files = []
        for name, _sha, _perm in manifest_entries:
            path = os.path.join(args.src_dir, name)
            if not os.path.exists(path):
                continue
            if args.exclude_fuzz and name.endswith('.db') and name.startswith('test/'):
                continue
            files.append(os.path.getsize(path))

    files.sort()
    N = len(files)
    if N == 0:
        print('No files found.'); return
    total = sum(files)

    print(f'\nFiles: {N:,}  Total bytes: {total:,}')
    print(f'min={files[0]:,}  p50={files[N//2]:,}  max={files[-1]:,}')
    print()
    print(f'{"Bucket":<22s}  {"Count":>7s}  {"% files":>7s}  {"Bytes":>14s}  {"% bytes":>8s}')
    print('-' * 68)
    for lo, hi in zip(bounds_ext, bounds_ext[1:]):
        label = (f'< {hi:,} B' if hi != float('inf') else f'>= {bounds[-1]:,} B')
        subset = [s for s in files if lo <= s < hi]
        cnt, bsum = len(subset), sum(subset)
        pf = f'{100*cnt/N:.1f}%'
        pb = f'{100*bsum/total:.2f}%'
        print(f'{label:<22s}  {cnt:>7,}  {pf:>7s}  {bsum:>14,}  {pb:>8s}')
    print()
    print('Cumulative strict thresholds:')
    for threshold in bounds[1:]:
        c = [s for s in files if s < threshold]
        pf = f'{100*len(c)/N:.1f}%'
        pb = f'{100*sum(c)/total:.2f}%'
        print(f'  < {threshold:>9,} B : {len(c):>6,} files ({pf}), {sum(c):>12,} bytes ({pb})')


if __name__ == '__main__':
    main()
