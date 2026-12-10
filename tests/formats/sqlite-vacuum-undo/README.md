# SQLite rollback tests

Run from the repository root with the pinned Lean toolchain, Python 3
and a C compiler. The script builds the Lean undo encoder with warnings
as errors and checks the source ID of the bundled SQLite 3.54.1 shell.

```sh
python3 -I tests/formats/sqlite-vacuum-undo/check.py --unix
```

Without `--unix`, the script checks hot-journal recovery for five damaged
images at each of three page sizes. With `--unix`, it also creates disposable
files and exercises the following sequence under an exclusive POSIX record
lock. The original and replacement come from stock SQLite before and after
plain VACUUM. Lean supplies the undo bytes.

1. Compare the locked file with the preimage. An existing SQLite read
   transaction prevents lock acquisition. A stale preimage prevents writes.
2. Write the journal with its first 12 bytes zeroed. Sync the body and
   directory before activating and syncing the magic and record count.
3. Overwrite, truncate and sync the database. Keep the active journal on
   failure so SQLite can replay it when the lock is released.
4. Unlink the journal and sync the directory. Failure of the last sync
   leaves the replacement visible with uncertain persistence.

The test writes actual short prefixes. Other injected faults stop just
before the named call. A separate SQLite process must be blocked while
the lock is held. After release, the test checks integrity, the inode,
exact file bytes and, for recovery, VFS writes and syncs.

This experiment leaves the OS running. It does not model a failed device,
lost caches, torn sectors, a live pager or other VFS implementations.
It takes the entire [Unix lock range](../../../Silmaril/Formats/Sqlite/Locking/Defs.lean)
at once. The test exposes no command to update a caller-supplied database.
