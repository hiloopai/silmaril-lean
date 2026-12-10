# Lake-tracked DASL JSON snapshot

`Snapshot.lean` captures `source.json`. The binary `input_file` in the
snapshot library's `needs` makes Lake rebuild it after an edit to the file.
`Manifest.lean` records the expected bytes of this small fixture. Its two
kernel checks cover both the input length and exact contents, including LF.
It imports the snapshot body so it can check a source window. Ordinary
path consumers can use the public certificates.

From the repository root:

```sh
python3 -I scripts/dasl-json/tracked/check.py
```

The replay builds in a temporary workspace, changes `null` to `true` at the
same byte length, and checks that the stale manifest fails while the new
Boolean fact succeeds. Updating the manifest makes it pass. Reverting only
the manifest reproduces the mismatch. This checks the capture and build
boundary. The byte literal is an expectation supplied by the example.

[Source binding and path API](../../../docs/projects/formats/dasl-json.md)
