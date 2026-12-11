# In-memory VACUUM INTO

[Model.run](Defs.lean) executes the [detached protocol](../README.md)
at `8ce14cc65fbf023a8e21da04a5e389b2808ffcb5`. Inputs are the bytes
of main after the PRAGMAs, destination presence, a competing source
lock and autocommit. The request is fixed to INTO 'out', INCREMENTAL
and 1024-byte pages. The existing builder checks the 512-byte NONE
source and canonical singleton STRICT WITHOUT ROWID profile.

## Object and effect boundaries

The [typed VFS](../../../Spec/Vfs/Defs.lean) has a store of optional
byte lists by VFS name and path. Two independent objects and two names
for one object can give identical read and size replies. The store has
no open, identity or lease. The [single-file backing](../../../../SqliteVfs/Defs.lean)
has generation-scoped handles within one file. It cannot establish
cross-file identity or a namespace lifetime.

Here two distinct object slots suffice. Main is an immutable byte
object. Opening the target retains its existing empty image or
allocates an empty image in the vacant slot. Only the target slot
carries a [publication world](../../Publication/Model/Defs.lean).
`bindings` characterizes name resolution for the whole namespace.
Each present object has one name. Linking, replacement of an object,
key reuse and interference during execution are outside this instance.
The publisher's stamp versions the image within the target slot.

## Checked observations

The [theorems](Thms.lean) describe a single run.

- A transaction stops before open, returning no opened world. After
  open the free VFS size probe returns zero and leaves the store
  unchanged. The snapshot is taken directly from the selected object.
  `source_read` relates any free source read to that same byte image.
- `acquire` checks each successful upgrade against the per-file
  [rollback lock rules](../../../../../Formats/Sqlite/Locking/Defs.lean).
  A second process holding PENDING or EXCLUSIVE on main blocks SHARED.
  `created_busy` gives the absent prior, present empty result and
  untouched publication world. The destination is uncontended.
- On success, open, source grant, exclusive writer entry and
  acknowledgment are observations 0 through 3. Writer entry summarizes
  four legal upgrades. The model keeps acquired locks through the
  acknowledgment. It does not simulate unlock or close.
- The session publisher supplies the attempt, reply and before/after
  images. `publication` proves agreement with its log and acknowledgment
  law. `Success.rely` derives the protocol's interval facts.
  `Success.delivered` applies `Installed.replay` to identify the exact
  bytes in the projected store. `succeeds` requires only autocommit,
  a successful modeled source acquisition and successful preparation.

No caller supplies a host trace, receipt or proof of stability. A live
adapter would need scoped handles that authenticate object identity,
snapshot and access through acknowledgment. No filesystem, SQL route,
atomicity, sync, cleanup or durability guarantee is implemented here.

## Reproduce

Use the saved 480-row `seed` from the [SQLite 3.54.1 control](../../../../../../tests/formats/sqlite-vacuum/into_protocol.py).
The [driver](../../../../../../tests/formats/sqlite-vacuum/IntoModel.lean)
takes only fixture bytes on stdin and returns the installed bytes on
stdout. It checks both origins, BUSY, transaction priority, failed
preparation, the log, typed reads and replay.

```sh
set -euo pipefail
lake build --wfail Silmaril.Machine.SQLite.Session.VacuumInto.Model.Thms
test "$(sha256sum < seed | cut -d' ' -f1)" = 5a1874ea88536ec9f9078d57a2d7d4a41a4daae8469ec29ba47c5811dc9b5b29
digest=$(lake env lean -DwarningAsError=true --run tests/formats/sqlite-vacuum/IntoModel.lean < seed | sha256sum)
test "${digest%% *}" = 4ad8af3f6708edc57ca95ab2d63f18e758edf47c63d48bc6592a525bbe890f4f
```

Stock also succeeded with a multiply linked empty destination in the
separate Unix controls. That case is outside this model. The
[stock and native hashes](../../../../../../tests/formats/sqlite-vacuum/clustered.py)
differ. The replay theorem concerns the installed native candidate.
