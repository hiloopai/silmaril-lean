module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models.Snapshot.Defs
import Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.Snapshot.Total
import Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.Snapshot.Tree

@[expose] public section

/-! # Agreement of the snapshot models with `storeStep` -/

namespace Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models

open Silmaril.Machine.SqliteVfs (Bytes)

variable {N : Type}

/-! ## Total blobs -/

/-- On the all-present subspace `storeStep` is `totalStep`. -/
theorem storeStep_ofTotal [DecidableEq N] (t : TotalStore N) (o : Op N) :
    storeStep (Store.ofTotal t) o = ((totalStep t o).1, Store.ofTotal (totalStep t o).2) :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.storeStep_ofTotal t o

theorem replay_ofTotal [DecidableEq N] (t : TotalStore N) (tr : Trace N) (s' : Store N) :
    Replay storeRel (Store.ofTotal t) tr s' ↔
      ∃ t', Replay totalRel t tr t' ∧ s' = Store.ofTotal t' :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.replay_ofTotal t tr s'

/-- `storeStep` never removes a file. -/
theorem storeStep_present [DecidableEq N] (s : Store N) (o : Op N) {n : N} {p : String}
    (h : s n p ≠ none) : (storeStep s o).2 n p ≠ none :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.storeStep_present s o h

/-- On an operation that names a present file, the optional and total models give the
same reply and keep agreeing on present files. -/
theorem storeStep_presentAgree [DecidableEq N] {s : Store N} {t : TotalStore N}
    (h : PresentAgree s t) (o : Op N) (ho : s o.vfsName o.path ≠ none) :
    (storeStep s o).1 = (totalStep t o).1 ∧
      PresentAgree (storeStep s o).2 (totalStep t o).2 :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.storeStep_presentAgree h o ho

/-- A log that only names files present at the start replays in the total model too. -/
theorem replay_presentAgree [DecidableEq N] {s : Store N} {t : TotalStore N}
    (h : PresentAgree s t) {tr : Trace N}
    (hp : ∀ e ∈ tr, s e.op.vfsName e.op.path ≠ none) {s' : Store N}
    (hr : Replay storeRel s tr s') : ∃ t', Replay totalRel t tr t' ∧ PresentAgree s' t' :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.replay_presentAgree h hp hr

/-! ## Path codec and trees -/

theorem encodePath_decodePath (p : String) : encodePath (decodePath p) = p :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.encodePath_decodePath p

theorem decodePath_injective {p q : String} (h : decodePath p = decodePath q) : p = q :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.decodePath_injective h

theorem decodePath_encodePath {cs : List String} (hcs : ∀ c ∈ cs, '/' ∉ c.toList)
    (hne : cs ≠ []) : decodePath (encodePath cs) = cs :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.decodePath_encodePath hcs hne

/-- Every path decodes to at least one component. -/
theorem decodePath_ne_nil (p : String) : decodePath p ≠ [] :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.decodePath_ne_nil p

/-- A file stored at the root of a tree is not observable through any path. -/
theorem ofTrees_root_file (b : Bytes) (n : N) (p : String) :
    Store.ofTrees (fun _ : N => Tree.file b) n p = none :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.ofTrees_root_file b n p

theorem Tree.lookup_modify (t : Tree) (cs cs' : List String) (g : Bytes → Bytes) :
    (t.modify cs g).lookup cs' = if cs' = cs then (t.lookup cs).map g else t.lookup cs' :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.Tree.lookup_modify t cs cs' g

/-- Observational bridge: `storeStep` on the tree view is `treeStep` then the view. -/
theorem storeStep_ofTrees [DecidableEq N] (fs : N → Tree) (o : Op N) :
    storeStep (Store.ofTrees fs) o = ((treeStep fs o).1, Store.ofTrees (treeStep fs o).2) :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.storeStep_ofTrees fs o

theorem replay_ofTrees [DecidableEq N] (fs : N → Tree) (tr : Trace N) (s' : Store N) :
    Replay storeRel (Store.ofTrees fs) tr s' ↔
      ∃ fs', Replay treeRel fs tr fs' ∧ s' = Store.ofTrees fs' :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.replay_ofTrees fs tr s'

end Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models
