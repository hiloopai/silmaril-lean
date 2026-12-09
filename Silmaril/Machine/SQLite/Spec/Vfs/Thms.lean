module

public import Silmaril.Machine.SQLite.Spec.Vfs.Defs
import Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Transport
import Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Simulation
import Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Roundtrip
import Silmaril.Proofs.Machine.SQLite.Spec.Vfs.ProgramSim

@[expose] public section

namespace Silmaril.Machine.SQLite.Spec.Vfs

open Silmaril.Machine.SqliteVfs

variable {N N' N'' : Type} {α : Type}

/-! ## Name transport for operations (syntax) -/

/-- Mapping names by `id` is the identity on operations. -/
theorem Op.mapName_id (op : Op N) : op.mapName id = op :=
  Proofs.Machine.SQLite.Spec.Vfs.Op.mapName_id op

/-- Name mapping respects composition. -/
theorem Op.mapName_comp (g : N' → N'') (f : N → N') (op : Op N) :
    op.mapName (g ∘ f) = (op.mapName f).mapName g :=
  Proofs.Machine.SQLite.Spec.Vfs.Op.mapName_comp g f op

/-- Name mapping transports the VFS name. -/
theorem Op.vfsName_mapName (f : N → N') (op : Op N) :
    (op.mapName f).vfsName = f op.vfsName :=
  Proofs.Machine.SQLite.Spec.Vfs.Op.vfsName_mapName f op

/-- Name mapping preserves the path. -/
theorem Op.path_mapName (f : N → N') (op : Op N) :
    (op.mapName f).path = op.path :=
  Proofs.Machine.SQLite.Spec.Vfs.Op.path_mapName f op

/-! ## Name transport for free trees (syntax) -/

/-- Mapping names by `id` is the identity on free trees. -/
theorem Free.mapName_id (p : Free N α) : p.mapName id = p :=
  Proofs.Machine.SQLite.Spec.Vfs.Free.mapName_id p

/-- Name mapping respects composition on free trees. -/
theorem Free.mapName_comp (g : N' → N'') (f : N → N') (p : Free N α) :
    p.mapName (g ∘ f) = (p.mapName f).mapName g :=
  Proofs.Machine.SQLite.Spec.Vfs.Free.mapName_comp g f p

/-! ## Fold-mapName: folding a transported tree = folding with a transported handler -/

/-- The core transport theorem for fold.
    Folding a name-mapped program with handler `h` is the same as folding the
    original program with `liftHandler f h`. Requires no assumptions on `f`. -/
theorem Free.fold_mapName {m : Type → Type} [Monad m]
    (f : N → N') (h : (o : Op N') → m o.Resp) (p : Free N α) :
    (p.mapName f).fold h = p.fold (liftHandler f h) :=
  Proofs.Machine.SQLite.Spec.Vfs.Free.fold_mapName f h p

/-! ## Honest simulation under injective name mappings (models) -/

/-- Read on a mapped name against corresponding stores yields the same reply
    and preserves correspondence. -/
theorem storeStep_read_sim [DecidableEq N] [DecidableEq N']
    (f : N → N') (hf : Function.Injective f)
    (name : N) (path : String) (offset count : Nat)
    (s : Store N) (s' : Store N')
    (hcorr : Store.Corresponds f s s') :
    (storeStep s' (.read (f name) path offset count)).1 =
    (storeStep s (.read name path offset count)).1 ∧
    Store.Corresponds f (storeStep s (.read name path offset count)).2
                        (storeStep s' (.read (f name) path offset count)).2 :=
  Proofs.Machine.SQLite.Spec.Vfs.storeStep_read_sim f hf name path offset count s s' hcorr

/-- Write on a mapped name against corresponding stores yields the same reply
    and preserves correspondence. Requires injectivity to prove that
    `Store.set` on the two stores stays in correspondence. -/
theorem storeStep_write_sim [DecidableEq N] [DecidableEq N']
    (f : N → N') (hf : Function.Injective f)
    (name : N) (path : String) (offset : Nat) (data : Bytes)
    (s : Store N) (s' : Store N')
    (hcorr : Store.Corresponds f s s') :
    (storeStep s' (.write (f name) path offset data)).1 =
    (storeStep s (.write name path offset data)).1 ∧
    Store.Corresponds f (storeStep s (.write name path offset data)).2
                        (storeStep s' (.write (f name) path offset data)).2 :=
  Proofs.Machine.SQLite.Spec.Vfs.storeStep_write_sim f hf name path offset data s s' hcorr

/-- FileSize on a mapped name against corresponding stores yields the same reply
    and preserves correspondence. -/
theorem storeStep_fileSize_sim [DecidableEq N] [DecidableEq N']
    (f : N → N') (hf : Function.Injective f)
    (name : N) (path : String)
    (s : Store N) (s' : Store N')
    (hcorr : Store.Corresponds f s s') :
    (storeStep s' (.fileSize (f name) path)).1 =
    (storeStep s (.fileSize name path)).1 ∧
    Store.Corresponds f (storeStep s (.fileSize name path)).2
                        (storeStep s' (.fileSize (f name) path)).2 :=
  Proofs.Machine.SQLite.Spec.Vfs.storeStep_fileSize_sim f hf name path s s' hcorr

/-! ## Store-level roundtrip -/

/-- `Store.set` returns the new value at the same key. -/
theorem Store.set_self [DecidableEq N]
    (s : Store N) (name : N) (path : String) (v : Option Bytes) :
    (s.set name path v) name path = v :=
  Proofs.Machine.SQLite.Spec.Vfs.Store.set_self s name path v

/-- `Store.set` preserves other keys. -/
theorem Store.set_other [DecidableEq N]
    (s : Store N) (name : N) (path : String) (v : Option Bytes)
    (n : N) (p : String) (hne : ¬(n = name ∧ p = path)) :
    (s.set name path v) n p = s n p :=
  Proofs.Machine.SQLite.Spec.Vfs.Store.set_other s name path v n p hne

/-- Write via storeStep succeeds on a present file. -/
theorem storeStep_write_present [DecidableEq N]
    (name : N) (path : String) (offset : Nat) (data : Bytes)
    (s : Store N) (file : Bytes) (h : s name path = some file) :
    storeStep s (.write name path offset data) =
      (.ok (), s.set name path (some (writeFile file offset data))) :=
  Proofs.Machine.SQLite.Spec.Vfs.storeStep_write_present name path offset data s file h

/-- Read via storeStep on a present file. -/
theorem storeStep_read_present [DecidableEq N]
    (name : N) (path : String) (offset count : Nat)
    (s : Store N) (file : Bytes) (h : s name path = some file) :
    storeStep s (.read name path offset count) =
      (readFile file offset count, s) :=
  Proofs.Machine.SQLite.Spec.Vfs.storeStep_read_present name path offset count s file h

/-- Write-then-read roundtrip: writing at offset 0 and reading back from the
    updated store yields the read result of the overwritten file. -/
theorem write_read_roundtrip [DecidableEq N]
    (name : N) (path : String) (data : Bytes)
    (s : Store N) (file : Bytes) (h : s name path = some file) :
    let s' := (storeStep s (.write name path 0 data)).2
    storeStep s' (.read name path 0 data.length) =
      (readFile (writeFile file 0 data) 0 data.length, s') :=
  Proofs.Machine.SQLite.Spec.Vfs.write_read_roundtrip name path data s file h

/-! ## Program-level simulation -/

/-- End-to-end simulation: running a `Free N α` program against `Store N`
    via `storeHandler` produces the same result as running the name-transported
    program against a corresponding `Store N'`. Final stores still correspond.
    Generalises the per-step simulation lemmas above to entire programs. -/
theorem fold_simulation [DecidableEq N] [DecidableEq N']
    (f : N → N') (hf : Function.Injective f)
    (p : Free N α) (s : Store N) (s' : Store N')
    (hcorr : Store.Corresponds f s s') :
    SimResult f ((p.fold storeHandler).run s)
               (((p.mapName f).fold storeHandler).run s') :=
  Proofs.Machine.SQLite.Spec.Vfs.fold_simulation f hf p s s' hcorr

/-! ## Effect-polymorphic checked example -/

/-- `writeReadPoly` specialises to the concrete `writeRead` tree in `Free`. -/
theorem writeReadPoly_free (name : N) (path : String) (data : Bytes) :
    (writeReadPoly name path data : Free N ReadReply) = writeRead name path data := by
  simp only [writeReadPoly, vfsWrite, vfsRead, MonadVfs.perform, writeRead,
             bind, Free.bind, pure, Pure.pure]
  congr 1; funext r; cases r with | ok u => cases u; rfl | error _ => rfl

end Silmaril.Machine.SQLite.Spec.Vfs
