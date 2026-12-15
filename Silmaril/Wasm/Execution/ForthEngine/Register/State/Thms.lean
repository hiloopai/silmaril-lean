module

public import Silmaril.Wasm.Execution.ForthEngine.Register.State.Defs
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Register.State

/-! # State invariants for registration and repeated use -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Register

open Core

variable {H : Type} {s t : Store H} {mi : ModuleInst} {n i a : Nat} {b : Bool} {f : Frame}

theorem Rep.table (h : Rep s mi n b) (hf : f.module = mi) :
    s.table? f ⟨0⟩ = some (address mi, contents mi n b) :=
  Proofs.get_table h hf

theorem slot (hi : i < n) (ha : mi.funcs[i]? = some a) :
    (contents mi n b).refs[i]? = some (if b then .func a else .null) :=
  Proofs.get_slot hi ha

theorem Rep.count (h : Rep s mi n b) : (contents mi n b).refs.length = n :=
  Proofs.count h.imports

/-- In particular, this transfers registration through memory growth,
writes and provider calls that preserve the private table at its address. -/
theorem Rep.preserve (h : Rep s mi n b) (same : t.tables[address mi]? = s.tables[address mi]?) :
    Rep t mi n b :=
  ⟨h.fits, h.imports, h.localTable, same.trans h.lookup⟩

theorem Rep.install (h : Rep s mi n b) : Rep (installed s mi n) mi n true :=
  Proofs.install h

theorem Rep.reinstall (h : Rep s mi n true) : installed s mi n = s :=
  Proofs.put_same h.lookup

theorem Rep.idempotent (h : Rep s mi n b) : installed (installed s mi n) mi n = installed s mi n :=
  h.install.reinstall

theorem installed_other (hd : a ≠ address mi) : (installed s mi n).tables[a]? = s.tables[a]? :=
  Proofs.untouched hd

theorem installed_mems : (installed s mi n).mems = s.mems := rfl

theorem installed_funcs : (installed s mi n).funcs = s.funcs := rfl

end Silmaril.Wasm.Execution.ForthEngine.Register
