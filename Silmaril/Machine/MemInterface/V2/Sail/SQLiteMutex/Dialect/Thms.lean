module

public import Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex.Dialect.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex.Thms
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.SQLiteMutex.Dialect.Correctness

/-! # Typed SSA correspondence and lock lifecycle simulation -/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex.Dialect

open Silmaril.SSA SimpleProfiles

theorem decode_encode {l : Layout} {h : Handle} {p : BitVec 64}
    (ok : l.encode h = some p) : l.decode p = h := by
  simp only [Layout.encode] at ok
  split at ok <;> simp_all

theorem encode_injective {l : Layout} {a b : Handle} {p : BitVec 64}
    (ha : l.encode a = some p) (hb : l.encode b = some p) : a = b :=
  (decode_encode ha).symm.trans (decode_encode hb)

variable {d : SimpleProfiles.Dialect} {I : Interface.{0, 0}} {T S E A : Type}
  {f : Lower d I} {H : Control.Handler I T E S} {env : S → S → Prop}
  {t : T} {s u : S} {es : List E} {q : Tree d A} {v : A}

/-- Exact ordered effects and final state, including independent environment
steps. This result is polymorphic in both the source and target alphabets. -/
theorem eval_iff : Eval f H env t q s es v u ↔
    Visible.Runs ((program f t).run H env) (q, s) es (.done v, u) :=
  Proofs.eval_iff

theorem body_iff {ε sig} (b : Body dialect ε sig) (args : sig.Args) (l : Layout)
    (X : Model V2.X86.x86Interface T E) (a z : X.base.State)
    (word : List (E ⊕ Event T)) (result : sig.Ret) :
    Eval (lower l) X.handle X.base.env t (b.tree args) a word result z ↔
      Visible.Runs ((program (lower l) t).run X.handle X.base.env)
        (b.tree args, a) word (.done result, z) :=
  eval_iff

/-- A live issuer takes the corresponding SSA lifecycle step or stutters.
Static mutexes start installed. Depth changes have no SSA lock effect. -/
theorem protocol (c : MemoryDialects.Control) {a : State Nat} {i : Nat}
    (live : (c.thread i).live) (e : Edit a i) :
    match lifecycle e with
    | none => control c e.apply = control c a
    | some op => (control c a).step i op = .ok (control c e.apply) :=
  Proofs.protocol c live e

end Silmaril.Machine.MemInterface.V2.Sail.SQLiteMutex.Dialect
