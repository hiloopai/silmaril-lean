module

public import Silmaril.Logic.Lem.Recursion.Tail.Defs
public import Silmaril.Logic.Lem.Recursion.Lowering.Thms
import Silmaril.Proofs.Logic.Lem.Recursion.Tail

/-! # Totalizing a tail loop preserves its equations but need not give uniqueness -/

public section

namespace Silmaril.Logic.Lem.Recursion.Group

open Core

variable {I : TypeModel} {n k : Nat} {F : Fragment} {S : Signature n k} {g : Group F S}

theorem IsTail.solves (h : g.IsTail) (M : Model F) (δ : TyEnv n) (v : ∀ b, Val δ b) :
    g.Solves M (g.complete M δ (S.uniform v)) :=
  Proofs.tail_solves M δ v h

/-- Existence in the induced models. No induction principle or termination follows. -/
theorem IsTail.valid (h : g.IsTail) (M : Model F) (v : ∀ (δ : TyEnv n) b, Val δ b) :
    g.Valid (g.extendPartial M v) :=
  (g.valid_iff _).mpr fun δ => h.solves M δ (v δ)

end Silmaril.Logic.Lem.Recursion.Group
