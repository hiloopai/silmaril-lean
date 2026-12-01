module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ProdCalls.Defs

/-! # Choice models for declared-pure sum results

A choice `ch` assigns to every declared-pure primitive with a result that is
not product-generated, and every argument code, an answer at its result type.
In `choiceModel pe ch` such a call returns `ch f (encode x)` at once. It is a
function of the query, so equal queries agree and the call is never a
request. Product-result pure calls return their code-model value, and every
other call is a pending request.

Unlike a branch oracle, a choice also fixes the payload of a sum answer. It
may choose any value of the payload type, not only oracle-generated codes.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε]

/-- Answers for declared-pure calls, by operator and argument code. -/
abbrev Choice (α Φ : Type) [HasTy Φ (Ty α)] :=
  (f : Φ) → Code Φ → Option (CVal α Φ (instrTrg (τ := Ty α) f))

open Classical in
/-- Pure calls answer by the code model at product-generated results and by
the choice otherwise; every other call is pending. -/
noncomputable def choiceModel (pe : ε) (ch : Choice α Φ) :
    Isotope.Semantics.InstructionModel (CVal α Φ) Φ (CObs α Φ) where
  eval f x :=
    if IsPure pe f then
      match (if ProdTy (instrTrg (τ := Ty α) f) then
          pureValue (instrTrg (τ := Ty α) f) (fun _ p => Code.app f (pathTag p (encode x)))
        else ch f (encode x)) with
      | some v => pure v
      | none => pending f x
    else pending f x

/-- Run an exact derivation in any code-valued instruction model. -/
noncomputable def mrun (M : Isotope.Semantics.InstructionModel (CVal α Φ) Φ (CObs α Φ))
    {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ β t A) (ρ : Isotope.Semantics.BoundEnv (CVal α Φ) β) :
    CObs α Φ (CVal α Φ A) :=
  d.denote (CVal α Φ) M (fun x => x.elim) ρ

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
