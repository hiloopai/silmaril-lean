module

public import Silmaril.SSA.WitnessElimination.Defs
public import Silmaril.SSA.BaseStructure.Thms
import Silmaril.Proofs.SSA.WitnessElimination.Fibers

/-! # Hiding by specialization, without weakening arbitrary proofs

Independent work on Neel Krishnaswami's base label equations.
See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.WitnessElimination
open Ref SSA.Std BaseStructure BaseRuleRepair RecordSaturation
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A Y : sig.Ty} {l k : sig.LTy}
  {L : LTyR (model N) Γ l} {P : Assn (model N) (A :: Y :: Γ)}
  {Sg : Specs (model N)} {E : EffAlg (model N)}

theorem fiber_at (e : Tm sig .pure Γ Y) (γ : (model N).env Γ) (x : (model N).ty A) :
    (fiber P e).sat (γ, x) = P.sat ((γ, (model N).val e γ), x) :=
  Proofs.fiber_at e γ x

/-- The original conclusion for one arrow reduces exactly to components missed
by the whole list. The premise may use any equations, cuts and replacements. -/
theorem remaining_iff {t u : RTm (model N) Γ l (.lab (.arr A))} (g : EffectSubst E)
    (d : TypedEquation Sg E L.wk t.wk u.wk (.arr A P .none)) (es : List (Tm sig .pure Γ Y)) :
    Der Sg E (.eqLab L t u (.arr A (hidden P) .none)) ↔
      Der Sg E (.eqLab L t u (.arr A (remaining P es) .none)) :=
  Proofs.remaining_iff g d es

variable {t u : RTm (model N) Γ l (.lab k)} {B : LTyR (model N) (Y :: Γ) k}

/-- Any equation table on the standard model, including the printed heap
schemas. The premise includes both partial typings from §4.1. -/
theorem ex (g : EffectSubst E) (d : TypedEquation Sg E L.wk t.wk u.wk B) (ok : Covered B) :
    TypedEquation Sg E L t u B.ex := Proofs.ex g d ok

/-- With the five contracts and empty equation table the equation implies its typings. -/
theorem ex_empty (d : Der (specs N) (HeapTypicality.effects N) (.eqLab L.wk t.wk u.wk B))
    (ok : Covered B) : Der (specs N) (HeapTypicality.effects N) (.eqLab L t u B.ex) :=
  (ex (heapSubst N) (Proofs.typed d) ok).equation

end SSA.WitnessElimination
