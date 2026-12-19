module

public import Silmaril.SSA.HandlerChains.Thms
public import Silmaril.SSA.HandlerChains.Examples.Defs

/-! # Stoup substitution can remove an observable difference at an internal jump

Independent work on Neel Krishnaswami's *ssa-v2* base record equations.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/handler-chains.md`.
-/

public section

namespace SSA.HandlerChains.Limit.Proofs
open Ref SSA.Std SepAlg Nom RecordDerivations
open RecordBasis.Example (Loc)
open Cells (Stop Out In leave both)
local notation "I" => model ℕ
local notation "St" => specs ℕ
local notation "C" => SSA.RecordBasis.Example.cell

private theorem forget (v : Tm sig .pure [Loc] Bit) (P : In) :
    D St (.eqLab Out (label (tag v)) (.lam leave) (port P)) := by
  let t : RTm I [] Stop (.lab (.arr Bit)) := .lam leave
  let f : RTm I [] (.arr Bit) (.lab (.arr Loc)) := .lam (.app .stoup v)
  let X : LTyR I [] (.arr Bit) := .arr Bit .top .none
  have u {Γ : Ctx sig} (Q : Assn I Γ) :
      D St (.reg .part (.arr .unit .top .one) leave Q Fx.none) :=
    .conseq (.app .stoup .unit (Fx.le_none _)) (fun _ _ _ => trivial)
  have l₀ : D St (.reg .part (Out.wk (A := Bit)) leave .top Fx.none) := u _
  have h : D St (.lab .part Out t X) := Der.lam l₀
  have k₀ : D St (.reg .part X.wk (.app .stoup v) P Fx.none) :=
    .conseq (.app .stoup v (Fx.le_none _)) (fun _ _ _ => trivial)
  have k : D St (.lab .part X f (port P)) := Der.lam k₀
  have w₀ : D St (.reg .part ((Out.wk (A := Loc)).wk (A := Bit)) leave .top Fx.none) := u _
  have w : D St (.lab .part Out.wk t.wk (X.wk (A := Loc))) := Der.lam w₀
  have a : D St (.reg .part Out.wk (.app t.wk v) P Fx.none) :=
    .conseq (.app w v (Fx.le_none _)) (fun _ _ _ => trivial)
  have b : D St (.lab .part Out (f.ssubst t) (port P)) := .lam a
  have eq : D St (.eqReg Out.wk (.app t.wk v) leave P) :=
    Der.arrBeta (r := leave (Γ := [Bit, Loc])) a (u _)
  exact (Der.stoupBetaLab (.sletLab h k) b).transLab (.congLam eq)

/-- Unrestricted premises and conclusion hold, by stoup β. -/
theorem same (P : In) (φ : Fx) :
    D St (.eqLab Out (label one) (label two) (.arr Loc P φ)) :=
  ((forget (.inl .unit) P).transLab (forget (.inr .unit) P).symmLab).effEqLab rfl rfl

/-- The first sender returns a left tag and the other a right tag.
A nonempty input precludes agreement at that boundary. -/
theorem no_walk {P : In} {δ : (model ℕ).env [Loc]} {w : Heap ℕ} (h : w ∈ P.sat δ) :
    ¬ Walk St Out P one two := by
  intro d
  let K : LTyR I [Loc] (.arr Bit) := .arr Bit (Assn.eqTop (.inl .unit)) .none
  have u : D St (.reg .part K one.1 P Fx.none) :=
    .conseq (.app .stoup (.inl .unit) (Fx.le_none _)) (fun _ _ _ => rfl)
  have t := (ValidReg.typ ((standard ℕ).valid u) δ).of_agree (d.head_agree (standard ℕ) δ)
  have run : (model ℕ).M.Exits (two.1.den δ) w ∅ (Sum.inr () : (model ℕ).ty Bit) w := by
    simp only [two, tag, RTm.den, Model.val]
    exact .ret _ _
  obtain ⟨_, _, bad⟩ := t.exits (K.supports_post δ) h (join_emp w) run (Finset.disjoint_empty_left _)
  change Sum.inr () = (model ℕ).val (.inl .unit : Tm sig .pure [Loc] Bit) δ at bad
  simp only [Model.val] at bad
  cases bad

end SSA.HandlerChains.Limit.Proofs
