module

public import Silmaril.SSA.MorphismCompleteness.CellRules
public import Silmaril.SSA.RuleCorrespondence.Heap

/-!
# Separate actions and the standard specialization

New proofs over Neel Krishnaswami's sequential and nominal APIs.
See `NOTICES/KrishnaswamiSSA`.
-/

public section
noncomputable section

namespace Silmaril.SSA.MorphismCompleteness.CellRules.Proofs

open _root_.SSA Nom SepAlg Ref Std HeapTypicality Machine LocalOutcomes
open scoped Pointwise

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {G : Specs I} {Γ : Ctx S} {k : S.LTy} {P : Assn I Γ}

private theorem progress (f : S.EOp) (v : I.ty (S.esrc f)) (e : I.ty (G.sp f).G)
    (hv : (G.sp f).Valid (G.fresh f)) (p : W) (hp : p ∈ (G.sp f).pre v e) :
    ∃ o, I.M.ExitsTo (I.act f v) p o := by
  obtain ⟨O, eq, hn, _⟩ := hv v e p hp _ _ (join_emp p)
  obtain ⟨o, ho⟩ := Set.nonempty_iff_ne_empty.mpr hn
  exact ⟨o, exitsTo_op_iff.mpr ⟨O, eq, ho⟩⟩

/-- (I3) from (I2) and (I9) for any two separately specified primitives,
even with a faulting continuation. No independence flag is needed. -/
theorem commute (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 N W) (hv : ∀ f, (G.sp f).Valid (G.fresh f)) (h9 : I9 G)
    (f g : S.EOp) (v : Tm S .pure Γ (S.esrc f)) (u : Tm S .pure Γ (S.esrc g))
    (e : Tm S .pure Γ (G.sp f).G) (e' : Tm S .pure Γ (G.sp g).G)
    (r : RTm I (S.etrg g :: S.etrg f :: Γ) k .reg)
    (hp : P.Entails ((((G.sp f).preAt v e).star ((G.sp g).preAt u e')).star .top)) :
    AgreeReg (.op f v (.op g u.wk r)) (.op g u (.op f v.wk (r.ren Ren.swap))) P := by
  intro γ h hh frame w hj
  obtain ⟨ab, _, hab, _, j⟩ := hp γ hh
  obtain ⟨t, _, jt⟩ := join_assoc j hj
  have eq := LocalOutcomes.commute (withGhost_equivariant he) (withGhost_noInvent hi hw) hw
    (r := fun x y => r.den ((γ, x), y)) (supports_act v γ) (supports_act u γ)
    (funSupports_cont₂ r γ id id (fun _ _ => rfl) (fun _ _ => rfl))
    (local_action hw h9 f _ _) (local_action hw h9 g _ _)
    (fun p h => .inr (progress f _ _ (hv f) p h)) (fun p h => .inr (progress g _ _ (hv g) p h))
    ab hab t w jt
  simp only [RTm.den, val_wk']
  refine eq.trans ?_
  congr 2
  funext y
  congr 1
  funext x
  exact (RTm.den_swap r γ x y).symm

variable {Δ : Ctx sig} {z : sig.LTy} {R : Assn (standard N).model Δ} {r s : RTm (standard N).model Δ z .reg}

/-- The schemas are exactly the previously validated ones at the standard interpretation. -/
theorem standard_iff :
    Rule (standard N) (Allocation.standardCells N) (specs N) R r s ↔
      RuleCorrespondence.HeapRule R r s := by
  constructor <;> intro h <;> cases h <;> constructor <;> assumption

end Silmaril.SSA.MorphismCompleteness.CellRules.Proofs
