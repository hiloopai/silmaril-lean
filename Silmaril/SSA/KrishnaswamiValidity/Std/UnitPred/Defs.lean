module

public import Silmaril.SSA.Krishnaswami9BA.Std.UnitPred.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.UnitPred.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Std.ExampleLock.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Std.LePool.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/UnitPred.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
  {L : LTyRD16 (thrD16 𝔸).parts Γ k} {r r' : CTm9BA (thrD16 𝔸) Γ ξ k .reg} {P : CAssnD16 (thrD16 𝔸) Γ}

/-! ## (c1) and (d) -/

/-- **(c1), for a derivation.**  A region typed in the partial mode without `eq-effect`: where its
effect has `ro`, `det` or `nb`, its unit has it.  For `nb` the region may fork, detach, and make,
release and destroy locks. -/
theorem Graded.CDerOn.unit_std {Ax : CAx9BA (thrD16 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {ε : (Graded.eff 𝔸).E Γ}
    (h : Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) Ax R (.reg .part L r P ε)) {π : Pred}
    (hπ : ((Graded.eff 𝔸).fx ε).has π) : CUnitReg π r P :=
  Graded.CJudg.unit_of_valid
    (Ref.Graded.CDerOn.valid_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16 (Graded.eff_actValid 𝔸) hR hR' h) hπ

/-- **(c1), `nb`, for a derivation whose effect has `ro`.** -/
theorem Graded.CDerOn.unit_nb_of_ro_std {Ax : CAx9BA (thrD16 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {ε : (Graded.eff 𝔸).E Γ}
    (h : Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) Ax R (.reg .part L r P ε))
    (hro : ((Graded.eff 𝔸).fx ε).has .ro) : CUnitReg .nb r P :=
  have hv := Ref.Graded.CDerOn.valid_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16 (Graded.eff_actValid 𝔸) hR hR' h
  CEffReg9BA.unit_nb_of_ro hv.1 hv.2 hro

/-- **(d), for a derived equation.**  An equation between regions derived with the laws of threads
and locks keeps the predicates of the unit. -/
theorem Graded.CEq.unit_iff_std {R : Bool → CRuleD16 → Prop}
    (hDet : R true .det → (poolEqD16 𝔸).DetSound9BA (effSemD16 𝔸)) (hU : R true .fixUnif → (poolEqD16 𝔸).Unif)
    (h : Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) R (.eqReg true L r r' P)) (π : Pred) :
    CUnitReg π r P ↔ CUnitReg π r' P := by
  obtain ⟨hv, hv', hp⟩ := Graded.CEq.poolEqAt_std hDet hU h
  exact PoolEqAt9BA.unit_iff hv hv' hp π

/-! ## (T5), for a typed region -/

/-- **(T5), `det`, at the standard model.**  A region typed in the partial mode without `eq-effect`,
with an effect that has `det`: from each state `h · g` where `(h, ∅)` with a token is a part of the
precondition, the `out` of the scheduler on the region is the `out` of the scheduler on a tree of
the model, with no thread node, that has `Ψ_det` at `h`; and it is not a fault.  For a closed
program
the environment is that of the empty context. -/
theorem Graded.CDerOn.out_det_std {Ax : CAx9BA (thrD16 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {ε : (Graded.eff 𝔸).E Γ}
    (h : Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) Ax R (.reg .part L r P ε)) (hdet : ((Graded.eff 𝔸).fx ε).has .det)
    {γ : (modelD16 𝔸).env Γ} {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thrD16 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    ∃ c₀ : Tree (modelD16 𝔸).sig.R ((modelD16 𝔸).lab k),
      Supports (↑(supp (𝔸 := 𝔸) γ ∪ supp h₀ ∪ supp g) : Set 𝔸) c₀ ∧
      (modelD16 𝔸).Mt.psiDet ((modelD16 𝔸).lab k) (supp γ ∪ supp h₀ ∪ supp g) c₀ h₀ ∧
      (modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        (modelD16 𝔸).Mt.withSched.out
          (run (St.init (Tree.forget (Tree.thrF c₀ : (thrD16 𝔸).Tr ((modelD16 𝔸).lab k))))) w ∧
      ¬ (modelD16 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w :=
  CUnitReg.out_det equivariantD16 noInventD16 Heap.w1
    (Graded.CDerOn.unit_std hR hR' h hdet) hp hj

end

end Std

end SSA
