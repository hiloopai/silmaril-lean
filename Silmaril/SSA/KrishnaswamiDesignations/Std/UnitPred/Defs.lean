module

public import Silmaril.SSA.KrishnaswamiValidity.Std.UnitPred.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.UnitPred.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.ExampleLock.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.LePool.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/UnitPred.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}

/-! ## (c1) and (d) -/

/-- **(c1), for a derivation.**  A region typed in the partial mode without `eq-effect`: where its
effect has `ro`, `det` or `nb`, its unit has it.  For `nb` the region may fork, detach, and make,
release and destroy locks. -/
theorem CDerOn.unit_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸) (eff 𝔸) Ax R (.reg .part L r P ε)) {π : Pred}
    (hπ : ((eff 𝔸).fx ε).has π) : CUnitReg π r P :=
  CJudg.unit_of_valid
    (Ref.CDerOn.valid_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (eff_actValid 𝔸)
      hR hR' h) hπ

/-- **(c1), `nb`, for a derivation whose effect has `ro`.** -/
theorem CDerOn.unit_nb_of_ro_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸) (eff 𝔸) Ax R (.reg .part L r P ε))
    (hro : ((eff 𝔸).fx ε).has .ro) : CUnitReg .nb r P :=
  have hv := Ref.CDerOn.valid_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (eff_actValid 𝔸)
    hR hR' h
  CEffReg.unit_nb_of_ro hv.1 hv.2 hro

/-- **(d), for a derived equation.**  An equation between regions derived with the laws of threads
and locks keeps the predicates of the unit. -/
theorem CEq.unit_iff_std {R : Bool → CRuleD16 → Prop}
    (hDet : R true .det → (poolEq 𝔸).DetSound (effSem 𝔸)) (hU : R true .fixUnif → (poolEq 𝔸).Unif)
    (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) R (.eqReg true L r r' P)) (π : Pred) :
    CUnitReg π r P ↔ CUnitReg π r' P := by
  obtain ⟨hv, hv', hp⟩ := CEq.poolEqAt_std hDet hU h
  exact PoolEqAt.unit_iff hv hv' hp π

/-! ## (T5), for a typed region -/

/-- **(T5), `det`, at the standard model.**  A region typed in the partial mode without `eq-effect`,
with an effect that has `det`: from each state `h · g` where `(h, ∅)` with a token is a part of the
precondition, the `out` of the scheduler on the region is the `out` of the scheduler on a tree of
the model, with no thread node, that has `Ψ_det` at `h`; and it is not a fault.  For a closed
program
the environment is that of the empty context. -/
theorem CDerOn.out_det_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸) (eff 𝔸) Ax R (.reg .part L r P ε)) (hdet : ((eff 𝔸).fx ε).has .det)
    {γ : (model 𝔸).env Γ} {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    ∃ c₀ : Tree (model 𝔸).sig.R ((model 𝔸).lab k),
      Supports (↑(supp (𝔸 := 𝔸) γ ∪ supp h₀ ∪ supp g) : Set 𝔸) c₀ ∧
      (model 𝔸).Mt.psiDet ((model 𝔸).lab k) (supp γ ∪ supp h₀ ∪ supp g) c₀ h₀ ∧
      (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        (model 𝔸).Mt.withSched.out
          (run (St.init (Tree.forget (Tree.thrF c₀ : (thr 𝔸).Tr ((model 𝔸).lab k))))) w ∧
      ¬ (model 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w :=
  CUnitReg.out_det equivariantD16 noInventD16 Heap.w1
    (CDerOn.unit_std hR hR' h hdet) hp hj

/-- `acquire ℓ; release ℓ; exit ()`, over `ℓ` and `x`. -/
def n1L : CTm (thr 𝔸) [Ty.base SBase.lck, Ty.base SBase.loc] (Comp.all9BA _) (.arr .unit) .reg :=
  .acquire (.var .z) (.release (.var .z) (.app .stoup .unit))

/-- `exit ()`, over `ℓ` and `x`. -/
def n1R : CTm (thr 𝔸) [Ty.base SBase.lck, Ty.base SBase.loc] (Comp.all9BA _) (.arr .unit) .reg :=
  .app .stoup .unit

/-- The precondition: `obs(1, ∅) ∗ lock_½(ℓ, x ↦ −)`.  The thread has a half of the lock. -/
def n1Pre : CAssn (thr 𝔸) [Ty.base SBase.lck, Ty.base SBase.loc] :=
  (Ref.obsA (thr 𝔸) [Ty.base SBase.lck, Ty.base SBase.loc] ((1 : ℕ) : WithTop ℕ) ∅).star
    halfF.assn

/-- The type: exit at `()` with `obs(1, ∅) ∗ lock_½(ℓ, x ↦ −)`. -/
def n1Ty : LTyR (thr 𝔸).parts [Ty.base SBase.lck, Ty.base SBase.loc] (.arr .unit) :=
  .arr .unit ((Ref.obsA (thr 𝔸) [.unit, Ty.base SBase.lck, Ty.base SBase.loc]
    ((1 : ℕ) : WithTop ℕ) ∅).star halfF.wk.assn) Fx.one

end

end SC.Std

end SSA.Designated
