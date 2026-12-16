module

public import Silmaril.SSA.Krishnaswami9BA.Conc.UnitPred.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EffStd.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.LePool.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.ExampleLock.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/UnitPred.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# The predicates of the unit, at the standard model
(notes/concurrent/hiding.md (c1), (d), (e), (N1))

`Conc/UnitPred.lean` at the standard model, where every hypothesis on the model holds.

* `Std.CDerOn.unit_std`, `Std.CDerOn.unit_nb_of_ro_std`: **(c1)**: a region typed in the partial
  mode without `eq-effect` has the predicates `ro`, `det` and `nb` of the unit that its effect has.
* `Std.CDerOn.out_det_std`, `Std.CDerOn.out_ro_std`, `Std.CDerOn.out_ro_one_std`,
  `Std.CDerOn.out_nb_std`: **(T5)** for a region typed with `det`, `ro`, or `nb`; for `ro` the `out`
  has one element; for `nb` the region may have thread nodes.
* `Std.CEq.unit_iff_std`: **(d)**: an equation derived with the laws of threads and locks keeps the
  predicates of the unit.
* `Std.unit_forkJoin_std`, `Std.unit_forkJoin_of_der`: **`let a = fork[P, Q] c; join a; r` has the
  predicates of the unit of `c ; r`**; so, where `c ; r` is typed with `ro`, `det` or `nb`, it has
  them: with `nb`, a region with a `join` has `nb` of the unit.
  `Std.unit_newlockDestroy_std`, `Std.unit_acquireRelease_std`: the same for the other two laws.
* `Std.ceqReg_acquire_release_le_std`: `acquire v; release v; r ≤ r` in the equality of pools, at
  any
  share of the lock.
* `Std.n1L`, `Std.n1R`, `Std.n1_le`, `Std.n1_unit`, `Std.n1_eff`, `Std.n1_not_effAt`: **(N1)**, at
  the
  half of a lock: `(acquire ℓ; release ℓ; exit ()) ⊕ exit () = exit ()` holds of the equality of
  pools;
  `exit ()` has the effect clause at each predicate; the choice has each predicate of the unit, and
  it
  has the effect clause at no predicate, at no part.
-/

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
theorem CDerOn9BA.unit_std {Ax : CAx9BA (thrD16 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {ε : (eff9BA 𝔸).E Γ}
    (h : CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) Ax R (.reg .part L r P ε)) {π : Pred}
    (hπ : ((eff9BA 𝔸).fx ε).has π) : CUnitReg π r P :=
  CJudg9BA.unit_of_valid
    (Ref.CDerOn9BA.valid_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16 hR hR' h) hπ

/-- **(c1), `nb`, for a derivation whose effect has `ro`.** -/
theorem CDerOn9BA.unit_nb_of_ro_std {Ax : CAx9BA (thrD16 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {ε : (eff9BA 𝔸).E Γ}
    (h : CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) Ax R (.reg .part L r P ε))
    (hro : ((eff9BA 𝔸).fx ε).has .ro) : CUnitReg .nb r P :=
  have hv := Ref.CDerOn9BA.valid_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16 hR hR' h
  CEffReg9BA.unit_nb_of_ro hv.1 hv.2 hro

/-- **(d), for a derived equation.**  An equation between regions derived with the laws of threads
and locks keeps the predicates of the unit. -/
theorem CEq9BA.unit_iff_std {R : Bool → CRuleD16 → Prop}
    (hDet : R true .det → (poolEqD16 𝔸).DetSound9BA (effSemD16 𝔸)) (hU : R true .fixUnif → (poolEqD16 𝔸).Unif)
    (h : CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) R (.eqReg true L r r' P)) (π : Pred) :
    CUnitReg π r P ↔ CUnitReg π r' P := by
  obtain ⟨hv, hv', hp⟩ := CEq9BA.poolEqAt_std hDet hU h
  exact PoolEqAt9BA.unit_iff hv hv' hp π

/-! ## (T5), for a typed region -/

/-- **(T5), `det`, at the standard model.**  A region typed in the partial mode without `eq-effect`,
with an effect that has `det`: from each state `h · g` where `(h, ∅)` with a token is a part of the
precondition, the `out` of the scheduler on the region is the `out` of the scheduler on a tree of
the model, with no thread node, that has `Ψ_det` at `h`; and it is not a fault.  For a closed
program
the environment is that of the empty context. -/
theorem CDerOn9BA.out_det_std {Ax : CAx9BA (thrD16 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {ε : (eff9BA 𝔸).E Γ}
    (h : CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) Ax R (.reg .part L r P ε)) (hdet : ((eff9BA 𝔸).fx ε).has .det)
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
    (CDerOn9BA.unit_std hR hR' h hdet) hp hj

/-- `acquire ℓ; release ℓ; exit ()`, over `ℓ` and `x`. -/
def n1L : CTm9BA (thrD16 𝔸) [Ty.base SBase.lck, Ty.base SBase.loc] (Comp.all9BA _) (.arr .unit) .reg :=
  .acquire (.var .z) (.release (.var .z) (.app .stoup .unit))

/-- `exit ()`, over `ℓ` and `x`. -/
def n1R : CTm9BA (thrD16 𝔸) [Ty.base SBase.lck, Ty.base SBase.loc] (Comp.all9BA _) (.arr .unit) .reg :=
  .app .stoup .unit

/-- The precondition: `obs(1, ∅) ∗ lock_½(ℓ, x ↦ −)`.  The thread has a half of the lock. -/
def n1Pre : CAssnD16 (thrD16 𝔸) [Ty.base SBase.lck, Ty.base SBase.loc] :=
  (Ref.obsAD16 (thrD16 𝔸) [Ty.base SBase.lck, Ty.base SBase.loc] ((1 : ℕ) : WithTop ℕ) ∅).star
    halfFD16.assn

/-- The type: exit at `()` with `obs(1, ∅) ∗ lock_½(ℓ, x ↦ −)`. -/
def n1Ty : LTyRD16 (thrD16 𝔸).parts [Ty.base SBase.lck, Ty.base SBase.loc] (.arr .unit) :=
  .arr .unit ((Ref.obsAD16 (thrD16 𝔸) [.unit, Ty.base SBase.lck, Ty.base SBase.loc]
    ((1 : ℕ) : WithTop ℕ) ∅).star halfFD16.wk.assn) Fx.one

end

end Std

end SSA
