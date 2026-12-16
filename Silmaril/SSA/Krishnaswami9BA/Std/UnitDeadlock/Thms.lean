module

public import Silmaril.SSA.Krishnaswami9BA.Std.UnitDeadlock.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Std.UnitDeadlock

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/UnitDeadlock.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

section Law

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.ModelD16 𝔸 S W} {T : Ref.ThrModelD16 I} {Γ : Ctx S}

/-- **The law of `held`** (syntax.md 1.6): `held_(q + q')(v, R) = held_q(v, R) ∗ lock_q'(v, R)`. -/
theorem heldA_split9BA {q q' r : ℚ} (hq : 0 < q) (hq' : 0 < q') (hr : r ≤ 1) (e : r = q + q')
    (v : Tm S .pure Γ (.base T.lck)) (R : FmlInD16 T Γ) :
    heldAD16 r (e ▸ add_pos hq hq') hr v R =
      (heldAD16 q hq (le_trans (le_add_of_nonneg_right hq'.le) (e ▸ hr)) v R).star
        (lockAD16 q' hq' (le_trans (le_add_of_nonneg_left hq.le) (e ▸ hr)) v R) :=
  proof_heldA_split9BA hq hq' hr e v R

/-- `held_1(v, R) = held_½(v, R) ∗ lock_½(v, R)`: a thread that holds a lock whole can give a
half of it away, not held. -/
theorem heldA_half (v : Tm S .pure Γ (.base T.lck)) (R : FmlInD16 T Γ) :
    heldAD16 1 one_pos (le_refl 1) v R =
      (heldAD16 (1 / 2) half_pos' half_le_one v R).star (lockAD16 (1 / 2) half_pos' half_le_one v R) :=
  proof_heldA_half v R

end Law

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : Ref.CAx9BA (thrD16 𝔸)}

theorem empR_assn : (empR (𝔸 := 𝔸)).assn = AssnD16.emp :=
  proof_empR_assn

theorem empR_assn₁ {A : sigD16.Ty} : ((empR (𝔸 := 𝔸)).wk (A := A)).assn = AssnD16.emp :=
  proof_empR_assn₁

theorem empR_assn₂ {A B : sigD16.Ty} :
    (((empR (𝔸 := 𝔸)).wk (A := A)).wk (A := B)).assn = AssnD16.emp :=
  proof_empR_assn₂

theorem halfE_assn : (halfE (𝔸 := 𝔸)).assn =
    lockAD16 (1 / 2) half_pos' half_le_one (.var .z) empR.wk :=
  proof_halfE_assn

/-- The child, in each mode: from `obs(1, ∅) ∗ lock_½(ℓ, emp)` it exits with the same. -/
theorem dlChild_der (μ : Mode) :
    CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ
      (.arr .unit ((Ref.obsAD16 (thrD16 𝔸) [.unit, Ty.base SBase.lck]
        ((1 : ℕ) : WithTop ℕ) ∅).star halfE.wk.assn) Fx.one)
      dlChild ((Ref.obsAD16 (thrD16 𝔸) [Ty.base SBase.lck] ((1 : ℕ) : WithTop ℕ) ∅).star halfE.assn)
      dlEffC) :=
  proof_dlChild_der μ

/-- **The program has a type in the partial mode**: from `obs(⊤, ∅)` it exits with
`obs(⊤, ∅) ∗ emp`.  After its `acquire` the parent has `held_1(ℓ, emp)`, which is
`held_½(ℓ, emp) ∗ lock_½(ℓ, emp)`: the child takes the half that is not held.  (In the total mode
the `join` asks the level `1` of the child below the level `0` of the lock that the parent
holds.) -/
theorem dlProg_der :
    CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg .part
      (.arr .unit ((Ref.obsAD16 (thrD16 𝔸) [.unit] ⊤ ∅).star AssnD16.emp) Fx.one)
      dlProg (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) dlEff) :=
  proof_dlProg_der

/-- The effect of the program has no predicate. -/
theorem dlEff_has (π : Pred) : ¬ dlEff.has π := fun h =>
  Fx.not_has_none π (Fx.has_both.1 (Fx.has_both.1 h).2).1

/-- The program is valid at its precondition. -/
theorem dlProg_valid : CValidReg9BA
    (.arr .unit ((Ref.obsAD16 (thrD16 𝔸) [.unit] ⊤ ∅).star AssnD16.emp) Fx.one)
    (dlProg (𝔸 := 𝔸)) (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) :=
  (Ref.CDerOn9BA.valid_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16 (fun h => h.1 rfl)
    (fun h => h.2 rfl) (dlProg_der (Ax := fun _ _ _ _ => False))).1

/-! ## Every run is stuck -/

/-- The tree of the program has the shape of `Thread/UnitDeadlock.lean`. -/
theorem dlProg_deadlock (γ : (modelD16 𝔸).env []) :
    Pool.Deadlock 𝔸 (modelD16 𝔸).sig (thrD16 𝔸).Fml ((modelD16 𝔸).lab (.arr .unit))
      ((dlProg (𝔸 := 𝔸)).den γ) :=
  proof_dlProg_deadlock γ

/-- **(N3), `nb`.**  The unit of the program does not have `nb` at its precondition: it makes its
lock and its child, no token of them leaves, and every run of its pool is stuck. -/
theorem n3_not_nb : ¬ CUnitReg .nb (dlProg (𝔸 := 𝔸)) (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) :=
  proof_n3_not_nb

/-- **(N3), `ro`.**  The unit of the program does not have `ro` at its precondition. -/
theorem n3_not_ro : ¬ CUnitReg .ro (dlProg (𝔸 := 𝔸)) (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) :=
  proof_n3_not_ro

/-- **(N3).**  A program that has a type in the partial mode, without `eq-effect`, and that is
valid, whose unit has neither `nb` nor `ro`: a unit that leaks nothing can be stuck. -/
theorem n3 :
    CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) (fun _ _ _ _ => False) (fun _ => CRuleD16.NoEqEffect) (.reg .part
      (.arr .unit ((Ref.obsAD16 (thrD16 𝔸) [.unit] ⊤ ∅).star AssnD16.emp) Fx.one)
      dlProg (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) dlEff) ∧
    ¬ CUnitReg .nb (dlProg (𝔸 := 𝔸)) (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) ∧
    ¬ CUnitReg .ro (dlProg (𝔸 := 𝔸)) (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) :=
  ⟨dlProg_der, n3_not_nb, n3_not_ro⟩

end

end Std

end SSA
