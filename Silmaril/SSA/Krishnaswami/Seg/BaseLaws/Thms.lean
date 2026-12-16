module

public import Silmaril.SSA.Krishnaswami.Seg.BaseLaws.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Seg.BaseLaws

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/BaseLaws.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe e u v w

namespace SSA.Seg

namespace Obs

variable {E : Type e} {X : Type u} {Y : Type v} {Z : Type w}

/-! ## Fixpoint -/

theorem dagger_fix (lab : E → Z → Prop) (f : Z → Obs E (Y ⊕ Z)) (z : Z) :
    dagger lab f z = bind (f z) (Sum.elim ret (dagger lab f)) :=
  proof_dagger_fix lab f z

section Nat

variable {Y' : Type*} (f : Z → Obs E (Y ⊕ Z)) (g : Y → Obs E Y')

variable {f g}

theorem natBody_round {m : Mark} {z z' : Z} :
    (m, Sum.inr z') ∈ (natBody f g z).ex ↔ (m, Sum.inr z') ∈ (f z).ex :=
  proof_natBody_round

theorem natBody_exit {m : Mark} {z : Z} {y' : Y'} :
    (m, Sum.inl y') ∈ (natBody f g z).ex ↔
      ∃ m₁ y m₂, (m₁, Sum.inl y) ∈ (f z).ex ∧ (m₂, y') ∈ (g y).ex ∧ m = m₁ * m₂ :=
  proof_natBody_exit

theorem natBody_dead {d : E} {z : Z} :
    d ∈ (natBody f g z).dead ↔ d ∈ (f z).dead ∨ ∃ m y, (m, Sum.inl y) ∈ (f z).ex ∧ d ∈ (g y).dead :=
  proof_natBody_dead

theorem natBody_inf {z : Z} :
    (natBody f g z).inf ↔ (f z).inf ∨ ∃ m y, (m, Sum.inl y) ∈ (f z).ex ∧ (g y).inf :=
  proof_natBody_inf

theorem natBody_reach {m : Mark} {z z' : Z} : Reach (natBody f g) m z z' ↔ Reach f m z z' :=
  proof_natBody_reach

theorem natBody_silAt {lab : E → Z → Prop} {d : E} {z : Z} :
    SilAt lab (natBody f g) d z ↔ SilAt lab f d z :=
  proof_natBody_silAt

theorem natBody_infM {z : Z} : InfM (natBody f g) z ↔ InfM f z :=
  proof_natBody_infM

/-- Naturality. -/
theorem dagger_nat (lab : E → Z → Prop) (f : Z → Obs E (Y ⊕ Z)) (g : Y → Obs E Y') (z : Z) :
    bind (dagger lab f z) g = dagger lab (natBody f g) z :=
  proof_dagger_nat lab f g z

/-- Naturality, for a function of the results. -/
theorem dagger_map (lab : E → Z → Prop) (f : Z → Obs E (Y ⊕ Z)) (t : Y → Y') (z : Z) :
    map t (dagger lab f z) = dagger lab (fun z => map (Sum.map t fun z' => z') (f z)) z :=
  proof_dagger_map lab f t z

end Nat

/-! ## Uniformity -/

section Unif

variable {Z' : Type*}

/-- `[inl, inr ∘ t]` as a function. -/
theorem elim_ret_ret {A B C : Type*} (a : A → C) (b : B → C) :
    (Sum.elim (fun x => (ret (a x) : Obs E C)) fun y => ret (b y)) =
      fun e => ret (Sum.elim a b e) :=
  proof_elim_ret_ret a b

/-- Uniformity: a function `t` of the loop states that keeps `lab`, and along which the body `g` is
the body `f`, takes the loop of `g` to the loop of `f`. -/
theorem dagger_unif (lab : E → Z → Prop) (lab' : E → Z' → Prop) (f : Z → Obs E (Y ⊕ Z))
    (g : Z' → Obs E (Y ⊕ Z')) (t : Z' → Z) (hlab : ∀ d z, lab d (t z) ↔ lab' d z)
    (h : ∀ z, f (t z) =
      bind (g z) (Sum.elim (fun y => ret (Sum.inl y)) fun z' => ret (Sum.inr (t z'))))
    (z : Z') : dagger lab f (t z) = dagger lab' g z :=
  proof_dagger_unif lab lab' f g t hlab h z

end Unif

/-! ## Monotonicity -/

theorem Reach.mono {f g : Z → Obs E (Y ⊕ Z)} (h : ∀ z, Le (f z) (g z)) {m : Mark} {z z' : Z}
    (hr : Reach f m z z') : Reach g m z z' :=
  Reach.proof_mono h hr

/-- `dagger` is monotone. -/
theorem dagger_mono (lab : E → Z → Prop) {f g : Z → Obs E (Y ⊕ Z)} (h : ∀ z, Le (f z) (g z))
    (z : Z) : Le (dagger lab f z) (dagger lab g z) :=
  proof_dagger_mono lab h z

end Obs

end SSA.Seg
