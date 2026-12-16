module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Over.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Over.lean
   Revision 38a3f6c3eb04c11840c4aebe570a09fdc1219ede. See docs/ssa/ssa-v2/krishnaswami-erasure.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- **An erasure of memories**: memories `Mem` with an erasure to states `W`, and "the view is
current for the memory".  It is what a safety relation of RA uses to read a holding: no machine is
in it, and no memory over a state.  An `OverErasure` extends it; so does the erasure of a stage that is
not over an SC machine (`RA/Atomic/StageErase.lean`). -/
structure Erasure (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] (W : Type) [NomSepAlg 𝔸 W]
    (Mem : Type) [NomSepAlg 𝔸 Mem] where
  /-- (W1) for the memories -/
  w1 : NomSepAlg.W1 𝔸 Mem
  /-- the erasure of a memory: a state of the SC machine -/
  erase : Mem → W
  /-- the erasure is equivariant -/
  erase_smul : ∀ (π : FinPerm 𝔸) (m : Mem), erase (π • m) = π • erase m
  /-- the erasure of a product is the product of the erasures -/
  erase_join : ∀ {m₁ m₂ m : Mem}, Join m₁ m₂ m → Join (erase m₁) (erase m₂) (erase m)
  /-- two memories have a product if their erasures have -/
  join_of_erase : ∀ {m₁ m₂ : Mem} {h : W}, Join (erase m₁) (erase m₂) h →
    ∃ m, Join m₁ m₂ m ∧ erase m = h
  /-- a memory over a product is a product of memories over the factors -/
  erase_split : ∀ {m : Mem} {h₁ h₂ : W}, Join h₁ h₂ (erase m) →
    ∃ m₁ m₂, Join m₁ m₂ m ∧ erase m₁ = h₁ ∧ erase m₂ = h₂
  /-- in one way only -/
  erase_split_unique : ∀ {m m₁ m₂ m₁' m₂' : Mem}, Join m₁ m₂ m → Join m₁' m₂' m →
    erase m₁ = erase m₁' → m₁ = m₁'
  /-- the erasure has no name that the memory has not -/
  supp_erase : ∀ m : Mem, supp (𝔸 := 𝔸) (erase m) ⊆ supp m
  /-- the view is current for the memory -/
  Cur : RA.View 𝔸 → Mem → Prop
  cur_mono : ∀ {V V' : RA.View 𝔸} {p : Mem}, Cur V p → V ≤ V' → Cur V' p
  cur_smul : ∀ {V : RA.View 𝔸} {p : Mem}, Cur V p → ∀ π : FinPerm 𝔸, Cur (π • V) (π • p)
  cur_emp : ∀ V : RA.View 𝔸, Cur V emp
  cur_join : ∀ {V : RA.View 𝔸} {p q m : Mem}, Join p q m → (Cur V m ↔ Cur V p ∧ Cur V q)

/-- An RA machine over the SC machine `M`: memories `Mem` with an erasure to the states of `M`, a
machine `MR` on them over the signature with views, currency, and the action lemmas. -/
structure OverErasure {S : ActSig.{0}} {W : Type} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [NomSepAlg 𝔸 W] (M : Machine 𝔸 S W) (Mem : Type) [NomSepAlg 𝔸 Mem]
    extends Erasure 𝔸 W Mem where
  /-- a memory over each state -/
  lift : W → Mem
  /-- a view that is current for it -/
  vlift : W → RA.View 𝔸
  erase_lift : ∀ h : W, erase (lift h) = h
  supp_lift : ∀ h : W, supp (𝔸 := 𝔸) (lift h) = supp h
  supp_vlift : ∀ h : W, supp (𝔸 := 𝔸) (vlift h) ⊆ supp h
  /-- the RA machine: the actions of `S` at a view, on the memories -/
  MR : Machine 𝔸 (S.withView 𝔸) Mem
  /-- (RA-M) -/
  equivariant : MR.Equivariant
  /-- (RA-M) -/
  noInvent : MR.NoInvent
  /-- (RA-L) -/
  localAct : ∀ a : (S.withView 𝔸).Act, MR.LocalAct a
  cur_lift : ∀ h : W, Cur (vlift h) (lift h)
  /-- (RA-A) (0): where the SC action faults from the erasure, the action at a view faults -/
  act_fault : ∀ (k : S.Kind) (a : S.Arg k) (V : RA.View 𝔸) (m : Mem),
    M.step ⟨k, a⟩ (erase m) = none → MR.step (⟨k, (a, V)⟩ : (S.withView 𝔸).Act) m = none
  /-- (RA-A′): a step at a view erases to a step of the SC action, with the same result and the
  same new names, and the view does not go back -/
  act_erase : ∀ (k : S.Kind) (a : S.Arg k) (V : RA.View 𝔸) (m : Mem) (B : Finset 𝔸) (b : S.Ret k)
    (V' : RA.View 𝔸) (m' : Mem),
    MR.ActStep (⟨k, (a, V)⟩ : (S.withView 𝔸).Act) m B (b, V') m' →
      M.ActStep ⟨k, a⟩ (erase m) B b (erase m') ∧ V ≤ V'
  /-- (RA-A′): if the action at a view does not fault, a step of the SC action from the erasure
  whose new names are new to the argument, the view and the memory is the erasure of a step at
  the view -/
  act_lift : ∀ (k : S.Kind) (a : S.Arg k) (V : RA.View 𝔸) (m : Mem),
    MR.step (⟨k, (a, V)⟩ : (S.withView 𝔸).Act) m ≠ none →
      ∀ (B : Finset 𝔸) (b : S.Ret k) (h' : W), M.ActStep ⟨k, a⟩ (erase m) B b h' →
        Disjoint B (supp a) → Disjoint B (supp V) → Disjoint B (supp m) →
          ∃ V' m', MR.ActStep (⟨k, (a, V)⟩ : (S.withView 𝔸).Act) m B (b, V') m' ∧ erase m' = h'
  /-- (RA-A) (1): at a current view, where the SC action does not fault from the erasure of the
  part, the action does not fault beside any frame -/
  act_safe : ∀ (k : S.Kind) (a : S.Arg k) {V : RA.View 𝔸} {p g m : Mem}, Cur V p → Join p g m →
    M.step ⟨k, a⟩ (erase p) ≠ none → MR.step (⟨k, (a, V)⟩ : (S.withView 𝔸).Act) m ≠ none
  /-- (RA-A) (2): then a step leaves the frame, and the new view is current for the new part.  The
  names of the new view are names of the argument, the view or the result; those of the new part
  may also be names of the part -/
  act_cur : ∀ (k : S.Kind) (a : S.Arg k) {V : RA.View 𝔸} {p g m : Mem}, Cur V p → Join p g m →
    M.step ⟨k, a⟩ (erase p) ≠ none →
      ∀ (B : Finset 𝔸) (b : S.Ret k) (V' : RA.View 𝔸) (m' : Mem),
        MR.ActStep (⟨k, (a, V)⟩ : (S.withView 𝔸).Act) m B (b, V') m' →
          ∃ p', Join p' g m' ∧ Cur V' p' ∧
            supp (𝔸 := 𝔸) V' ⊆ supp a ∪ supp V ∪ supp b ∧
            supp (𝔸 := 𝔸) p' ⊆ supp a ∪ supp V ∪ supp p ∪ supp b

namespace Erasure

variable {W : Type} [NomSepAlg 𝔸 W] {Mem : Type} [NomSepAlg 𝔸 Mem] (R : Erasure 𝔸 W Mem)

/-- The erasure of the empty memory is the empty state. -/
theorem erase_emp : R.erase (emp : Mem) = emp :=
  join_cancel (R.erase_join (join_emp (emp : Mem))) (join_comm (join_emp _))

/-- The second memory of a split is unique too. -/
theorem erase_split_unique_right {m m₁ m₂ m₁' m₂' : Mem} (hj : Join m₁ m₂ m)
    (hj' : Join m₁' m₂' m) (e : R.erase m₂ = R.erase m₂') : m₂ = m₂' :=
  R.erase_split_unique (join_comm hj) (join_comm hj') e

end Erasure

/-! ## Silmaril conversions to the existing machine API -/

variable {S : ActSig.{0}} {W : Type} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {Mem : Type} [NomSepAlg 𝔸 Mem]

/-- The memory and currency laws alone. -/
abbrev Over.toErasure (R : Over M Mem) : Erasure 𝔸 W Mem where
  w1 := R.w1
  erase := R.erase
  erase_smul := R.erase_smul
  erase_join := R.erase_join
  join_of_erase := R.join_of_erase
  erase_split := R.erase_split
  erase_split_unique := R.erase_split_unique
  supp_erase := R.supp_erase
  Cur := R.Cur
  cur_mono := R.cur_mono
  cur_smul := R.cur_smul
  cur_emp := R.cur_emp
  cur_join := R.cur_join

/-- Group the erasure fields while keeping both the lift and the RA machine. -/
abbrev Over.groupErasure (R : Over M Mem) : OverErasure M Mem where
  toErasure := R.toErasure
  lift := R.lift
  vlift := R.vlift
  erase_lift := R.erase_lift
  supp_lift := R.supp_lift
  supp_vlift := R.supp_vlift
  MR := R.MR
  equivariant := R.equivariant
  noInvent := R.noInvent
  localAct := R.localAct
  cur_lift := R.cur_lift
  act_fault := R.act_fault
  act_erase := R.act_erase
  act_lift := R.act_lift
  act_safe := R.act_safe
  act_cur := R.act_cur

/-- Run the existing machine proofs on a record with an erasure parent. -/
abbrev OverErasure.flat (R : OverErasure M Mem) : Over M Mem where
  w1 := R.w1
  erase := R.erase
  erase_smul := R.erase_smul
  erase_join := R.erase_join
  join_of_erase := R.join_of_erase
  erase_split := R.erase_split
  erase_split_unique := R.erase_split_unique
  supp_erase := R.supp_erase
  Cur := R.Cur
  cur_mono := R.cur_mono
  cur_smul := R.cur_smul
  cur_emp := R.cur_emp
  cur_join := R.cur_join
  lift := R.lift
  vlift := R.vlift
  erase_lift := R.erase_lift
  supp_lift := R.supp_lift
  supp_vlift := R.supp_vlift
  MR := R.MR
  equivariant := R.equivariant
  noInvent := R.noInvent
  localAct := R.localAct
  cur_lift := R.cur_lift
  act_fault := R.act_fault
  act_erase := R.act_erase
  act_lift := R.act_lift
  act_safe := R.act_safe
  act_cur := R.act_cur

/-- The constructor with an erasure parent, returning the original machine type. -/
abbrev Over.ofErasure (E : Erasure 𝔸 W Mem) :=
  fun lift vlift erase_lift supp_lift supp_vlift MR equivariant noInvent localAct
      cur_lift act_fault act_erase act_lift act_safe act_cur =>
    (OverErasure.mk (M := M) E lift vlift erase_lift supp_lift supp_vlift MR
      equivariant noInvent localAct cur_lift act_fault act_erase act_lift act_safe act_cur).flat

theorem Over.flat_groupErasure (R : Over M Mem) : R.groupErasure.flat = R := rfl

theorem OverErasure.groupErasure_flat (R : OverErasure M Mem) : R.flat.groupErasure = R := rfl

end RAV
end SSA
