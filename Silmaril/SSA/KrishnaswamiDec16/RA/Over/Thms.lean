module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Over.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.RA.Over

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Over.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

namespace Over

variable {S : ActSig.{0}} {W : Type} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {Mem : Type} [NomSepAlg 𝔸 Mem] (R : Over M Mem)

/-- (RA-A′), as sets of classes: the outcomes of an action at a view, erased, are the outcomes of
the SC action from the erased memory. -/
theorem step_erase (k : S.Kind) (a : S.Arg k) (V : RA.View 𝔸) (m : Mem)
    {O' : Set (Res 𝔸 ((S.Ret k × RA.View 𝔸) × Mem))}
    (hstep : R.MR.step (⟨k, (a, V)⟩ : (S.withView 𝔸).Act) m = some O') :
    M.step ⟨k, a⟩ (R.erase m) = some (R.eraseOut k '' O') :=
  proof_step_erase R k a V m hstep

/-- (RA-A′): an action at a view faults, or its outcomes erased are the outcomes of the SC action
from the erased memory.  The RA machine is the SC machine with one more fault. -/
theorem step_fault_or (k : S.Kind) (a : S.Arg k) (V : RA.View 𝔸) (m : Mem) :
    R.MR.step (⟨k, (a, V)⟩ : (S.withView 𝔸).Act) m = none ∨
      (R.MR.step (⟨k, (a, V)⟩ : (S.withView 𝔸).Act) m).map (fun O' => R.eraseOut k '' O') =
        M.step ⟨k, a⟩ (R.erase m) :=
  proof_step_fault_or R k a V m

/-! ### What an `Over` makes true of its SC machine -/

include R in
/-- (W1) for the states of the SC machine. -/
theorem sc_w1 : NomSepAlg.W1 𝔸 W :=
  proof_sc_w1 R

theorem eraseOut_smul (k : S.Kind) (π : FinPerm 𝔸)
    (o : Res 𝔸 ((S.Ret k × RA.View 𝔸) × Mem)) : R.eraseOut k (π • o) = π • R.eraseOut k o :=
  proof_eraseOut_smul R k π o

/-- At a view that is current for the memory, the action at the view does not fault where the SC
action does not, and its outcomes erased are those of the SC action. -/
theorem step_erase_cur (k : S.Kind) (a : S.Arg k) {V : RA.View 𝔸} {m : Mem} (hc : R.Cur V m) :
    M.step ⟨k, a⟩ (R.erase m) =
      (R.MR.step (⟨k, (a, V)⟩ : (S.withView 𝔸).Act) m).map fun O' => R.eraseOut k '' O' :=
  proof_step_erase_cur R k a hc

/-- The step of the SC machine from a state is the step at the view `vlift h` from `lift h`,
erased. -/
theorem sc_step (k : S.Kind) (a : S.Arg k) (h : W) :
    M.step ⟨k, a⟩ h =
      (R.MR.step (⟨k, (a, R.vlift h)⟩ : (S.withView 𝔸).Act) (R.lift h)).map
        fun O' => R.eraseOut k '' O' :=
  proof_sc_step R k a h

include R in
/-- (I8): the SC machine is equivariant. -/
theorem sc_equivariant : M.Equivariant :=
  proof_sc_equivariant R

include R in
/-- (I8): the SC machine invents no name. -/
theorem sc_noInvent : M.NoInvent :=
  proof_sc_noInvent R

/-- A step of the SC machine from `h · g`, where it does not fault from `h`, as a step at a view
from a memory `m₁ · m₂` over it: the step at the view, the new part, and the frame. -/
theorem sc_step_split {k : S.Kind} {a : S.Arg k} {h g w : W}
    (h0 : M.step ⟨k, a⟩ h ≠ none) (hj : Join h g w) :
    ∃ m₁ m₂, Join m₁ m₂ (R.lift w) ∧ R.erase m₁ = h ∧ R.erase m₂ = g ∧
      R.Cur (R.vlift w) m₁ ∧
      R.MR.step (⟨k, (a, R.vlift w)⟩ : (S.withView 𝔸).Act) (R.lift w) ≠ none :=
  proof_sc_step_split R h0 hj

include R in
/-- (I9): every action of the SC machine is local. -/
theorem sc_localAct (a : S.Act) : M.LocalAct a :=
  proof_sc_localAct R a

end Over

end RAV

end SSA
