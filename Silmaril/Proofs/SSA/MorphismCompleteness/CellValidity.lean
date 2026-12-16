module

public import Silmaril.SSA.MorphismCompleteness.CellLocality
import Silmaril.Proofs.SSA.MorphismCompleteness.CellFresh
import Silmaril.Proofs.SSA.MorphismCompleteness.CellRefill

/-!
# Sequential validity with reserved physical cells

New proofs for Neel Krishnaswami's §5.1, C1. See `NOTICES/KrishnaswamiSSA`.
-/

public section
noncomputable section

namespace Silmaril.SSA.MorphismCompleteness.CellRules.ReservedHeap.Proofs

open _root_.SSA Nom SepAlg Ref Std HeapTypicality Machine
open HeapTypicality.Reserved (encode decode cell implementation)
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N]

local notation "J" => Implementation.model (implementation N)
local notation "K" => implementation N
local notation "C" => reserved N

variable {Γ : Ctx sig} {k : sig.LTy} {w : Heap N}

variable {L : LTyR (implementation N).model Γ k}
    {P : Assn (implementation N).model Γ} {r s : RTm (implementation N).model Γ k .reg}

/-- Agreement for all thirteen schemas and primitive exchange. The two
safety hypotheses can use any exits. In particular they exclude ghost
accesses to physical cells that do not represent a logical value. -/
theorem agree (e : Rule K C (Reserved.specs N) P r s)
    (hr : ∀ γ h, h ∈ P.sat γ → ∀ g w, Join h g w → ¬ (J).M.Faults (r.den γ) w)
    (hs : ∀ γ h, h ∈ P.sat γ → ∀ g w, Join h g w → ¬ (J).M.Faults (s.den γ) w) :
    AgreeReg r s P := by
  intro γ h hh g w hj
  have hn := hr γ h hh g w hj
  have hm := hs γ h hh g w hj
  cases e with
  | read l v t hp =>
    rw [readOut _ _ _ (known (hp γ hh) hj), RTm.den_subst₁]
  | writeSame l v _ hp =>
    have eq := known (hp γ hh) hj
    rw [writeOut _ _ _ _ (Heap.mem_dom_of_eq_some eq), set_eq_self eq, RTm.den_wk]
  | writeWrite l v u t =>
    have hl := canWrite l v γ _ hn
    rw [writeOut _ _ _ _ hl, writeOut, val_wk', val_wk', set_set,
      writeOut _ _ _ _ hl, RTm.den_wk, RTm.den_wk]
    rw [val_wk', Heap.set_dom]
    exact Finset.mem_insert_self _ _
  | writeFree l v t =>
    have hl := canWrite l v γ _ hn
    rw [writeOut _ _ _ _ hl, freeOut, val_wk', erase_set_eq,
      freeOut _ _ _ hl, RTm.den_wk, RTm.den_wk]
    rw [val_wk', Heap.set_dom]
    exact Finset.mem_insert_self _ _
  | allocWrite v u t => exact allocWrite v γ u t
  | allocFree v _ => exact allocFree v γ s
  | allocNew v t => exact allocNew v γ t
  | commute f f' v u x y t hp =>
    exact CellRules.commute Reserved.equivariant Reserved.noInvent Heap.w1 Reserved.spec_valid
      locality f f' v u x y t hp γ h hh g w hj
  | freeExhale l t =>
    obtain ⟨_, hb⟩ := removable l γ (not_faults_of_bind equiv ((RTm.lam t).funSupports_den γ) hm)
    rw [freeOut _ _ _ (Heap.mem_dom_of_eq_some hb)]
    exact (exhaleOut l γ hb ((RTm.lam t).funSupports_den γ)).symm
  | readObserve l t =>
    obtain ⟨_, hb, st⟩ := observable l γ (not_faults_of_bind equiv ((RTm.lam t).funSupports_den γ) hm)
    rw [readOut _ _ _ hb]
    symm
    exact out_op_bind_uniq equiv invent ((RTm.lam t).funSupports_den γ) st
  | writeRefill l v t =>
    let u : RTm J (.unit :: Γ) k .reg := .inhale .unit (point K C l v).wk.wk t.wk.wk
    obtain ⟨_, hb⟩ := removable l γ (not_faults_of_bind equiv ((RTm.lam u).funSupports_den γ) hm)
    exact writeRefill l v γ t hb
  | writeHavoc l v t =>
    obtain ⟨_, hb⟩ := canHavoc l γ _ hm
    exact writeHavoc l v γ t hb
  | havocFree l t =>
    obtain ⟨_, hb⟩ := canHavoc l γ _ hn
    exact havocFree l γ t hb
  | havocWrite l v t =>
    obtain ⟨_, hb⟩ := canHavoc l γ _ hn
    exact havocWrite l v γ t hb

end Silmaril.SSA.MorphismCompleteness.CellRules.ReservedHeap.Proofs
