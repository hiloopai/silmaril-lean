module

public import Silmaril.SSA.KrishnaswamiRunSafety.RA.Atomic.ObserveInst.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRunSafety.RA.Atomic.ObserveInst

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/ObserveInst.lean
   Revision 1df3cb17934d33043540b19d20eeca6dc938c1b3. See docs/ssa/ssa-v2/krishnaswami-run-safety.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

open _root_.SSA.Std (SEOpD16)

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

omit [Infinite 𝔸] in
/-- `y ↦ { [d ↦ y] }` is functional: a heap has one value at `d`. -/
theorem ptsFam_functional (d : 𝔸) : (ptsFam d).Functional :=
  proof_ptsFam_functional d

omit [Infinite 𝔸] in
theorem smul_ptsFam (π : FinPerm 𝔸) (d : 𝔸) : π • ptsFam d = ptsFam (π d) :=
  proof_smul_ptsFam π d

/-- The erasure of the memory with the one history `h` at `d`. -/
theorem erase_single (d : 𝔸) (h : Hist 𝔸) :
    (over 𝔸).erase (FMap.single d ⟨h⟩ : Mem 𝔸) = Heap.single d h.lastVal :=
  proof_erase_single d h

omit [Infinite 𝔸] in
theorem smul_obsK (π : FinPerm 𝔸) (d : 𝔸) : π • obsK Fml d = obsK Fml (π d) :=
  proof_smul_obsK π d

omit [Infinite 𝔸] in
theorem smul_obsC (π : FinPerm 𝔸) (d : 𝔸) : π • obsC Fml d = obsC Fml (π d) :=
  proof_smul_obsC π d

theorem smul_obsNode (π : FinPerm 𝔸) (d : 𝔸) :
    π • obsNode Fam Fml d = obsNode Fam Fml (π d) :=
  proof_smul_obsNode π d

omit [Infinite 𝔸] in
theorem smul_lkK (π : FinPerm 𝔸) (c k : 𝔸) : π • lkK Fml c k = lkK Fml (π c) (π k) :=
  proof_smul_lkK π c k

omit [Infinite 𝔸] in
theorem smul_lkC (π : FinPerm 𝔸) (c : 𝔸) : π • lkC Fml c = lkC Fml (π c) :=
  proof_smul_lkC π c

theorem smul_lkTail (π : FinPerm 𝔸) (k c : 𝔸) :
    π • lkTail Fam Fml k c = lkTail Fam Fml (π k) (π c) :=
  proof_smul_lkTail π k c

omit [Nominal 𝔸 Fml] in
/-- The tail of the second program is a node `observe`. -/
theorem lkTail_eq (k c : 𝔸) :
    lkTail Fam Fml k c =
      Tree.node (R := (thrSigF 𝔸 Fml (gsigW 𝔸 Fam)).R)
        ⟨.inl (.inr (.observe (.base .val))), liftW Fam (ptsFam c)⟩ fun x =>
          Tree.bind (inW Fam (unlockAt Fml k)) fun _ => Tree.ret x :=
  proof_lkTail_eq k c

namespace FlipSem

variable {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml} (S : FlipSem semR app)
  {s : Finset 𝔸}

include S in
theorem obsK_triple {d c : 𝔸} (hd : d ∈ s) :
    Protocols.ATriple semR app s (vstar (bitAt Fam Fml c) (ptsTo Fam Fml d (Val.num 7))) (obsK Fml d)
      (S.obsPost) :=
  proof_obsK_triple S hd

include S in
theorem obsC_triple {d : 𝔸} (hd : d ∈ s) :
    Protocols.ATriple semR app s (ptsTo Fam Fml d (Val.num 7)) (obsC Fml d) (S.obsPost) :=
  proof_obsC_triple S hd

include S in
/-- `{ emp } obsPre { d. ∃k c. at_1(k, Q_c) ∗ d ↦ 7 }`. -/
theorem obsPre_triple :
    Protocols.ATriple semR app s (vpure 𝔸 Fam Fml True) (obsPre Fml) (S.obsPost) :=
  proof_obsPre_triple S

include S in
/-- **The program is safe with the ghost step**, from the empty part, for the result `7`. -/
theorem obsAt_safe {D : Finset 𝔸} {V : RA.View 𝔸} (hV : supp (𝔸 := 𝔸) V ⊆ D) :
    ASafeW semR app (fun _ => {y : Val 𝔸 × RA.View 𝔸 × APart 𝔸 Fam Fml | y.1 = Val.num 7})
      (fun _ => ∅) D V (obsAt Fam Fml) emp :=
  proof_obsAt_safe S hV

include S in
theorem lkK_triple {c k : 𝔸} (hk : k ∈ s) (hc : c ∈ s) :
    Protocols.ATriple semR app s (atTok Fml 1 k (S.fam c)) (lkK Fml c k) (S.lkPost) :=
  proof_lkK_triple S hk hc

include S in
theorem lkC_triple {c : 𝔸} (hc : c ∈ s) :
    Protocols.ATriple semR app s (bitAt Fam Fml c) (lkC Fml c) (S.lkPost) :=
  proof_lkC_triple S hc

include S in
/-- `{ emp } lkPre { (k, c). at_1(k, Q_c) ∗ ∃b ∈ {0, 1}. c ↦ b }`. -/
theorem lkPre_triple :
    Protocols.ATriple semR app s (vpure 𝔸 Fam Fml True) (lkPre Fml) (S.lkPost) :=
  proof_lkPre_triple S

include S in
/-- **The second program is safe with the ghost step**, from the empty part, for a result that
is a bit.  The `observe` reads what `lock_at` took from the cell. -/
theorem obsLock_safe {D : Finset 𝔸} {V : RA.View 𝔸} (hV : supp (𝔸 := 𝔸) V ⊆ D) :
    ASafeW semR app
      (fun _ => {y : Val 𝔸 × RA.View 𝔸 × APart 𝔸 Fam Fml | y.1 = Val.num 0 ∨ y.1 = Val.num 1})
      (fun _ => ∅) D V (obsLock Fam Fml) emp :=
  proof_obsLock_safe S hV

end FlipSem

/-! ## The instance: closed -/

/-- **`obs_at` does not fault**: from any memory and at any view, no run of the RA pool on the
machine of the stage with the ghost step faults.  The `observe` does not fault, though the thread
has a cell that the ghost step does not read. -/
theorem obsAt_not_faults (m : Mem 𝔸) (V : RA.View 𝔸) :
    ¬ RPoolFaults (machW 𝔸 (Counting.IFam 𝔸))
      (St.init (Tree.forget (obsAt (Counting.IFam 𝔸) (Counting.IFml 𝔸))), Views.init V) m :=
  aSafeW_not_faults (D := supp (Counting.wholeOf m) ∪ supp V) (fun _ _ _ => subset_rfl)
    (fun _ _ _ => subset_rfl) ((Counting.flipSem (𝔸 := 𝔸)).obsAt_safe Finset.subset_union_right)
    (join_comm (join_emp (Counting.wholeOf m))) rfl rfl rfl Finset.subset_union_left

/-- **`obs_at` returns `7`**: a run that exits returns what the `observe` read. -/
theorem obsAt_exits {m m' : Mem 𝔸} {V V' : RA.View 𝔸} {N : Finset 𝔸} {x : Val 𝔸}
    (hx : RPoolExitsV (machW 𝔸 (Counting.IFam 𝔸))
      (St.init (Tree.forget (obsAt (Counting.IFam 𝔸) (Counting.IFml 𝔸))), Views.init V) m N x V' m') :
    x = Val.num 7 :=
  proof_obsAt_exits hx

/-- **`obs_lock` does not fault**: no run of the RA pool on the machine of the stage with the
ghost step faults.  The `observe` reads what the exchange of `lock_at` took from the cell. -/
theorem obsLock_not_faults (m : Mem 𝔸) (V : RA.View 𝔸) :
    ¬ RPoolFaults (machW 𝔸 (Counting.IFam 𝔸))
      (St.init (Tree.forget (obsLock (Counting.IFam 𝔸) (Counting.IFml 𝔸))), Views.init V) m :=
  aSafeW_not_faults (D := supp (Counting.wholeOf m) ∪ supp V) (fun _ _ _ => subset_rfl)
    (fun _ _ _ => subset_rfl) ((Counting.flipSem (𝔸 := 𝔸)).obsLock_safe Finset.subset_union_right)
    (join_comm (join_emp (Counting.wholeOf m))) rfl rfl rfl Finset.subset_union_left

/-- **`obs_lock` returns a bit**: a run that exits returns `0` or `1`, what the `observe` read
of the location that the lock protects. -/
theorem obsLock_exits_bit {m m' : Mem 𝔸} {V V' : RA.View 𝔸} {N : Finset 𝔸} {x : Val 𝔸}
    (hx : RPoolExitsV (machW 𝔸 (Counting.IFam 𝔸))
      (St.init (Tree.forget (obsLock (Counting.IFam 𝔸) (Counting.IFml 𝔸))), Views.init V) m N x V' m') :
    x = Val.num 0 ∨ x = Val.num 1 :=
  proof_obsLock_exits_bit hx

end Atomic

end RAV

end SSA
