module

public import Silmaril.SSA.KrishnaswamiErasure.RA.Cons.Defs
import Silmaril.Proofs.SSA.KrishnaswamiErasure.RA.Cons

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Cons.lean
   Revision 38a3f6c3eb04c11840c4aebe570a09fdc1219ede. See docs/ssa/ssa-v2/krishnaswami-erasure.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

namespace Erasure

variable {W : Type} [NomSepAlg 𝔸 W] {Mem : Type} [NomSepAlg 𝔸 Mem] (R : Erasure 𝔸 W Mem)
  {Fml : Type} [Nominal 𝔸 Fml]

theorem supp_eraseP (p : Part 𝔸 Mem Fml) : supp (𝔸 := 𝔸) (R.eraseP p) ⊆ supp p :=
  proof_supp_eraseP R p

variable {R}

omit [Nominal 𝔸 Fml] in
theorem CurIn.mono {V V' : RA.View 𝔸} {D D' : Finset 𝔸} {p : Part 𝔸 Mem Fml}
    (h : R.CurIn V D p) (hV : V ≤ V') (hD : D ⊆ D') : R.CurIn V' D' p :=
  ⟨R.cur_mono h.1 hV, h.2.trans hD⟩

theorem CurIn.join {V : RA.View 𝔸} {D : Finset 𝔸} {p q r : Part 𝔸 Mem Fml}
    (hp : R.CurIn V D p) (hq : R.CurIn V D q) (hj : Join p q r) : R.CurIn V D r :=
  ⟨(R.cur_join hj.1).2 ⟨hp.1, hq.1⟩, by
    rw [R.w1 _ _ _ hj.1]
    exact Finset.union_subset hp.2 hq.2⟩

theorem CurIn.split {V : RA.View 𝔸} {D : Finset 𝔸} {p q r : Part 𝔸 Mem Fml}
    (hr : R.CurIn V D r) (hj : Join p q r) : R.CurIn V D p ∧ R.CurIn V D q :=
  CurIn.proof_split hr hj

variable (R)

omit [Nominal 𝔸 Fml] in
/-- A part with tokens only is current at each view, and its memory has no name. -/
theorem curIn_tok (V : RA.View 𝔸) (D : Finset 𝔸) {t : Part 𝔸 Mem Fml} (ht : t.1 = emp) :
    R.CurIn V D t := by
  refine ⟨ht ▸ R.cur_emp V, ?_⟩
  rw [ht, NomSepAlg.supp_emp]
  exact Finset.empty_subset D

variable (sem : Fml → Set (Part 𝔸 W Fml)) {X : Type} [Nominal 𝔸 X]

omit [Nominal 𝔸 Fml] in
/-- (RA-K): the meaning of a formula is monotone in the view. -/
theorem semUp_mono : (R.semUp sem).Mono := fun _ _ _ hV _ hq => ⟨hq.1, R.cur_mono hq.2 hV⟩

omit [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
theorem upQ_empty :
    R.upQ (fun _ => (∅ : Set (X × Part 𝔸 W Fml))) = fun _ => ∅ :=
  funext fun _ => Set.eq_empty_iff_forall_notMem.2 fun _ h => h.1

omit [Nominal 𝔸 Fml] in
/-- The postcondition at `stop` of a child is the lift of the SC one. -/
theorem stopPost_semUp (Qf : Fml) : stopPost (R.semUp sem) Qf = R.upS (fun _ => sem Qf) :=
  rfl

omit [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
theorem upQ_mono {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} (h : ∀ D, Q D ⊆ Q' D) (D : Finset 𝔸) :
    R.upQ Q D ⊆ R.upQ Q' D :=
  fun _ hy => ⟨h D hy.1, hy.2⟩

omit [Nominal 𝔸 Fml] in
theorem upS_mono {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)} (h : ∀ D, Sp D ⊆ Sp' D)
    (D : Finset 𝔸) : R.upS Sp D ⊆ R.upS Sp' D :=
  fun _ hy => ⟨h D hy.1, hy.2⟩

/-- A formula that is precise is precise at each view, in the reading through the erasure.  No
lift is used. -/
theorem rPrecise_semUp_of {P : Fml} (h : Precise sem P) : RPrecise (R.semUp sem) P :=
  proof_rPrecise_semUp_of R sem h

end Erasure

end RAV

end SSA
