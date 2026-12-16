module

public import Silmaril.SSA.KrishnaswamiErasure.RA.Cons.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Cons.lean
   Revision 38a3f6c3eb04c11840c4aebe570a09fdc1219ede. See docs/ssa/ssa-v2/krishnaswami-erasure.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

namespace Erasure

variable {W : Type} [NomSepAlg 𝔸 W] {Mem : Type} [NomSepAlg 𝔸 Mem] (R : Erasure 𝔸 W Mem)
  {Fml : Type} [Nominal 𝔸 Fml]

theorem proof_supp_eraseP (p : Part 𝔸 Mem Fml) : supp (𝔸 := 𝔸) (R.eraseP p) ⊆ supp p := by
  have e : supp (𝔸 := 𝔸) p = supp p.1 ∪ supp p.2 := supp_prod p.1 p.2
  have e' : supp (𝔸 := 𝔸) (R.eraseP p) = supp (R.erase p.1) ∪ supp p.2 := supp_prod _ _
  rw [e, e']
  exact Finset.union_subset_union_left (R.supp_erase p.1)

variable {R}

theorem CurIn.proof_split {V : RA.View 𝔸} {D : Finset 𝔸} {p q r : Part 𝔸 Mem Fml}
    (hr : R.CurIn V D r) (hj : Join p q r) : R.CurIn V D p ∧ R.CurIn V D q := by
  have e := R.w1 _ _ _ hj.1
  obtain ⟨h1, h2⟩ := (R.cur_join hj.1).1 hr.1
  exact ⟨⟨h1, (e ▸ Finset.subset_union_left : supp (𝔸 := 𝔸) p.1 ⊆ supp r.1).trans hr.2⟩,
    ⟨h2, (e ▸ Finset.subset_union_right : supp (𝔸 := 𝔸) q.1 ⊆ supp r.1).trans hr.2⟩⟩

variable (R)

variable (sem : Fml → Set (Part 𝔸 W Fml)) {X : Type} [Nominal 𝔸 X]

theorem proof_rPrecise_semUp_of {P : Fml} (h : Precise sem P) : RPrecise (R.semUp sem) P := by
  intro V z p p' hp hp' hs hs'
  obtain ⟨r, hr⟩ := hs
  obtain ⟨r', hr'⟩ := hs'
  exact R.eraseP_inj_of_sub ⟨r, hr⟩ ⟨r', hr'⟩
    (h (R.eraseP z) _ _ hp.1 hp'.1 ⟨_, R.eraseP_join hr⟩ ⟨_, R.eraseP_join hr'⟩)

end Erasure

end RAV

end SSA
