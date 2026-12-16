module

public import Silmaril.SSA.LocalDivergence.Relay.Nominal.Thms
public import Silmaril.SSA.LocalDivergence.Relay.Sem.Defs

/-! Lock shares and precise formulas in Neel Krishnaswami's pool calculus.
See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section
namespace SSA.LocalDivergence.Relay.Proofs
open Nom SepAlg
open scoped ProdAlg

theorem join_fraction (ℓ : ℤ) (i : ℕ) (b : Bool) (f : Formula) :
    Join (cell World ℓ (fraction (i + 1) b f)) (cell World ℓ (fraction (i + 1) false f))
      (cell World ℓ (fraction i b f)) := by
  refine ⟨join_emp _, join_emp _, FMap.join_iff.mpr ?_, join_emp _⟩
  intro a
  by_cases ha : a = ℓ
  · subst a
    simp only [cell, FMap.val_single_self, OJoin.some_iff, LCell.cjoin_iff, fraction]
    rw [pow_succ, ← div_div, add_halves]
    simp
  · simp only [cell, FMap.val_single_of_ne ha, OJoin.none_left_iff]

theorem seal_agree {y : ℤ} {c d : Credit} {i j : ℕ} {z : PartR}
    (hc : Sub (sealPart y c i) z) (hd : Sub (sealPart y d j) z) : c = d := by
  obtain ⟨_, hv, _⟩ := cell_sub hc
  obtain ⟨_, jc⟩ := hc
  obtain ⟨_, jd⟩ := hd
  exact Formula.credential.inj ((join_cell_fml jc hv).symm.trans (join_cell_fml jd hv))

theorem payload_sub {m : Msg} {z : PartR} (h : Sub (payload m) z) : z.1 = some ⟨m⟩ := by
  obtain ⟨_, hj⟩ := h.fst
  exact (join_register.mp (join_comm hj)).2

theorem precise (f : Formula) : Precise sem f := by
  intro z p q hp hq hsub hsub'
  cases f with
  | done => exact hp.elim
  | credential => exact hp.trans hq.symm
  | send => exact join_func hp hq
  | channel =>
    obtain ⟨m, rfl⟩ := hp
    obtain ⟨m', rfl⟩ := hq
    have h := Option.some.inj ((payload_sub hsub).symm.trans (payload_sub hsub'))
    exact congrArg payload (congrArg Excl.val h)
  | sign =>
    obtain ⟨c, _, rfl⟩ := hp
    obtain ⟨d, _, rfl⟩ := hq
    rw [seal_agree hsub hsub']

theorem permits_smul (π : FinPerm ℤ) (c : Credit) (x : ℤ) (n : ℕ) :
    permits (π • c) (π x) n ↔ permits c x n := by
  cases c <;> simp only [smul_credit_inl, smul_credit_inr, permits, Equiv.apply_eq_iff_eq]

theorem smul_attachment (π : FinPerm ℤ) (m : Msg) : π • attachment m = attachment (π • m) := by
  cases m <;> first | exact NomSepAlg.smul_emp π | exact smul_cell π _ _

theorem smul_payload (π : FinPerm ℤ) (m : Msg) : π • payload m = payload (π • m) := by
  have h := congrArg Prod.snd (smul_attachment π m)
  exact Prod.ext rfl h

theorem sem_smul (π : FinPerm ℤ) (f : Formula) (r : PartR) (h : r ∈ sem f) :
    π • r ∈ sem (π • f) := by
  cases f with
  | done => exact h.elim
  | credential =>
    subst r
    exact NomSepAlg.smul_emp π
  | channel =>
    obtain ⟨m, rfl⟩ := h
    exact ⟨π • m, (smul_payload π m).symm⟩
  | sign y x n =>
    obtain ⟨c, hc, rfl⟩ := h
    exact ⟨π • c, (permits_smul π c x n).mpr hc, smul_cell π _ _⟩
  | send wire y c i =>
    change Join (handling wire i false) (sealPart y c 0) r at h
    have hj := NomSepAlg.join_smul π h
    rw [handling, sealPart, smul_cell, smul_cell] at hj
    exact hj

end SSA.LocalDivergence.Relay.Proofs
