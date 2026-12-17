module

public import Silmaril.SSA.AcquireChoice.Invariant.Defs
public import Silmaril.SSA.Krishnaswami.Std.Thr.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Held.Thms

/-!
# Precision follows from agreement of annotations at a common key

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/total-runs.md` §10.2 X5(c)–(d),
revision `aa55df56b101537cecd84b3411535fad12ca07fb`. Independent Silmaril proof.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/acquire-choice.md`.
-/

@[expose] public section

namespace SSA.Pool.AcquireChoice.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

noncomputable section

theorem precise (φ : Formula) : Precise sem φ := by
  rintro z p q hp hq sp sq
  rcases φ with _ | (_ | i)
  · exact hp.trans hq.symm
  · exact hp.trans hq.symm
  obtain ⟨b, rfl⟩ := hp
  obtain ⟨d, rfl⟩ := hq
  obtain ⟨c, hc, _⟩ := cell_sub sp
  have he := (cell_sub_fml sp hc).1.symm.trans (cell_sub_fml sq hc).1
  cases b <;> cases d <;> first | rfl | contradiction

theorem noHeld (φ : Formula) (r : Resource) (hr : r ∈ sem φ) : NoHeld r := by
  rcases φ with _ | (_ | i)
  · rw [show r = emp from hr]; exact noHeld_emp
  · rw [show r = emp from hr]; exact noHeld_emp
  obtain ⟨b, rfl⟩ := hr
  exact noHeld_cell_iff.mpr (by cases b <;> rfl)

theorem equivariant (π : FinPerm ℕ) (φ : Formula) (r : Resource) (hr : r ∈ sem φ) :
    π • r ∈ sem (π • φ) := by
  rcases φ with _ | (_ | i)
  · rw [show r = emp from hr]; exact NomSepAlg.smul_emp π
  · rw [show r = emp from hr]; exact NomSepAlg.smul_emp π
  obtain ⟨b, rfl⟩ := hr
  refine ⟨b, ?_⟩
  unfold parcel
  rw [smul_cell π]
  cases b <;> rfl

theorem supp_parcel (i : ℕ) (b : Bool) : supp (𝔸 := ℕ) (parcel i b) = {i} := by
  rw [parcel, supp_cell]
  cases b
  · change insert i (supp (𝔸 := ℕ) lo) = {i}; rw [lo, supp_none]; rfl
  · change insert i (supp (𝔸 := ℕ) hi) = {i}; rw [hi, supp_some, supp_none]; rfl

theorem parcel_ne (i : ℕ) : parcel i false ≠ parcel i true := by
  intro e
  have h := congrArg (fun p : Resource => p.2.2.1.val i) e
  change (FMap.single i (inner false)).val i = (FMap.single i (inner true)).val i at h
  rw [FMap.val_single_self, FMap.val_single_self] at h
  cases congrArg LCell.fml (Option.some.inj h)

/-! ## Limit of the standard formula language -/

variable {A : Type} [DecidableEq A] [Infinite A]

theorem standard_fixed_tokens (φ : Std.Fml A) {p q : Part A (Heap A) (Std.Fml A)}
    (hp : p ∈ φ.sem) (hq : q ∈ φ.sem) : p.2 = q.2 := by
  obtain ⟨f, n⟩ := φ
  change p ∈ f.sem at hp
  change q ∈ f.sem at hq
  induction f generalizing p q with
  | emp | pt | lock | hdl => exact congrArg Prod.snd (hp.trans hq.symm)
  | ptAny l =>
    obtain ⟨_, rfl⟩ := hp
    obtain ⟨_, rfl⟩ := hq
    rfl
  | star f g ih jh =>
    obtain ⟨a, b, ha, hb, hab⟩ := hp
    obtain ⟨c, d, hc, hd, hcd⟩ := hq
    have j := hab.2
    rw [ih ha hc, jh hb hd] at j
    exact join_func j hcd.2

theorem standard_not_mixed (φ L H : Std.Fml A) (i : A) :
    ¬ (cell (Heap A) i (halfCell false L) ∈ φ.sem ∧
      cell (Heap A) i (LCell.full false H) ∈ φ.sem) := by
  rintro ⟨hp, hq⟩
  have e := standard_fixed_tokens φ hp hq
  have h := congrArg (fun t : Tok A (Std.Fml A) => t.2.1.val i) e
  change (FMap.single i _).val i = (FMap.single i _).val i at h
  rw [FMap.val_single_self, FMap.val_single_self] at h
  have bad := congrArg LCell.q (Option.some.inj h)
  change (1 / 2 : ℚ) = 1 at bad
  norm_num at bad

end
end SSA.Pool.AcquireChoice.Proofs
