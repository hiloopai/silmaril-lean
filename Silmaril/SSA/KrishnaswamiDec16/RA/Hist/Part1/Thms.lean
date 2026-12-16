module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Hist.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.RA.Hist.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Hist.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom

namespace RAV

namespace Hist

variable {𝔸 : Type}

theorem ext_toHist {h h' : Hist 𝔸} (e : h.toHist = h'.toHist) : h = h' :=
  proof_ext_toHist e

theorem ext_msg {h h' : Hist 𝔸} (e : ∀ t, h.msg t = h'.msg t) : h = h' :=
  ext_toHist (RA.Hist.ext_msg (funext e))

theorem msg_zero (h : Hist 𝔸) : h.msg 0 = none := h.pos

/-- An entry has a timestamp that is at least `1`. -/
theorem pos_of_msg {h : Hist 𝔸} {t : ℕ} (ht : h.msg t ≠ none) : 0 < t :=
  Nat.pos_of_ne_zero fun e => ht (e ▸ h.pos)

/-- No entry is after the last. -/
theorem le_lastTs {h : Hist 𝔸} {t : ℕ} (ht : h.msg t ≠ none) : t ≤ h.lastTs :=
  proof_le_lastTs ht

theorem lastTs_eq {h : Hist 𝔸} {T : ℕ} (hT : h.msg T ≠ none)
    (hmax : ∀ t, h.msg t ≠ none → t ≤ T) : h.lastTs = T :=
  proof_lastTs_eq hT hmax

theorem msg_firstTs_ne (h : Hist 𝔸) : h.msg h.firstTs ≠ none :=
  @Nat.find_spec _ (Classical.decPred _) h.ne

/-- No entry is before the first. -/
theorem firstTs_le {h : Hist 𝔸} {t : ℕ} (ht : h.msg t ≠ none) : h.firstTs ≤ t :=
  @Nat.find_min' _ (Classical.decPred _) h.ne t ht

theorem firstTs_eq {h : Hist 𝔸} {T : ℕ} (hT : h.msg T ≠ none)
    (hmin : ∀ t, h.msg t ≠ none → T ≤ t) : h.firstTs = T :=
  Nat.le_antisymm (firstTs_le hT) (hmin _ h.msg_firstTs_ne)

theorem firstTs_le_lastTs (h : Hist 𝔸) : h.firstTs ≤ h.lastTs := firstTs_le h.msg_lastTs_ne

theorem firstTs_pos (h : Hist 𝔸) : 0 < h.firstTs := pos_of_msg h.msg_firstTs_ne

theorem lastTs_pos (h : Hist 𝔸) : 0 < h.lastTs := pos_of_msg h.msg_lastTs_ne

theorem msg_lastTs (h : Hist 𝔸) : h.msg h.lastTs = some h.last :=
  proof_msg_lastTs h

theorem last_eq {h : Hist 𝔸} {T : ℕ} {e : Val 𝔸 × RA.View 𝔸} (hT : h.msg T = some e)
    (hmax : ∀ t, h.msg t ≠ none → t ≤ T) : h.last = e :=
  proof_last_eq hT hmax

theorem one_msg (t : ℕ) (ht : 0 < t) (e : Val 𝔸 × RA.View 𝔸) (t' : ℕ) :
    (one t ht e).msg t' = if t' = t then some e else none := rfl

@[simp] theorem one_msg_self (t : ℕ) (ht : 0 < t) (e : Val 𝔸 × RA.View 𝔸) :
    (one t ht e).msg t = some e := RA.ifp rfl

theorem one_msg_ne {t t' : ℕ} (ht : 0 < t) (e : Val 𝔸 × RA.View 𝔸)
    (h : (one t ht e).msg t' ≠ none) : t' = t := by
  by_contra hne
  exact h (RA.ifn hne)

@[simp] theorem lastTs_one (t : ℕ) (ht : 0 < t) (e : Val 𝔸 × RA.View 𝔸) :
    (one t ht e).lastTs = t :=
  lastTs_eq (by rw [one_msg_self]; exact Option.some_ne_none e) fun _ h =>
    (one_msg_ne ht e h).le

@[simp] theorem firstTs_one (t : ℕ) (ht : 0 < t) (e : Val 𝔸 × RA.View 𝔸) :
    (one t ht e).firstTs = t :=
  firstTs_eq (by rw [one_msg_self]; exact Option.some_ne_none e) fun _ h =>
    (one_msg_ne ht e h).ge

@[simp] theorem last_one (t : ℕ) (ht : 0 < t) (e : Val 𝔸 × RA.View 𝔸) : (one t ht e).last = e :=
  last_eq (one_msg_self t ht e) fun _ h => (one_msg_ne ht e h).le

@[simp] theorem lastVal_one (t : ℕ) (ht : 0 < t) (v : Val 𝔸) (V : RA.View 𝔸) :
    (one t ht (v, V)).lastVal = v :=
  congrArg Prod.fst (last_one t ht (v, V))

@[simp] theorem lastVw_one (t : ℕ) (ht : 0 < t) (v : Val 𝔸) (V : RA.View 𝔸) :
    (one t ht (v, V)).lastVw = V :=
  congrArg Prod.snd (last_one t ht (v, V))

@[simp] theorem smul_toHist (π : FinPerm 𝔸) (h : Hist 𝔸) : (π • h).toHist = π • h.toHist := rfl

@[simp] theorem smul_msg (π : FinPerm 𝔸) (h : Hist 𝔸) (t : ℕ) : (π • h).msg t = π • h.msg t := rfl

/-- A permutation does not move the timestamps. -/
@[simp] theorem lastTs_smul (π : FinPerm 𝔸) (h : Hist 𝔸) : (π • h).lastTs = h.lastTs :=
  lastTs_eq (smul_ne_none.2 h.msg_lastTs_ne) fun _ ht => le_lastTs (smul_ne_none.1 ht)

@[simp] theorem firstTs_smul (π : FinPerm 𝔸) (h : Hist 𝔸) : (π • h).firstTs = h.firstTs :=
  firstTs_eq (smul_ne_none.2 h.msg_firstTs_ne) fun _ ht => firstTs_le (smul_ne_none.1 ht)

theorem last_smul (π : FinPerm 𝔸) (h : Hist 𝔸) : (π • h).last = π • h.last :=
  last_eq (T := h.lastTs) (by rw [smul_msg, h.msg_lastTs]; rfl) fun _ ht =>
    le_lastTs (smul_ne_none.1 ht)

theorem lastVal_smul (π : FinPerm 𝔸) (h : Hist 𝔸) : (π • h).lastVal = π • h.lastVal :=
  congrArg Prod.fst (last_smul π h)

theorem lastVw_smul (π : FinPerm 𝔸) (h : Hist 𝔸) : (π • h).lastVw = π • h.lastVw :=
  congrArg Prod.snd (last_smul π h)

theorem smul_one (π : FinPerm 𝔸) (t : ℕ) (ht : 0 < t) (e : Val 𝔸 × RA.View 𝔸) :
    π • one t ht e = one t ht (π • e) :=
  ext_toHist ((RA.Hist.smul_add π _ t e).trans (by rw [RA.Hist.smul_empty]; rfl))

/-! ## The histories are a nominal set -/

variable [DecidableEq 𝔸]

instance : Nominal 𝔸 (Hist 𝔸) where
  one_smul h := ext_toHist (one_smul _ h.toHist)
  mul_smul π σ h := ext_toHist (mul_smul π σ h.toHist)
  exists_supports h := by
    obtain ⟨s, hs⟩ := Nominal.exists_supports (𝔸 := 𝔸) h.toHist
    exact ⟨s, fun π hπ => ext_toHist (hs π hπ)⟩

/-! ## Names -/

variable [Infinite 𝔸]

/-- The names of the last entry are names of the history. -/
theorem supp_last_subset (h : Hist 𝔸) : supp (𝔸 := 𝔸) h.last ⊆ supp h :=
  supp_map_subset last last_smul h

theorem supp_lastVal_subset (h : Hist 𝔸) : supp (𝔸 := 𝔸) h.lastVal ⊆ supp h :=
  supp_map_subset lastVal lastVal_smul h

theorem supp_lastVw_subset (h : Hist 𝔸) : supp (𝔸 := 𝔸) h.lastVw ⊆ supp h :=
  supp_map_subset lastVw lastVw_smul h

end Hist

end RAV

end SSA
