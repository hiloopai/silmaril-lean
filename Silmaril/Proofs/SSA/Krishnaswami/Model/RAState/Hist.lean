module

public import Silmaril.SSA.Krishnaswami.Model.RAState.View.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/RAState.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.RA

open Nom SepAlg

namespace Hist

variable {𝔸 𝕍 : Type}

theorem proof_ext_msg {H H' : Hist 𝔸 𝕍} (e : H.msg = H'.msg) : H = H' := by
  obtain ⟨f, hf⟩ := H
  obtain ⟨f', hf'⟩ := H'
  have e' : f = f' := e
  subst e'
  rfl

theorem proof_add_msg (H : Hist 𝔸 𝕍) (t : ℕ) (m : Msg 𝔸 𝕍) (t' : ℕ) :
    (H.add t m).msg t' = if t' = t then some m else H.msg t' := rfl

@[local simp] theorem proof_add_msg_self (H : Hist 𝔸 𝕍) (t : ℕ) (m : Msg 𝔸 𝕍) : (H.add t m).msg t = some m :=
  ifp rfl

theorem proof_exists_fresh (H : Hist 𝔸 𝕍) (n : ℕ) : ∃ t, n < t ∧ H.msg t = none := by
  obtain ⟨s, hs⟩ := H.fin
  refine ⟨max n (s.sup id) + 1, by omega, ?_⟩
  by_contra h
  have h1 : id (max n (s.sup id) + 1) ≤ s.sup id := Finset.le_sup (f := id) (hs _ h)
  simp only [id] at h1
  omega

theorem proof_exists_last (H : Hist 𝔸 𝕍) {t : ℕ} (ht : H.msg t ≠ none) : ∃ T, t ≤ T ∧ H.Last T := by
  classical
  obtain ⟨s, hs⟩ := H.fin
  have hb : ∀ t', H.msg t' ≠ none → t' ≤ s.sup id := fun t' ht' =>
    Finset.le_sup (f := id) (hs t' ht')
  exact ⟨Nat.findGreatest (fun n => H.msg n ≠ none) (s.sup id), Nat.le_findGreatest (hb t ht) ht,
    Nat.findGreatest_spec (P := fun n => H.msg n ≠ none) (hb t ht) ht,
    fun t' ht' => Nat.le_findGreatest (hb t' ht') ht'⟩

variable [DecidableEq 𝔸] [Nominal 𝔸 𝕍]

omit [DecidableEq 𝔸] in
@[local simp] theorem proof_smul_msg (π : FinPerm 𝔸) (H : Hist 𝔸 𝕍) (t : ℕ) : (π • H).msg t = π • H.msg t :=
  rfl

omit [DecidableEq 𝔸] in
theorem proof_smul_add (π : FinPerm 𝔸) (H : Hist 𝔸 𝕍) (t : ℕ) (m : Msg 𝔸 𝕍) :
    π • H.add t m = (π • H).add t (π • m) := by
  refine proof_ext_msg (funext fun t' => ?_)
  rw [proof_smul_msg, proof_add_msg, proof_add_msg, proof_smul_msg]
  by_cases e : t' = t
  · rw [ifp e, ifp e]
    rfl
  · rw [ifn e, ifn e]

theorem proof_exists_supports (H : Hist 𝔸 𝕍) :
    ∃ s : Finset 𝔸, ∀ π : FinPerm 𝔸, (∀ a ∈ (↑s : Set 𝔸), π a = a) → π • H = H := by
  classical
  obtain ⟨s, hs⟩ := H.fin
  refine ⟨s.biUnion fun t => Classical.choose (Nominal.exists_supports (𝔸 := 𝔸) (H.msg t)),
    fun π hπ => proof_ext_msg (funext fun t => ?_)⟩
  rw [proof_smul_msg]
  by_cases ht : t ∈ s
  · exact Classical.choose_spec (Nominal.exists_supports (𝔸 := 𝔸) (H.msg t)) π fun a ha =>
      hπ a (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_coe.1 ha⟩))
  · have e : H.msg t = none := by
      by_contra h
      exact ht (hs t h)
    rw [e]
    rfl

end Hist

namespace Cell

variable {𝔸 𝕍 : Type} [DecidableEq 𝔸] [Nominal 𝔸 𝕍]

omit [DecidableEq 𝔸] in
@[local simp] theorem proof_smul_hist (π : FinPerm 𝔸) (H : Hist 𝔸 𝕍) :
    π • (Cell.hist H : Cell 𝔸 𝕍) = Cell.hist (π • H) := rfl

omit [DecidableEq 𝔸] in
@[local simp] theorem proof_smul_view (π : FinPerm 𝔸) (V : View 𝔸) :
    π • (Cell.view V : Cell 𝔸 𝕍) = Cell.view (π • V) := rfl

end Cell

end SSA.RA
