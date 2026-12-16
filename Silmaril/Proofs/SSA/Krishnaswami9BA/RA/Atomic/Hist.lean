module

public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Hist.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Hist.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom

namespace RA.View

variable {𝔸 : Type} [DecidableEq 𝔸]

theorem proof_sup_pt_eq_set {V : View 𝔸} {l : 𝔸} {t : ℕ} (h : V.ts l ≤ t) : V ⊔ pt l t = V.set l t := by
  refine ext_ts (funext fun a => ?_)
  by_cases e : a = l
  · rw [e, sup_pt_ts_self, set_ts_self, Nat.max_eq_right h]
  · rw [sup_pt_ts_ne V t e, set_ts_ne V t e]

theorem proof_supp_pt_subset [Infinite 𝔸] (l : 𝔸) (t : ℕ) : supp (𝔸 := 𝔸) (pt l t) ⊆ {l} := fun a ha => by
  have := supp_set_subset zero l t ha
  rw [supp_zero] at this
  simpa using this

end RA.View

namespace RAV

namespace Hist

variable {𝔸 : Type}

@[local simp] theorem proof_add_msg_self (h : Hist 𝔸) (t : ℕ) (ht : 0 < t) (e : Val 𝔸 × RA.View 𝔸) :
    (h.add t ht e).msg t = some e := RA.ifp rfl

theorem proof_add_msg_ne (h : Hist 𝔸) {t t' : ℕ} (ht : 0 < t) (e : Val 𝔸 × RA.View 𝔸) (hne : t' ≠ t) :
    (h.add t ht e).msg t' = h.msg t' := RA.ifn hne

theorem proof_lastTs_add {h : Hist 𝔸} {t : ℕ} (ht : 0 < t) (e : Val 𝔸 × RA.View 𝔸) (hlt : h.lastTs < t) :
    (h.add t ht e).lastTs = t :=
  lastTs_eq (by rw [proof_add_msg_self]; exact Option.some_ne_none e) fun t' ht' => by
    by_cases e' : t' = t
    · exact Nat.le_of_eq e'
    · rw [proof_add_msg_ne h ht e e'] at ht'
      exact (le_lastTs ht').trans (Nat.le_of_lt hlt)

theorem proof_last_add {h : Hist 𝔸} {t : ℕ} (ht : 0 < t) (e : Val 𝔸 × RA.View 𝔸) (hlt : h.lastTs < t) :
    (h.add t ht e).last = e :=
  last_eq (proof_add_msg_self h t ht e) fun t' ht' => by
    by_cases e' : t' = t
    · exact Nat.le_of_eq e'
    · rw [proof_add_msg_ne h ht e e'] at ht'
      exact (le_lastTs ht').trans (Nat.le_of_lt hlt)

theorem proof_firstTs_add {h : Hist 𝔸} {t : ℕ} (ht : 0 < t) (e : Val 𝔸 × RA.View 𝔸)
    (hlt : h.lastTs < t) : (h.add t ht e).firstTs = h.firstTs :=
  firstTs_eq (by
      rw [proof_add_msg_ne h ht e (Nat.ne_of_lt (Nat.lt_of_le_of_lt h.firstTs_le_lastTs hlt))]
      exact h.msg_firstTs_ne) fun t' ht' => by
    by_cases e' : t' = t
    · rw [e']
      exact Nat.le_of_lt (Nat.lt_of_le_of_lt h.firstTs_le_lastTs hlt)
    · rw [proof_add_msg_ne h ht e e'] at ht'
      exact firstTs_le ht'

theorem Reads.proof_ne_none {h : Hist 𝔸} {n t : ℕ} {e : Val 𝔸 × RA.View 𝔸} (hr : h.Reads n t e) :
    h.msg t ≠ none := by
  rw [hr.1]
  exact Option.some_ne_none e

theorem Reads.proof_eq_last {h : Hist 𝔸} {n t : ℕ} {e : Val 𝔸 × RA.View 𝔸} (hr : h.Reads n t e)
    (hn : h.lastTs ≤ n) : t = h.lastTs ∧ e = h.last := by
  have ht : t = h.lastTs := hr.2.elim (fun h1 => Nat.le_antisymm (le_lastTs hr.proof_ne_none)
    (hn.trans h1)) id
  refine ⟨ht, ?_⟩
  have := hr.1
  rw [ht, h.msg_lastTs] at this
  exact (Option.some.inj this).symm

theorem proof_chain_one (t : ℕ) (ht : 0 < t) (e : Val 𝔸 × RA.View 𝔸) : (one t ht e).Chain := by
  intro t' h1 h2
  rw [firstTs_one] at h1
  rw [lastTs_one] at h2
  rw [Nat.le_antisymm h2 h1, one_msg_self]
  exact Option.some_ne_none e

theorem Chain.proof_add_succ {h : Hist 𝔸} (hc : h.Chain) (e : Val 𝔸 × RA.View 𝔸) :
    (h.add (h.lastTs + 1) (Nat.succ_pos _) e).Chain := by
  intro t h1 h2
  rw [proof_firstTs_add _ e (Nat.lt_succ_self _)] at h1
  rw [proof_lastTs_add _ e (Nat.lt_succ_self _)] at h2
  by_cases e' : t = h.lastTs + 1
  · rw [e', proof_add_msg_self]
    exact Option.some_ne_none e
  · rw [proof_add_msg_ne h _ e e']
    exact hc t h1 (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h2 e'))

theorem Chain.proof_eq_lastTs {h : Hist 𝔸} (hc : h.Chain) {t : ℕ} (ht : h.msg t ≠ none)
    (hn : h.msg (t + 1) = none) : t = h.lastTs := by
  by_contra hne
  have hlt : t < h.lastTs := Nat.lt_of_le_of_ne (le_lastTs ht) hne
  exact hc (t + 1) (Nat.le_succ_of_le (firstTs_le ht)) hlt hn

theorem Chain.proof_reads_eq_last {h : Hist 𝔸} (hc : h.Chain) {n t : ℕ} {e : Val 𝔸 × RA.View 𝔸}
    (hr : h.Reads n t e) (hn : h.msg (t + 1) = none) : t = h.lastTs ∧ e = h.last := by
  have ht := hc.proof_eq_lastTs hr.proof_ne_none hn
  refine ⟨ht, ?_⟩
  have := hr.1
  rw [ht, h.msg_lastTs] at this
  exact (Option.some.inj this).symm

variable [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_supp_msg_subset {h : Hist 𝔸} {t : ℕ} {e : Val 𝔸 × RA.View 𝔸} (he : h.msg t = some e) :
    supp (𝔸 := 𝔸) e ⊆ supp h :=
  supp_subset fun π hπ => by
    have h1 : (π • h).msg t = some (π • e) := by
      rw [smul_msg, he]
      rfl
    rw [smul_eq_of_fixes_supp hπ, he] at h1
    exact (Option.some.inj h1).symm

end Hist

end RAV

end SSA
