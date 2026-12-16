module

public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Hist.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.RA.Atomic.Hist

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Hist.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom

namespace RA.View

variable {𝔸 : Type} [DecidableEq 𝔸]

/-- At a view that is not above `t` at `l`, the join with `[l ↦ t]` is the update. -/
theorem sup_pt_eq_set {V : View 𝔸} {l : 𝔸} {t : ℕ} (h : V.ts l ≤ t) : V ⊔ pt l t = V.set l t :=
  proof_sup_pt_eq_set h

/-- The names of `[l ↦ t]`: `l` at most. -/
theorem supp_pt_subset [Infinite 𝔸] (l : 𝔸) (t : ℕ) : supp (𝔸 := 𝔸) (pt l t) ⊆ {l} :=
  proof_supp_pt_subset l t

end RA.View

namespace RAV

namespace Hist

variable {𝔸 : Type}

theorem add_msg (h : Hist 𝔸) (t : ℕ) (ht : 0 < t) (e : Val 𝔸 × RA.View 𝔸) (t' : ℕ) :
    (h.add t ht e).msg t' = if t' = t then some e else h.msg t' := rfl

@[simp] theorem add_msg_self (h : Hist 𝔸) (t : ℕ) (ht : 0 < t) (e : Val 𝔸 × RA.View 𝔸) :
    (h.add t ht e).msg t = some e :=
  proof_add_msg_self h t ht e

theorem add_msg_ne (h : Hist 𝔸) {t t' : ℕ} (ht : 0 < t) (e : Val 𝔸 × RA.View 𝔸) (hne : t' ≠ t) :
    (h.add t ht e).msg t' = h.msg t' :=
  proof_add_msg_ne h ht e hne

/-- An entry after the last is the last. -/
theorem lastTs_add {h : Hist 𝔸} {t : ℕ} (ht : 0 < t) (e : Val 𝔸 × RA.View 𝔸) (hlt : h.lastTs < t) :
    (h.add t ht e).lastTs = t :=
  proof_lastTs_add ht e hlt

theorem last_add {h : Hist 𝔸} {t : ℕ} (ht : 0 < t) (e : Val 𝔸 × RA.View 𝔸) (hlt : h.lastTs < t) :
    (h.add t ht e).last = e :=
  proof_last_add ht e hlt

theorem lastVal_add {h : Hist 𝔸} {t : ℕ} (ht : 0 < t) (v : Val 𝔸) (V : RA.View 𝔸)
    (hlt : h.lastTs < t) : (h.add t ht (v, V)).lastVal = v :=
  congrArg Prod.fst (last_add ht (v, V) hlt)

theorem lastVw_add {h : Hist 𝔸} {t : ℕ} (ht : 0 < t) (v : Val 𝔸) (V : RA.View 𝔸)
    (hlt : h.lastTs < t) : (h.add t ht (v, V)).lastVw = V :=
  congrArg Prod.snd (last_add ht (v, V) hlt)

/-- An entry after the last leaves the first as it was. -/
theorem firstTs_add {h : Hist 𝔸} {t : ℕ} (ht : 0 < t) (e : Val 𝔸 × RA.View 𝔸)
    (hlt : h.lastTs < t) : (h.add t ht e).firstTs = h.firstTs :=
  proof_firstTs_add ht e hlt

theorem smul_add (π : FinPerm 𝔸) (h : Hist 𝔸) (t : ℕ) (ht : 0 < t) (e : Val 𝔸 × RA.View 𝔸) :
    π • h.add t ht e = (π • h).add t ht (π • e) :=
  ext_toHist (RA.Hist.smul_add π _ t e)

/-- The last entry may be read at every view. -/
theorem reads_last (h : Hist 𝔸) (n : ℕ) : h.Reads n h.lastTs h.last :=
  ⟨h.msg_lastTs, Or.inr rfl⟩

theorem Reads.smul {h : Hist 𝔸} {n t : ℕ} {e : Val 𝔸 × RA.View 𝔸} (hr : h.Reads n t e)
    (π : FinPerm 𝔸) : (π • h).Reads n t (π • e) :=
  ⟨by rw [smul_msg, hr.1]; rfl, by rw [lastTs_smul]; exact hr.2⟩

theorem Reads.ne_none {h : Hist 𝔸} {n t : ℕ} {e : Val 𝔸 × RA.View 𝔸} (hr : h.Reads n t e) :
    h.msg t ≠ none :=
  Reads.proof_ne_none hr

/-- At a view that has seen the last entry, only the last entry may be read. -/
theorem Reads.eq_last {h : Hist 𝔸} {n t : ℕ} {e : Val 𝔸 × RA.View 𝔸} (hr : h.Reads n t e)
    (hn : h.lastTs ≤ n) : t = h.lastTs ∧ e = h.last :=
  Reads.proof_eq_last hr hn

/-- A history with one entry is a chain. -/
theorem chain_one (t : ℕ) (ht : 0 < t) (e : Val 𝔸 × RA.View 𝔸) : (one t ht e).Chain :=
  proof_chain_one t ht e

/-- A chain with an entry right after the last is a chain. -/
theorem Chain.add_succ {h : Hist 𝔸} (hc : h.Chain) (e : Val 𝔸 × RA.View 𝔸) :
    (h.add (h.lastTs + 1) (Nat.succ_pos _) e).Chain :=
  Chain.proof_add_succ hc e

/-- In a chain, an entry with no entry right after it is the last. -/
theorem Chain.eq_lastTs {h : Hist 𝔸} (hc : h.Chain) {t : ℕ} (ht : h.msg t ≠ none)
    (hn : h.msg (t + 1) = none) : t = h.lastTs :=
  Chain.proof_eq_lastTs hc ht hn

/-- In a chain, an entry that may be read and has no entry right after it is the last. -/
theorem Chain.reads_eq_last {h : Hist 𝔸} (hc : h.Chain) {n t : ℕ} {e : Val 𝔸 × RA.View 𝔸}
    (hr : h.Reads n t e) (hn : h.msg (t + 1) = none) : t = h.lastTs ∧ e = h.last :=
  Chain.proof_reads_eq_last hc hr hn

/-! ## Names -/

variable [DecidableEq 𝔸] [Infinite 𝔸]

/-- The names of an entry are names of the history. -/
theorem supp_msg_subset {h : Hist 𝔸} {t : ℕ} {e : Val 𝔸 × RA.View 𝔸} (he : h.msg t = some e) :
    supp (𝔸 := 𝔸) e ⊆ supp h :=
  proof_supp_msg_subset he

/-- The names of a history with one more entry: those of the history and of the entry. -/
theorem supp_add_subset (h : Hist 𝔸) (t : ℕ) (ht : 0 < t) (e : Val 𝔸 × RA.View 𝔸) :
    supp (𝔸 := 𝔸) (h.add t ht e) ⊆ supp h ∪ supp e :=
  supp_subset fun π hπ => by
    rw [smul_add, smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_coe.2 (Finset.mem_union_left _ ha)),
      smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_coe.2 (Finset.mem_union_right _ ha))]

end Hist

end RAV

end SSA
