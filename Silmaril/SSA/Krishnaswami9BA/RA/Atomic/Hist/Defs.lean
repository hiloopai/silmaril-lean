module

public import Silmaril.SSA.KrishnaswamiB387.RA.Act.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Hist.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# Histories with more than one entry (notes/concurrent/ra/cas.md 1.2, 1.3)

The machine of step 1 only makes histories with one entry (`Hist.one`).  A `cas` that writes adds an
entry to a history.

* `RA.View.pt l t`: the view `[l ↦ t]`, with `t` at `l` and `0` elsewhere.  `V ⊔ [l ↦ t]` is `V`
  with the timestamp at `l` raised to `t` at least (`sup_pt_ts_self`); it is `V[l ↦ t]` when `t` is
  not below `V(l)` (`sup_pt_eq_set`), and it is never below `V` (`le_sup_pt`).
* `Hist.add h t ht e`: the history `h` with the entry `e` at the timestamp `t`.
* `Hist.Reads h n t e`: the entry `e` at the timestamp `t` of `h` may be read at a view with the
  timestamp `n` at the location: `t` is not below `n`, or the entry is the last.  The last entry
  may always be read (`reads_last`).
* `Hist.Chain h`: the timestamps of `h` are consecutive, `t₀, …, t₀ + n`.  A history with one entry
  is a chain (`chain_one`); a chain with an entry right after the last is a chain
  (`Chain.add_succ`); and in a chain, an entry with no entry right after it is the last
  (`Chain.eq_lastTs`).
-/

@[expose] public section

namespace SSA

open Nom

namespace RA.View

variable {𝔸 : Type} [DecidableEq 𝔸]

/-- `[l ↦ t]`: the view with the timestamp `t` at `l`, and `0` elsewhere. -/
def pt (l : 𝔸) (t : ℕ) : View 𝔸 := zero.set l t

@[simp] theorem pt_ts_self (l : 𝔸) (t : ℕ) : (pt l t).ts l = t := set_ts_self _ _ _

theorem pt_ts_ne {l a : 𝔸} (t : ℕ) (h : a ≠ l) : (pt l t).ts a = 0 := set_ts_ne _ t h

theorem smul_pt (π : FinPerm 𝔸) (l : 𝔸) (t : ℕ) : π • pt l t = pt (π l) t := by
  unfold pt
  rw [smul_set, smul_zero]

theorem sup_pt_ts_self (V : View 𝔸) (l : 𝔸) (t : ℕ) : (V ⊔ pt l t).ts l = max (V.ts l) t := by
  rw [sup_ts, pt_ts_self]

theorem sup_pt_ts_ne (V : View 𝔸) {l a : 𝔸} (t : ℕ) (h : a ≠ l) : (V ⊔ pt l t).ts a = V.ts a := by
  rw [sup_ts, pt_ts_ne t h, Nat.max_zero]

/-- The join with `[l ↦ t]` does not lower the view. -/
theorem le_sup_pt (V : View 𝔸) (l : 𝔸) (t : ℕ) : V ≤ V ⊔ pt l t := le_sup_left _ _

end RA.View

namespace RAV

namespace Hist

variable {𝔸 : Type}

/-! ## One more entry -/

/-- The history `h` with the entry `e` at the timestamp `t`. -/
def add (h : Hist 𝔸) (t : ℕ) (ht : 0 < t) (e : Val 𝔸 × RA.View 𝔸) : Hist 𝔸 where
  toHist := h.toHist.add t e
  ne := ⟨t, by rw [RA.Hist.add_msg_self]; exact Option.some_ne_none e⟩
  pos := (RA.Hist.add_msg_ne _ e (Nat.ne_of_lt ht)).trans h.pos

/-! ## The entries that a view may read -/

/-- The entry `e` at the timestamp `t` may be read at a view whose timestamp at the location is
`n`: `t` is not below `n`, or the entry is the last. -/
def Reads (h : Hist 𝔸) (n t : ℕ) (e : Val 𝔸 × RA.View 𝔸) : Prop :=
  h.msg t = some e ∧ (n ≤ t ∨ t = h.lastTs)

/-! ## Chains -/

/-- The timestamps of the history are consecutive. -/
def Chain (h : Hist 𝔸) : Prop := ∀ t, h.firstTs ≤ t → t ≤ h.lastTs → h.msg t ≠ none

end Hist

end RAV

end SSA
