module

public import Silmaril.SSA.MixedSCBounds.Agreement.Defs
public import Silmaril.SSA.MixedSCBounds.Lower.Thms

public section
namespace Silmaril.Proofs.SSA.MixedSCBounds
open Silmaril.SSA.MixedSCBounds
open _root_.SSA SSA.Nom SSA.RAV
variable {𝔸 : Type}

private theorem read_of_seen {h : Hist 𝔸} {s t : ℕ} {p : Val 𝔸 × RA.View 𝔸}
    (hv : h.lastTs ≤ s) (hr : h.Reads s t p) : t = h.lastTs ∧ p = h.last := by
  obtain ⟨he, hd⟩ := hr
  have ht := Hist.le_lastTs (h := h) (t := t) (by rw [he]; exact Option.some_ne_none _)
  have eq := hd.elim (fun hs => le_antisymm ht (hv.trans hs)) id
  rw [eq, Hist.msg_lastTs] at he
  exact ⟨eq, Option.some.inj he.symm⟩

/-- Sufficient, even if the view is ahead of the history. -/
theorem lastMismatch_of_seen {h : Hist 𝔸} {s : ℕ} (w : Val 𝔸) (hv : h.lastTs ≤ s) :
    LastMismatch h s w :=
  fun _ _ hr _ => congrArg Prod.fst (read_of_seen hv hr).2

variable [DecidableEq 𝔸] [Infinite 𝔸] {m n : Mem 𝔸} {l : 𝔸} {V U : RA.View 𝔸} {h : Hist 𝔸}
  {B : Finset 𝔸} {w u : Val 𝔸}

private theorem project_cas {b : Val 𝔸 ⊕ PUnit.{1}} (e : m.val l = some ⟨h⟩)
    (hc : h.Chain ∨ h.lastTs ≤ V.ts l) (hi : LastMismatch h (V.ts l) w)
    (hs : (Atomic.mach 𝔸).ActStep ⟨.inr .cas, ((l, w, u), V)⟩ m B (b, U) n) :
    (strong 𝔸).ActStep ⟨.inr .cas, (l, w, u)⟩ (erase m) B b (erase n) := by
  obtain ⟨_, he, hm, hb, _⟩ := hs
  obtain ⟨_, rfl, t, p, hr, hu⟩ := Atomic.cas_mem e he hm hb
  refine cas_iff.mpr ⟨rfl, ?_⟩
  simp only [compareSwap, erase_val_some e, Option.map_some, Option.some.injEq]
  rcases hu with ⟨hd, rfl, _, rfl⟩ | ⟨eq, free, rfl, _, rfl⟩
  · rw [← hi t p hr hd, ite_eq_right hd]
  · obtain ⟨rfl, rfl⟩ := hc.elim (fun hh => hh.reads_eq_last hr free) (fun hv => read_of_seen hv hr)
    change h.lastVal = w at eq
    rw [ite_eq_left eq, erase_insert, Hist.lastVal_add _ _ _ (Nat.lt_succ_self _)]

/-- Necessary as well as sufficient for a nonfaulting CAS on a
consecutive history. This compares the reply and the erased heap. -/
theorem cas_agrees_iff (u : Val 𝔸) (e : m.val l = some ⟨h⟩) (hc : h.Chain) (hv : h.firstTs ≤ V.ts l) :
    (∀ B b U n, (Atomic.mach 𝔸).ActStep ⟨.inr .cas, ((l, w, u), V)⟩ m B (b, U) n →
      (strong 𝔸).ActStep ⟨.inr .cas, (l, w, u)⟩ (erase m) B b (erase n)) ↔ LastMismatch h (V.ts l) w := by
  constructor
  · intro ha t p hr hd
    have step : CASOutcomes.Step l w u V m (.inl p.1) (V ⊔ p.2) m :=
      (CASOutcomes.mismatch_iff e).mpr ⟨hv, hd, rfl, t, p.2, hr, rfl⟩
    have eq := (cas_iff.mp (ha _ _ _ _ step)).2
    simp only [compareSwap, erase_val_some e, Option.map_some, Option.some.injEq] at eq
    by_cases he : h.lastVal = w
    · rw [ite_eq_left he] at eq
      exact (Sum.inr_ne_inl (congrArg Prod.fst eq)).elim
    · rw [ite_eq_right he] at eq
      exact Sum.inl.inj (congrArg Prod.fst eq.symm)
  · exact fun hi _ _ _ _ hs => project_cas e (.inl hc) hi hs

/-- For projection it suffices that the history actually accessed is consecutive. -/
theorem strong_project_at (k : (Atomic.asig 𝔸).Kind) (a : (Atomic.asig 𝔸).Arg k)
    {b : (Atomic.asig 𝔸).Ret k}
    (hc : ∀ l h, historyAddr k a = some l → m.val l = some ⟨h⟩ → h.Chain) (hi : CheckCAS k a V m)
    (hs : (Atomic.mach 𝔸).ActStep ⟨k, (a, V)⟩ m B (b, U) n) :
    (strong 𝔸).ActStep ⟨k, a⟩ (erase m) B b (erase n) := by
  cases k with
  | inl k => exact (act_erase k a V m B b U n hs).1
  | inr k =>
    obtain ⟨O, he, hm, hb, hd⟩ := hs
    have hn : (Atomic.mach 𝔸).step ⟨.inr k, (a, V)⟩ m ≠ none := by rw [he]; exact Option.some_ne_none _
    cases k with
    | allocAt => exact (act_erase .alloc a V m B b U n ⟨O, he, hm, hb, hd⟩).1
    | cas =>
      obtain ⟨l, w, u⟩ := a
      obtain ⟨h, e, _⟩ := Atomic.cas_ne_none hn
      exact project_cas e (.inl (hc l h rfl e)) (hi h e) ⟨O, he, hm, hb, hd⟩
    | xchg =>
      obtain ⟨l, u⟩ := a
      obtain ⟨h, e, _⟩ := Atomic.xchg_ne_none hn
      obtain ⟨_, rfl, _⟩ := Atomic.xchg_mem e he hm hb
      obtain ⟨rfl, _, rfl⟩ := Atomic.xchg_mem_chain (hc l h rfl e) e he hm hb
      refine xchg_iff.mpr ⟨rfl, ?_⟩
      rw [exchange, erase_val_some e, erase_insert, Hist.lastVal_add _ _ _ (Nat.lt_succ_self _)]
      rfl
    | unshare =>
      obtain ⟨h, e, _⟩ := Atomic.unshare_ne_none hn
      obtain ⟨_, rfl, _⟩ := Atomic.unshare_mem e he hm hb
      obtain ⟨rfl, t, ht, _, _, _, rfl⟩ := Atomic.unshare_mem_chain (hc a h rfl e) e he hm hb
      erw [erase_insert, Hist.lastVal_one, heap_set_self (erase_val_some e)]
      refine ⟨{Res.mk ∅ (h.lastVal, erase m)}, ?_, rfl, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
      change Std.stepD16 (𝔸 := 𝔸) .read a (erase m) = _
      simp only [Std.stepD16, erase_val_some e, Option.map_some]
      rfl

/-- CAS mismatches are the only possible obstruction to projecting
a successful action on a chain to the strong machine. -/
theorem strong_project (k : (Atomic.asig 𝔸).Kind) (a : (Atomic.asig 𝔸).Arg k)
    {b : (Atomic.asig 𝔸).Ret k} (hc : Atomic.Chain m) (hi : CheckCAS k a V m)
    (hs : (Atomic.mach 𝔸).ActStep ⟨k, (a, V)⟩ m B (b, U) n) :
    (strong 𝔸).ActStep ⟨k, a⟩ (erase m) B b (erase n) :=
  strong_project_at k a (fun l h _ e => hc l h e) hi hs

/-- When the view covers the last timestamp, both directions hold
on arbitrary histories, including gaps. The reply and heap are
compared, not the acquired view. -/
theorem covered_cas (e : m.val l = some ⟨h⟩) (hv : h.lastTs ≤ V.ts l)
    (w u : Val 𝔸) (B : Finset 𝔸) (b : Val 𝔸 ⊕ PUnit.{1}) (z : Heap 𝔸) :
    (strong 𝔸).ActStep ⟨.inr .cas, (l, w, u)⟩ (erase m) B b z ↔
      ∃ U n, (Atomic.mach 𝔸).ActStep ⟨.inr .cas, ((l, w, u), V)⟩ m B (b, U) n ∧ erase n = z := by
  constructor
  · intro hs
    have hn : (Atomic.mach 𝔸).step ⟨.inr .cas, ((l, w, u), V)⟩ m ≠ none := by
      rw [Atomic.step_cas, Atomic.acc_some e (h.firstTs_le_lastTs.trans hv)]
      exact Option.some_ne_none _
    obtain ⟨rfl, _⟩ := cas_iff.mp hs
    exact strong_below.lift _ _ V m hn _ _ _ hs (Finset.disjoint_empty_left _)
      (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
  · rintro ⟨U, n, ha, rfl⟩
    exact project_cas e (.inr hv) (lastMismatch_of_seen w hv) ha

end Silmaril.Proofs.SSA.MixedSCBounds
