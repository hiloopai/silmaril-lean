module

public import Silmaril.SSA.MixedSCBounds.Lower.Defs

public section
namespace Silmaril.Proofs.SSA.MixedSCBounds
open Silmaril.SSA.MixedSCBounds
open _root_.SSA SSA.Nom SSA.RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
private theorem next_free (h : Hist 𝔸) : h.msg (h.lastTs + 1) = none :=
  Classical.byContradiction fun hn => Nat.not_succ_le_self _ (Hist.le_lastTs hn)

private theorem take_access {l : 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸} {h h' : Hist 𝔸}
    {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Ret k)] {N : Machine 𝔸 S (Mem 𝔸)} {a : S.Act}
    {U : Hist 𝔸 → Set (S.Ret a.kind × Hist 𝔸)} {r : S.Ret a.kind}
    (e : m.val l = some ⟨h⟩) (hv : h.firstTs ≤ V.ts l)
    (he : N.step a m = Atomic.acc l V m U) (hu : (r, h') ∈ U h) :
    N.ActStep a m ∅ r (m.insert l ⟨h'⟩) :=
  ⟨_, he.trans (Atomic.acc_some e hv), ⟨_, _, hu, rfl⟩, Finset.empty_subset _, Finset.disjoint_empty_left _⟩

private theorem cas_last {l : 𝔸} {w u : Val 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸} {h : Hist 𝔸}
    (e : m.val l = some ⟨h⟩) (hv : h.firstTs ≤ V.ts l) {b : Val 𝔸 ⊕ PUnit.{1}} {z : Heap 𝔸}
    (he : compareSwap l w u (erase m) = some (b, z)) :
    ∃ U m', (Atomic.mach 𝔸).ActStep ⟨.inr .cas, ((l, w, u), V)⟩ m ∅ (b, U) m' ∧ erase m' = z := by
  simp only [compareSwap, erase_val_some e, Option.map_some, Option.some.injEq] at he
  by_cases eq : h.lastVal = w
  · rw [ite_eq_left eq] at he
    cases he
    let U := Atomic.casVw l V h.last h.lastTs
    refine ⟨U, m.insert l ⟨h.add (h.lastTs + 1) (Nat.succ_pos _) (u, U)⟩, ?_, ?_⟩
    · exact take_access e hv (Atomic.step_cas ..)
        ⟨_, _, h.reads_last _, .inr ⟨eq, next_free h, rfl⟩⟩
    · rw [erase_insert, Hist.lastVal_add _ _ _ (Nat.lt_succ_self _)]
  · rw [ite_eq_right eq] at he
    cases he
    refine ⟨V ⊔ h.last.2, m.insert l ⟨h⟩, ?_, ?_⟩
    · exact take_access e hv (Atomic.step_cas ..) ⟨_, _, h.reads_last _, .inl ⟨eq, rfl⟩⟩
    · rw [FMap.insert_eq_self e]

private theorem xchg_last {l : 𝔸} {u : Val 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸} {h : Hist 𝔸}
    (e : m.val l = some ⟨h⟩) (hv : h.firstTs ≤ V.ts l) :
    ∃ U m', (Atomic.mach 𝔸).ActStep ⟨.inr .xchg, ((l, u), V)⟩ m ∅ (h.lastVal, U) m' ∧
      erase m' = (erase m).set l u := by
  let U := Atomic.casVw l V h.last h.lastTs
  refine ⟨U, m.insert l ⟨h.add (h.lastTs + 1) (Nat.succ_pos _) (u, U)⟩, ?_, ?_⟩
  · exact take_access e hv (Atomic.step_xchg ..) ⟨_, _, h.reads_last _, next_free h, rfl⟩
  · rw [erase_insert, Hist.lastVal_add _ _ _ (Nat.lt_succ_self _)]

private theorem unshare_last {l : 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸} {h : Hist 𝔸}
    (e : m.val l = some ⟨h⟩) (hv : h.firstTs ≤ V.ts l) :
    ∃ U m', (Atomic.mach 𝔸).ActStep ⟨.inr .unshare, (l, V)⟩ m ∅ (h.lastVal, U) m' ∧
      erase m' = erase m := by
  let W := V ⊔ h.last.2
  let t := max (W.ts l) h.lastTs + 1
  have ht : 0 < t := Nat.succ_pos _
  refine ⟨W.set l t, m.insert l ⟨Hist.one t ht (h.lastVal, W.set l t)⟩, ?_, ?_⟩
  · exact take_access e hv (Atomic.step_unshare ..)
      ⟨_, _, t, ht, h.reads_last _, next_free h,
        Nat.lt_succ_of_le (le_max_left ..), Nat.lt_succ_of_le (le_max_right ..), rfl⟩
  · rw [erase_insert, Hist.lastVal_one, heap_set_self (erase_val_some e)]

/-- S1 of cas.md §2.2. The last entry always has a free successor.
Histories need not be chains. -/
theorem strong_below : Below (strong 𝔸) (Atomic.mach 𝔸) := by
  constructor
  · intro k a V m hf
    cases k with
    | inl k => exact act_fault k a V m hf
    | inr op =>
      cases op with
      | allocAt => exact act_fault .alloc a V m hf
      | cas =>
        obtain ⟨l, w, u⟩ := a
        by_contra hn
        obtain ⟨h, eh, _⟩ := Atomic.cas_ne_none hn
        change emit (compareSwap l w u (erase m)) = none at hf
        simp [emit, compareSwap, erase_val_some eh] at hf
      | xchg =>
        obtain ⟨l, u⟩ := a
        by_contra hn
        obtain ⟨h, eh, _⟩ := Atomic.xchg_ne_none hn
        change emit (exchange l u (erase m)) = none at hf
        simp [emit, exchange, erase_val_some eh] at hf
      | unshare =>
        by_contra hn
        obtain ⟨h, eh, _⟩ := Atomic.unshare_ne_none hn
        change Std.stepD16 (𝔸 := 𝔸) .read a (erase m) = none at hf
        simp [Std.stepD16, erase_val_some eh] at hf
  · intro k a V m hn B b z hs ha hV hm
    cases k with
    | inl k => exact act_lift k a V m hn B b z hs ha hV hm
    | inr op =>
      cases op with
      | allocAt => exact act_lift .alloc a V m hn B b z hs ha hV hm
      | cas =>
        obtain ⟨l, w, u⟩ := a
        obtain ⟨h, e, hv⟩ := Atomic.cas_ne_none hn
        obtain ⟨rfl, he⟩ := cas_iff.mp hs
        exact cas_last e hv he
      | xchg =>
        obtain ⟨l, u⟩ := a
        obtain ⟨h, e, hv⟩ := Atomic.xchg_ne_none hn
        obtain ⟨rfl, he⟩ := xchg_iff.mp hs
        simp only [exchange, erase_val_some e, Option.map_some, Option.some.injEq] at he
        cases he
        exact xchg_last e hv
      | unshare =>
        obtain ⟨h, e, hv⟩ := Atomic.unshare_ne_none hn
        obtain ⟨O, he, hy, hb, _⟩ := hs
        obtain ⟨rfl, rfl, rfl⟩ := Std.read_memD16 (erase_val_some e) he hy hb
        exact unshare_last e hv

end Silmaril.Proofs.SSA.MixedSCBounds
