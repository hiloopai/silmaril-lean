module

public import Silmaril.Machine.MemInterface.V2.Sail.NominalRA.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.NominalRA.Proofs

open Silmaril.X86.MemoryModel.Tso
open scoped Silmaril.Machine.MemInterface.V2.Sail.NominalRA

variable {T : Type}

private def release (V : SSA.RA.View (Name T)) : RA.View := fun y => V.ts (.inr y)

private def unpack (msg : SSA.RA.Msg (Name T) Byte) : Byte × RA.View :=
  (msg.1, release msg.2)

private def fetch (s : RA.State T) (a k : Nat) : Option (Byte × RA.View) :=
  (s.history k).bind fun M => (M.data a).map fun b => (b, M.release)

private structure MatchHist (s : RA.State T) (a : Nat) (H : Hist T) : Prop where
  msgs : ∀ k, (H.msg k).map unpack = fetch s a k
  valid : ∀ k b V, H.msg k = some (b, V) → release V a = k ∧ k ≤ s.latest a
  high : s.latest a ≠ 0 → H.msg (s.latest a) ≠ none

private structure Match (keys : Finset (Name T)) (m : Mem) (s : RA.State T) (w : Store T) : Prop where
  threads : ∀ t, .inl t ∈ keys →
    ∃ V, w.val (.inl t) = some (.view V) ∧ release V = s.view t
  cells : ∀ a, .inr a ∈ keys →
    ∃ H, w.val (.inr a) = some (.hist H) ∧ MatchHist s a H
  frame : ∀ a, .inr a ∉ keys → RA.finalMem s a = m a

variable [DecidableEq T] {keys : Finset (Name T)} {m : Mem}
    {s s' : RA.State T} {w : Store T}

private theorem start : Match keys m (RA.initial m) (initial keys m) := by
  refine ⟨?_, ?_, fun _ _ => rfl⟩
  · intro t ht
    exact ⟨.zero, by simp [initial, ht, initialCell], rfl⟩
  · intro a ha
    cases eq : m a with
    | none =>
      refine ⟨.empty, by simp [initial, ha, initialCell, eq], ?_, ?_, by simp [RA.initial]⟩
      · intro k
        by_cases hk : k = 0 <;> simp [SSA.RA.Hist.empty, fetch, RA.initial, hk, eq]
      · simp [SSA.RA.Hist.empty]
    | some b =>
      refine ⟨SSA.RA.Hist.empty.add 0 (b, .zero), by simp [initial, ha, initialCell, eq],
        ?_, ?_, by simp [RA.initial]⟩
      · intro k
        by_cases hk : k = 0 <;>
          simp [SSA.RA.Hist.empty, SSA.RA.Hist.add, fetch, RA.initial, hk, eq, unpack]
        rfl
      · intro k b' V hv
        by_cases hk : k = 0
        · subst k
          simp [SSA.RA.Hist.add] at hv
          rw [← hv.2]
          exact ⟨rfl, Nat.zero_le _⟩
        · simp [SSA.RA.Hist.add, SSA.RA.Hist.empty, hk] at hv

private theorem finish (h : Match keys m s w) : observes keys m w (RA.finalMem s) := by
  intro a
  split
  · rename_i ha
    obtain ⟨H, hH, hh⟩ := h.cells a ha
    have bound (k) (hk : H.msg k ≠ none) : k ≤ s.latest a := by
      obtain ⟨⟨b, V⟩, hv⟩ := Option.ne_none_iff_exists'.mp hk
      exact (hh.valid k b V hv).2
    have eq : (H.msg (s.latest a)).map Prod.fst = RA.finalMem s a := by
      have hm := congrArg (Option.map Prod.fst) (hh.msgs (s.latest a))
      simpa [fetch, unpack, RA.finalMem, RA.atView, Option.map_map, Function.comp_def] using hm
    refine ⟨H, hH, ?_⟩
    by_cases hk : H.msg (s.latest a) = none
    · refine .inl ⟨?_, by rw [← eq, hk]; rfl⟩
      intro k
      by_contra hn
      have le := bound k hn
      have hz : s.latest a = 0 := by by_contra hp; exact hh.high hp hk
      exact hn ((by omega : k = s.latest a) ▸ hk)
    · exact .inr ⟨_, ⟨hk, bound⟩, eq⟩
  · exact h.frame _ (by assumption)

private theorem update (h : Match keys m s w) (t : T) (a : Nat)
    (V : SSA.RA.View (Name T)) (H : Hist T)
    (here : release V = s'.view t) (other : ∀ u, u ≠ t → s.view u = s'.view u)
    (cell : MatchHist s' a H)
    (rest : ∀ x H', x ≠ a → MatchHist s x H' → MatchHist s' x H')
    (outside : ∀ x, .inr x ∉ keys → RA.finalMem s' x = RA.finalMem s x) :
    Match keys m s' ((w.put (.inr a) (some (.hist H))).put (.inl t) (some (.view V))) := by
  constructor
  · intro u hu
    by_cases eq : u = t
    · subst u; exact ⟨V, by simp [SSA.RA.Store.put], here⟩
    · obtain ⟨U, hU, hr⟩ := h.threads u hu
      exact ⟨U, by simp [SSA.RA.Store.put, eq, hU], hr.trans (other u eq)⟩
  · intro x hx
    by_cases eq : x = a
    · subst x; exact ⟨H, by simp [SSA.RA.Store.put], cell⟩
    · obtain ⟨H', hH, hr⟩ := h.cells x hx
      exact ⟨H', by simp [SSA.RA.Store.put, eq, hH], rest x H' eq hr⟩
  · exact fun x hx => (outside x hx).trans (h.frame x hx)

private theorem read {t : T} {a : Nat} {b : Byte} (h : Match keys m s w)
    (ht : .inl t ∈ keys) (ha : .inr a ∈ keys) (hs : RA.Step s (.load t a [b]) s') :
    ∃ w', step w (.load t a [b]) w' ∧ Match keys m s' w' := by
  obtain ⟨V, hV, hv⟩ := h.threads t ht
  obtain ⟨H, hH, hh⟩ := h.cells a ha
  obtain ⟨src, rfl, data, bound⟩ := RA.load_sources hs
  have k := (bound a (by simp [RA.InSpan])).1
  have found : fetch s a (src a) = some (b, RA.released s (src a)) := by
    cases hm : s.history (src a) with
    | none => simp [readMem, RA.atView, hm] at data
    | some M =>
      cases hb : M.data a <;> simp_all [readMem, RA.atView, fetch, RA.released]
  rw [← hh.msgs] at found
  obtain ⟨⟨c, U⟩, hu, eq⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨rfl, release_eq⟩ := Prod.mk.inj eq
  have self := (hh.valid _ _ _ hu).1
  have seen : V.ts (.inr a) ≤ src a := by rw [← hv] at k; exact k
  let out := (w.put (.inr a) (some (.hist H))).put (.inl t) (some (.view (V ⊔ U)))
  have localRead : SSA.RA.Out (.inl t) (.inr a) (SSA.RA.readF (.inr a)) w c out :=
    ⟨by simp, _, _, _, _, hV, hH, ⟨V, H, src a, U, rfl, rfl, seen, hu, rfl, rfl⟩, rfl⟩
  refine ⟨out, ?_, ?_⟩
  · simp only [step, action]
    rw [SSA.RA.step_read, SSA.RA.relStep_some ⟨_, _, localRead⟩]
    exact ⟨_, rfl, _, _, localRead, rfl⟩
  · apply update h t a (V ⊔ U) H
    · funext x
      change max (release V x) (release U x) = _
      by_cases hx : x = a
      · subst x
        rw [self, hv]
        simp [RA.load, RA.InSpan, max_eq_right k]
      · have outside : ¬ RA.InSpan a 1 x := by unfold RA.InSpan; omega
        simp [RA.load, outside, RA.acquire, RA.join, hv, release_eq, max_comm]
    · intro u ne; simp [RA.load, ne]
    · exact ⟨hh.msgs, hh.valid, hh.high⟩
    · exact fun _ _ _ h' => ⟨h'.msgs, h'.valid, h'.high⟩
    · exact fun _ _ => rfl

private theorem write {t : T} {a : Nat} {b : Byte} (h : Match keys m s w)
    (ht : .inl t ∈ keys) (ha : .inr a ∈ keys) (hs : RA.Step s (.store t a [b]) s') :
    ∃ w', step w (.store t a [b]) w' ∧ Match keys m s' w' := by
  obtain ⟨V, hV, hv⟩ := h.threads t ht
  obtain ⟨H, hH, hh⟩ := h.cells a ha
  cases hs with
  | store _ _ _ k pos fresh later =>
    have lt := later a (by simp [RA.InSpan])
    have seen : V.ts (.inr a) < k := by rw [← hv] at lt; exact lt
    have vacant : H.msg k = none := by simpa [fetch, fresh] using hh.msgs k
    let U := V.set (.inr a) k
    let G := H.add k (b, U)
    let s' := RA.store s t a [b] k
    let out := (w.put (.inr a) (some (.hist G))).put (.inl t) (some (.view U))
    have localWrite : SSA.RA.Out (.inl t) (.inr a) (SSA.RA.writeF (.inr a) b) w () out :=
      ⟨by simp, _, _, _, _, hV, hH, ⟨V, H, k, rfl, rfl, seen, vacant, rfl, rfl⟩, rfl⟩
    have outside (x) (ne : x ≠ a) : ¬ RA.InSpan a 1 x := by unfold RA.InSpan; omega
    have advance : release U = RA.advance (s.view t) a [b] k := by
      funext x
      by_cases eq : x = a
      · subst x; simp [release, U, SSA.RA.View.set, RA.advance, RA.InSpan, Nat.le_of_lt lt]
      · simp [release, U, SSA.RA.View.set, RA.advance, outside x eq, eq, ← hv]
    have top : s'.latest a = max (s.latest a) k := by
      simp [s', RA.store, RA.advance, RA.InSpan]
    have frame (x) (ne : x ≠ a) : s'.latest x = s.latest x ∧ RA.finalMem s' x = RA.finalMem s x :=
      RA.store_frame (.store s t a [b] k pos fresh later) (outside x ne)
    refine ⟨out, ?_, ?_⟩
    · simp only [step, action]
      rw [SSA.RA.step_write, SSA.RA.relStep_some ⟨_, _, localWrite⟩]
      exact ⟨_, rfl, _, _, localWrite, rfl⟩
    · apply update (s' := s') h t a U G
      · simpa [s', RA.store] using advance
      · intro u ne; simp [s', RA.store, ne]
      · constructor
        · intro j
          by_cases eq : j = k
          · subst j
            simp [G, SSA.RA.Hist.add, unpack, fetch, s', RA.store, entryByte, advance]
          · simpa [G, SSA.RA.Hist.add, fetch, s', RA.store, eq] using hh.msgs j
        · intro j c W hW
          by_cases eq : j = k
          · subst j
            simp [G, SSA.RA.Hist.add] at hW
            rw [← hW.2, top]
            exact ⟨by simp [U, release, SSA.RA.View.set], le_max_right ..⟩
          · obtain ⟨self, le⟩ := hh.valid j c W (by simpa [G, SSA.RA.Hist.add, eq] using hW)
            exact ⟨self, top.symm ▸ le.trans (le_max_left ..)⟩
        · rw [top]
          by_cases le : s.latest a ≤ k
          · simp [max_eq_right le, G, SSA.RA.Hist.add]
          · rw [max_eq_left (by omega)]
            simpa [G, SSA.RA.Hist.add, show s.latest a ≠ k by omega] using hh.high
      · intro x H' ne hx
        have none : entryByte a [b] x = none := (RA.entry_none ..).mpr (outside x ne)
        refine ⟨?_, by rw [(frame x ne).1]; exact hx.valid,
          by rw [(frame x ne).1]; exact hx.high⟩
        intro j
        rw [hx.msgs j]
        by_cases eq : j = k
        · subst j; simp [fetch, s', RA.store, fresh, none]
        · simp [fetch, s', RA.store, eq]
      · exact fun x hx => (frame x (fun eq => hx (eq ▸ ha))).2

private theorem simulate {e : XEvent T} (h : Match keys m s w) (ok : allows keys e)
    (hs : RA.Step s e s') : ∃ w', step w e w' ∧ Match keys m s' w' := by
  cases e with
  | fence | rmw => exact ok.elim
  | load t a bs =>
    rcases bs with _ | ⟨b, _ | ⟨_, _⟩⟩
    · exact ok.elim
    · exact read h ok.1 ok.2 hs
    · exact ok.elim
  | store t a bs =>
    rcases bs with _ | ⟨b, _ | ⟨_, _⟩⟩
    · exact ok.elim
    · exact write h ok.1 ok.2 hs
    · exact ok.elim

private theorem along {es : List (XEvent T)} (hs : Execution RA.Step s es s')
    (ok : ∀ e ∈ es, allows keys e) (h : Match keys m s w) :
    ∃ w', Execution step w es w' ∧ Match keys m s' w' := by
  induction hs generalizing w with
  | nil => exact ⟨_, .nil _, h⟩
  | cons head _ ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.mp ok
    obtain ⟨mid, tick, hm⟩ := simulate h first head
    obtain ⟨w', tail, last⟩ := ih rest hm
    exact ⟨w', .cons tick tail, last⟩

theorem execution {es : List (XEvent T)} (hs : Execution RA.Step (RA.initial m) es s)
    (ok : ∀ e ∈ es, allows keys e) :
    ∃ w, Execution step (initial keys m) es w ∧ observes keys m w (RA.finalMem s) := by
  obtain ⟨w, run, last⟩ := along hs ok start
  exact ⟨w, run, finish last⟩

theorem observes_unique {u v : Mem} (hu : observes keys m w u) (hv : observes keys m w v) :
    u = v := by
  funext a
  specialize hu a
  specialize hv a
  by_cases ha : .inr a ∈ keys
  · simp only [ha, ↓reduceIte] at hu hv
    obtain ⟨H, hH, lhs⟩ := hu
    obtain ⟨G, hG, rhs⟩ := hv
    have eq : H = G := SSA.RA.Cell.hist.inj (Option.some.inj (hH.symm.trans hG))
    subst G
    rcases lhs with ⟨h, e⟩ | ⟨i, hi, ei⟩ <;> rcases rhs with ⟨g, f⟩ | ⟨j, hj, ej⟩
    · exact e.trans f.symm
    · exact (hj.1 (h j)).elim
    · exact (hi.1 (g i)).elim
    · have same := Nat.le_antisymm (hj.2 i hi.1) (hi.2 j hj.1)
      exact ei.symm.trans (same ▸ ej)
  · simp only [ha, ↓reduceIte] at hu hv
    exact hu.trans hv.symm

end Silmaril.Machine.MemInterface.V2.Sail.NominalRA.Proofs
