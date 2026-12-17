module

public import Silmaril.Proofs.SSA.RAInterference.Environment

/-! All seven concrete rules preserve placement. Pulling only
needs monotonicity on occupied endpoints. -/

@[expose] public section

namespace SSA.RAInterference.Proofs

open RADKL RARelease.Sequence

variable {n : ℕ} {V X Y : Type} {μ θ ρ : Mem n V} {d m e : Msg n V}
  {a b c w : View n} {xs ys : List (Transition n V)} {p q : Prog n V X} {x : X}

open RARelease.Traces

private theorem pull_order (seg : e.start < e.time)
    (gap : ∀ d ∈ μ, ∀ l ∈ μ, d.loc = e.loc → l.loc = e.loc → d.time = e.start →
      e.start < l.time → e.time ≤ l.time) : Ordered (pull e) μ := by
  intro a b ha hb i cmp
  unfold pull
  split <;> split
  · exact le_rfl
  · rename_i move stay
    obtain ⟨m, hm, mk, mt, _⟩ := ha i
    obtain ⟨l, hl, lk, bt, _⟩ := hb i
    have less : e.start < b i := lt_of_le_of_ne (move.2 ▸ cmp)
      (fun eq => stay ⟨move.1, eq.symm⟩)
    exact (gap m hm l hl (mk.trans move.1) (lk.trans move.1)
      (mt.trans move.2) (less.trans_eq bt.symm)).trans_eq bt
  · rename_i _ move
    exact (cmp.trans_eq move.2).trans seg.le
  · exact cmp

private theorem moved (key : d.loc = e.loc) (time : d.time = e.start) :
    (warp (pull e) d).time = e.time := by
  change (if d.loc = e.loc ∧ d.time = e.start then e.time else d.time) = _
  exact ite_eq_left ⟨key, time⟩

private theorem order_prefix (valid : ValidMem μ) (dst : ValidMem (image (pull e) μ))
    (seg : e.start < e.time) : Ordered (pull e) μ := by
  apply pull_order seg
  intro d hd l hl key loc eq lt
  have same : (warp (pull e) l).time = l.time := by
    change (if l.loc = e.loc ∧ l.time = e.start then e.time else l.time) = _
    exact ite_eq_right (fun h => lt.ne' h.2)
  have ne : warp (pull e) d ≠ warp (pull e) l :=
    fun h => (eq.trans_lt lt).ne (congrArg Msg.time (inject valid hd hl h))
  rcases dst.apart _ (mapped hd) _ (mapped hl) (key.trans loc.symm) ne with lo | hi
  · exact (moved key eq).symm.le.trans (lo.trans (valid.segment l hl).le)
  · exact ((valid.segment _ hd).trans (eq.trans_lt lt)).not_ge (same ▸ hi) |>.elim

private theorem order_suffix (valid : ValidMem μ) (he : e ∈ μ) : Ordered (pull e) μ := by
  apply pull_order (valid.segment e he)
  intro _ _ l hl _ loc _ lt
  by_cases eq : l = e
  · subst l; exact le_rfl
  rcases valid.apart _ hl _ he loc eq with no | hi
  · exact (lt.not_ge no).elim
  · exact hi.trans (valid.segment l hl).le

private theorem condense (h : Placed w x p a (xs ++ adjoin [d, e] ys))
    (dov : Dovetail d e) (val : d.val = e.val) (new : Fresh [d, e] ys)
    (src : (Trace.mk a (xs ++ adjoin [d, e] ys) w).Valid)
    (dst : (Trace.mk (pull e a) ((xs ++ adjoin [d] ys).map (changeStep (pull e))) (pull e w)).Valid) :
    Placed (pull e w) x p (pull e a) ((xs ++ adjoin [d] ys).map (changeStep (pull e))) := by
  have ord : ∀ s ∈ xs ++ adjoin [d, e] ys, Ordered (pull e) s.2 := by
    intro s hs
    have v := (src.mem s hs).2.1
    rcases List.mem_append.mp hs with pre | post
    · intro a b ha hb i le
      exact order_prefix v (dst.mem _ (List.mem_map_of_mem (List.mem_append_left _ pre))).2.1
        dov.2.2.2.2 ha hb i le
    · apply order_suffix v
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp post
      exact mem_plus.mpr (.inl (by simp))
  cases ys with
  | nil =>
    apply environment (ms := []) (ns := []) (ys := []) h src dst (by simp [Fresh]) (by simp [Fresh])
      (.inr (by simp)) (by simp) ord
  | cons u us =>
    apply environment h src dst new (fun m hm => new m (by simp_all)) (.inr (by simp)) _ ord
    intro m hm
    rcases List.mem_cons.mp hm with eq | eq
    · subst m; exact ⟨d, by simp, copies⟩
    have eq' := List.mem_singleton.mp eq
    subst m
    let s := (plus [d, e] u.1, plus [d, e] u.2)
    have hs : s ∈ xs ++ adjoin [d, e] (u :: us) := List.mem_append_right _ (.head _)
    have v := (src.mem s hs).2.1
    have hd := v.causal d (mem_plus.mpr (.inl (by simp)))
    have he := v.causal e (mem_plus.mpr (.inl (by simp)))
    refine ⟨d, by simp, dov.1, val, ?_, fun i => ord s hs hd he i (dov.2.2.1 i)⟩
    rw [moved dov.1 dov.2.1]
    simp [pull, Msg.time]

private theorem replace_env {ms ns : List (Msg n V)} (h : Placed w x p a (xs ++ adjoin ms ys))
    (src : (Trace.mk a (xs ++ adjoin ms ys) w).Valid)
    (dst : (Trace.mk a (xs ++ adjoin ns ys) w).Valid)
    (new : Fresh ms ys) (fresh : Fresh ns ys) (cp : ∀ m ∈ ms, ∃ d ∈ ns, Copies id d m) :
    Placed w x p a (xs ++ adjoin ns ys) := by
  rw [← map_id (xs := xs ++ adjoin ns ys)] at dst ⊢
  exact environment (f := id) h src dst new fresh (.inl rfl) cp (fun _ _ _ _ _ _ _ le => le)

theorem rules {s t : Trace n V} (r : Rule s t) (src : s.Valid) (dst : t.Valid)
    (h : Placed s.last x p s.first s.steps) : Placed t.last x p t.first t.steps := by
  cases r with
  | stutter => exact prefix_edit (fun _ _ l => .skip l) h
  | mumble => exact prefix_edit (fun _ _ l => mumble l) h
  | rewind le => exact relax h le le_rfl
  | forward le => exact relax h le_rfl le
  | loosen e d fresh key val _ hi le =>
    apply replace_env h src dst (fun m hm => fresh m (by simp_all))
      (fun m hm => fresh m (by simp_all))
    rintro _ hit
    cases List.mem_singleton.mp hit
    exact ⟨d, by simp, key, val, hi, le⟩
  | expel d e _ fresh =>
    apply replace_env h src dst (fun m hm => fresh m (by simp_all))
      (fun m hm => fresh m (List.mem_append_left [_] hm))
    rintro _ hit
    cases List.mem_singleton.mp hit
    exact ⟨e, by simp, rfl, rfl, rfl, le_rfl⟩
  | condense d e dov val fresh => exact condense h dov val fresh src dst

end SSA.RAInterference.Proofs
