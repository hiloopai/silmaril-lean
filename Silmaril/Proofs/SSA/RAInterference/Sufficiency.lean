module

public import Silmaril.Proofs.SSA.RAInterference.Predecessor

/-! Rebuild the concrete denotation from a placement by splitting and merging transitions. -/

@[expose] public section

namespace SSA.RAInterference.Proofs

open RADKL RARelease.Sequence

variable {n : ℕ} {V X Y : Type} {μ θ ρ : Mem n V} {d m e : Msg n V}
  {a b c w : View n} {xs ys : List (Transition n V)} {p q : Prog n V X} {x : X}

open RARelease.Traces

theorem valid (h : Placed w x p a xs)
    (mem : ∀ s ∈ xs, ValidMem s.1 ∧ ValidMem s.2)
    (pw : xs.Pairwise fun s t => s.2 ⊆ t.1)
    (first : ∀ s ∈ xs, Down s.1 a) (last : ∃ s ∈ xs, Down s.2 w) :
    (Trace.mk a xs w).Valid := by
  obtain ⟨le, bound⟩ := bounds h
  refine ⟨fun s hs => ⟨(mem s hs).1, (mem s hs).2, (bound s hs).1⟩, pw, first, last, le, ?_⟩
  intro s hs d hd no
  obtain ⟨l, r⟩ := (bound s hs).2 d hd no
  exact ⟨l, r, strict (mem s hs).2 (bound s hs).1 (first s hs) hd no l⟩

theorem residual (ok : (Trace.mk a ((μ, ρ) :: xs) w).Valid)
    (h : Placed w x p b ((θ, ρ) :: xs)) (u : ValidMem θ) (hb : Down θ b) :
    (Trace.mk b ((θ, ρ) :: xs) w).Valid := by
  refine valid h ?_ (by simpa only [List.pairwise_cons] using ok.grows) ?_ ?_
  · intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨u, (ok.mem _ (.head _)).2.1⟩
    · obtain ⟨l, r, _⟩ := ok.mem s (.tail _ hs)
      exact ⟨l, r⟩
  · intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact hb
    · exact more ((grows h).trans ((List.pairwise_cons.mp ok.grows).1 s hs)) hb
  · simpa only [List.exists_mem_cons_iff] using ok.last

theorem tail_valid (ok : (Trace.mk a ((μ, ρ) :: xs) w).Valid) (ne : xs ≠ []) :
    (Trace.mk a xs w).Valid := by
  refine ⟨fun s hs => ok.mem s (.tail _ hs), (List.pairwise_cons.mp ok.grows).2,
    fun s hs => ok.first s (.tail _ hs), ?_, ok.order, fun s hs => ok.bound s (.tail _ hs)⟩
  obtain ⟨s, hs, down⟩ := ok.last
  rcases List.mem_cons.mp hs with rfl | hs
  · have hit := List.getLast_mem ne
    exact ⟨_, hit, more (((List.pairwise_cons.mp ok.grows).1 _ hit).trans
      (ok.mem _ (.tail _ hit)).2.2) down⟩
  · exact ⟨s, hs, down⟩

theorem release (h : Placed w x p m.view ((extend μ m, ρ) :: xs))
    (ok : (Trace.mk a ((μ, ρ) :: xs) w).Valid) (new : m ∉ μ) (le : a ≤ m.view) :
    ∃ c, Down μ c ∧ a ≤ c ∧ Publishes μ c m := by
  obtain ⟨u, v, sub⟩ := ok.mem _ (.head _)
  exact predecessor u v sub (ok.first _ (.head _)) (grows h new_mem) new le
    (fun d hd no => ((bounds h).2 _ (.head _) |>.2 d hd no).1)

private theorem splice {F : RARelease.Traces.Beh n V Y} {G : Y → RARelease.Traces.Beh n V X} {y : Y}
    (ok : (Trace.mk a ((μ, ρ) :: xs) w).Valid)
    (mid : (Trace.mk b ((θ, ρ) :: xs) w).Valid) (sub : μ ⊆ θ)
    (l : F ⟨a, [(μ, θ)], b⟩ y) (r : G y ⟨b, (θ, ρ) :: xs, w⟩ x) :
    bind F G ⟨a, (μ, ρ) :: xs, w⟩ x := by
  have all := mid.mem _ (.head _)
  have both : (Trace.mk a ((μ, θ) :: (θ, ρ) :: xs) w).Valid := by
    refine ⟨?_, List.pairwise_cons.mpr ⟨?_, mid.grows⟩, ?_, ?_, ok.order, ?_⟩
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | h
      · exact ⟨(ok.mem _ (.head _)).1, all.1, sub⟩
      · exact mid.mem s h
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | h
      · exact le_rfl
      · exact all.2.2.trans ((List.pairwise_cons.mp ok.grows).1 s h)
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact ok.first (μ, ρ) (.head _)
      rcases List.mem_cons.mp hs with rfl | hs
      · exact more sub (ok.first _ (.head _))
      · exact ok.first s (.tail _ hs)
    · obtain ⟨s, hs, endView⟩ := mid.last
      exact ⟨s, .tail _ hs, endView⟩
    · intro s hs d hit no
      rcases List.mem_cons.mp hs with rfl | hs
      · exact ok.bound _ (.head _) d (all.2.2 hit) no
      rcases List.mem_cons.mp hs with rfl | hs
      · exact ok.bound _ (.head _) d hit (fun g => no (sub g))
      · exact ok.bound s (.tail _ hs) d hit no
  exact .step (.seed both ⟨_, _, y, l, r, le_rfl, rfl⟩) (.mumble (xs := [])) ok

private theorem stutter (tr : p.concrete ⟨a, xs, w⟩ x)
    (ok : (Trace.mk a ((μ, μ) :: xs) w).Valid) : p.concrete ⟨a, (μ, μ) :: xs, w⟩ x := by
  cases p with
  | ret y =>
    obtain ⟨_, us, _, eq, den⟩ := tr
    cases eq
    refine ⟨_, μ :: us, _, rfl, .step den (.stutter (xs := [])) ?_⟩
    have pair : ((μ :: us).map (fun z => (z, z))).Pairwise (fun s t => s.2 ⊆ t.1) := ok.grows
    have pw := List.pairwise_map.mp pair
    obtain ⟨s, hs, last⟩ := ok.last
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (show s ∈ (μ :: us).map (fun z => (z, z)) from hs)
    exact ⟨fun _ h => (ok.mem _ (List.mem_map_of_mem (f := fun z => (z, z)) h)).1,
      pw, fun z h => ok.first (z, z) (List.mem_map_of_mem (f := fun z => (z, z)) h),
      ⟨z, hz, last⟩, ok.order⟩
  | get => exact .step tr (.stutter (xs := [])) ok
  | put => exact .step tr (.stutter (xs := [])) ok

theorem sufficient (h : Placed w x p a xs) (ok : (Trace.mk a xs w).Valid) :
    p.concrete ⟨a, xs, w⟩ x := by
  induction h with
  | done => simpa using ok.last
  | @skip p a μ xs next ih =>
    cases xs with
    | nil =>
      cases next
      refine ⟨a, [μ], w, rfl, (trace_iff (xs := [])).mpr ⟨?_, _, .ret, ok.order⟩⟩
      exact ⟨by simpa using (ok.mem _ (.head _)).1, by simp, by simpa using ok.first,
        by simpa using ok.last, ok.order⟩
    | cons _ _ => exact stutter (ih (tail_valid ok (by simp))) ok
  | get m hit can next ih =>
    have u := (ok.mem _ (.head _)).1
    have ha := ok.first _ (.head _)
    have mid := residual ok next u (join_down ha (u.causal _ hit))
    exact splice ok mid le_rfl ⟨_, [_], _, rfl, sound (.ask m hit rfl can .ret) u ha⟩ (ih mid)
  | @put a μ ρ xs k m new le next ih =>
    obtain ⟨c, hc, low, wr⟩ := release next ok new le
    have u := (ok.mem _ (.head _)).1
    have ha := ok.first _ (.head _)
    have mid := residual ok next wr.valid (wr.valid.causal _ new_mem)
    have run : Run (.put m.loc m.val (.ret ())) μ c (extend μ m) m.view () := .put m wr .ret
    have v := (run.sound u hc).1
    have seed : store m.loc m.val ⟨c, [(μ, extend μ m)], m.view⟩ () :=
      .seed v ⟨μ, m, rfl, new, rfl, rfl, rfl, wr.update⟩
    have earlier : (Trace.mk a [(μ, extend μ m)] m.view).Valid :=
      ⟨v.mem, v.grows, by simpa using ha, v.last, le, fun s hs d hd no =>
        let ⟨l, r, gt⟩ := v.bound s hs d hd no
        ⟨low.trans l, r, (low _).trans_lt gt⟩⟩
    exact splice ok mid old_mem (.step seed (.rewind low) earlier) (ih mid)

end SSA.RAInterference.Proofs
