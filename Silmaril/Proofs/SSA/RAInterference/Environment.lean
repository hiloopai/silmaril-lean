module

public import Silmaril.Proofs.SSA.RAInterference.Transport

/-! Message replacement, splitting and pulling in a chronicle. -/

@[expose] public section

namespace SSA.RAInterference.Proofs

open RADKL RARelease.Sequence

variable {n : ℕ} {V X Y : Type} {μ θ ρ : Mem n V} {d m e : Msg n V}
  {a b c w : View n} {xs ys : List (Transition n V)} {p q : Prog n V X} {x : X}

open RARelease.Traces

variable {f : View n → View n} {ms ns : List (Msg n V)}

noncomputable def plus (ms : List (Msg n V)) (μ : Mem n V) : Mem n V :=
  letI := Classical.decEq (Msg n V)
  ms.toFinset ∪ μ

theorem mem_plus : m ∈ plus ms μ ↔ m ∈ ms ∨ m ∈ μ := by classical simp [plus]

noncomputable def changeStep (f : View n → View n) (s : Transition n V) :=
  (image f s.1, image f s.2)

theorem mapped (hm : m ∈ μ) : warp f m ∈ image f μ := by
  classical exact Finset.mem_image_of_mem _ hm

theorem preimage (hm : m ∈ image f μ) : ∃ d ∈ μ, warp f d = m := by
  classical exact Finset.mem_image.mp hm

private theorem edit_pair (v : ValidMem (plus ms ρ)) (sub : plus ms μ ⊆ plus ms ρ)
    (new : ∀ m ∈ ms, m ∉ ρ) (fresh : ∀ m ∈ ns, m ∉ ρ)
    (either : f = id ∨ ∀ m ∈ ns, m ∈ ms)
    (cp : ∀ m ∈ ms, ∃ d ∈ ns, Copies f (warp f d) m)
    (more : image f (plus ns μ) ⊆ image f (plus ns ρ)) :
    Edit f (plus ms μ, plus ms ρ) (image f (plus ns μ), image f (plus ns ρ)) := by
  refine ⟨more, ?_, ?_, ?_⟩
  · intro m hit
    rcases mem_plus.mp hit with h | h
    · obtain ⟨d, hd, rest⟩ := cp m h
      exact ⟨_, mapped (mem_plus.mpr (.inl hd)), rest⟩
    · exact ⟨_, mapped (mem_plus.mpr (.inr h)), copies⟩
  · intro m hit no
    have hm := (mem_plus.mp hit).resolve_left (fun h => no (mem_plus.mpr (.inl h)))
    refine ⟨mapped (mem_plus.mpr (.inr hm)), fun g => ?_⟩
    obtain ⟨d, hd, eq⟩ := preimage g
    rcases mem_plus.mp hd with h | h
    · have same : d = m := by
        rcases either with rfl | incl
        · exact eq
        · exact inject v (mem_plus.mpr (.inl (incl d h))) hit eq
      exact fresh d h (same.symm ▸ hm)
    · have yes : d ∈ plus ms μ := mem_plus.mpr (.inr h)
      exact no (inject v (sub yes) hit eq ▸ yes)
  · intro d hd no
    obtain ⟨m, hm, rfl⟩ := preimage hd
    have hit := (mem_plus.mp hm).resolve_left (fun h => no (mapped (mem_plus.mpr (.inl h))))
    exact ⟨m, mem_plus.mpr (.inr hit), fun g => (mem_plus.mp g).elim
      (fun h => new m h hit) (fun h => no (mapped (mem_plus.mpr (.inr h)))), rfl⟩

theorem edit_list (v : ∀ s ∈ adjoin ms xs, ValidMem s.2 ∧ s.1 ⊆ s.2)
    (sub : ∀ t ∈ (adjoin ns xs).map (changeStep f), t.1 ⊆ t.2)
    (new : Fresh ms xs) (fresh : Fresh ns xs)
    (either : f = id ∨ ∀ m ∈ ns, m ∈ ms)
    (cp : ∀ m ∈ ms, ∃ d ∈ ns, Copies f (warp f d) m) :
    List.Forall₂ (Edit f) (adjoin ms xs) ((adjoin ns xs).map (changeStep f)) := by
  induction xs with
  | nil => exact .nil
  | cons s xs ih =>
    have ok := v (plus ms s.1, plus ms s.2) (.head _)
    refine .cons (edit_pair ok.1 ok.2 (fun m h => (new m h s (.head _)).2)
      (fun m h => (fresh m h s (.head _)).2) either cp (sub _ (.head _))) ?_
    exact ih (fun t h => v t (.tail _ h)) (fun t h => sub t (.tail _ h))
      (fun m h t g => new m h t (.tail _ g)) (fun m h t g => fresh m h t (.tail _ g))

theorem ambient {t : Trace n V} (ok : t.Valid) : ∃ s ∈ t.steps, Down s.2 t.first ∧
    Down s.2 t.last ∧ ∀ u ∈ t.steps, u.2 ⊆ s.2 := by
  obtain ⟨u, hu, endView⟩ := ok.last
  have ne := List.ne_nil_of_mem hu
  let s := t.steps.getLast ne
  have hit := List.getLast_mem ne
  have all : ∀ u ∈ t.steps, u.2 ⊆ s.2 := by
    have eq := List.dropLast_append_getLast ne
    have pw := ok.grows
    rw [← eq] at pw
    intro z hz
    rw [← eq] at hz
    rcases List.mem_append.mp hz with h | h
    · exact ((List.pairwise_append.mp pw).2.2 z h s (by simp [s])).trans (ok.mem _ hit).2.2
    · exact (List.mem_singleton.mp h) ▸ le_rfl
  exact ⟨s, hit, more (ok.mem _ hit).2.2 (ok.first _ hit), more (all u hu) endView, all⟩

theorem adjoin_nil : adjoin [] xs = xs := by classical simp [adjoin]
theorem map_id : xs.map (changeStep id) = xs := by
  classical
  have eq : warp (V := V) (n := n) id = id := rfl
  have one : changeStep (V := V) (n := n) id = id := by funext s; simp [changeStep, image, eq]
  rw [one, List.map_id]

theorem environment (h : Placed w x p a (xs ++ adjoin ms ys))
    (src : (Trace.mk a (xs ++ adjoin ms ys) w).Valid)
    (dst : (Trace.mk (f a) ((xs ++ adjoin ns ys).map (changeStep f)) (f w)).Valid)
    (new : Fresh ms ys) (fresh : Fresh ns ys) (either : f = id ∨ ∀ m ∈ ns, m ∈ ms)
    (cp : ∀ m ∈ ms, ∃ d ∈ ns, Copies f (warp f d) m)
    (ord : ∀ s ∈ xs ++ adjoin ms ys, Ordered f s.2) :
    Placed (f w) x p (f a) ((xs ++ adjoin ns ys).map (changeStep f)) := by
  obtain ⟨s, hs, ha, hw, sub⟩ := ambient src
  refine transport h (src.mem s hs).2.1 hw (ord _ hs) ha sub ?_ le_rfl
  have hd := dst.mem
  simp only [List.map_append] at hd ⊢
  apply List.rel_append
  · rw [← adjoin_nil (xs := xs)]
    exact edit_list (by rw [adjoin_nil]; exact fun t ht => (src.mem t (List.mem_append_left _ ht)).2)
      (by rw [adjoin_nil]; exact fun t ht => (hd t (List.mem_append_left _ ht)).2.2)
      (by simp [Fresh]) (by simp [Fresh]) (.inr (by simp)) (by simp)
  · exact edit_list (fun t ht => (src.mem t (List.mem_append_right _ ht)).2)
      (fun t ht => (hd t (List.mem_append_right _ ht)).2.2) new fresh either cp

end SSA.RAInterference.Proofs
