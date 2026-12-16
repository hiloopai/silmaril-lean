module

public import Silmaril.Proofs.SSA.RARelease.Sequence.Segments

/-! A sequential evaluation gives a DKL transition with precisely these
delimiter views. Use Mumble at each sequencing point. -/

@[expose] public section

namespace SSA.RARelease.Sequence.Proofs

open RADKL Traces

variable {n : ℕ} {V X Y : Type} {μ θ ρ : Mem n V} {a b w : View n}
  {m : Msg n V} {p : Prog n V X} {x : X}

theorem singleton (u : ValidMem μ) (v : ValidMem ρ) (sub : μ ⊆ ρ)
    (ha : Down μ a) (hw : Down ρ w) (le : a ≤ w)
    (bounds : ∀ m ∈ ρ, m ∉ μ → a ≤ m.view ∧ m.view ≤ w ∧ a m.loc < m.time) :
    (Trace.mk a [(μ, ρ)] w).Valid :=
  ⟨by simpa using And.intro u (And.intro v sub), by simp, by simpa, ⟨(μ, ρ), by simp, hw⟩, le,
    by simpa⟩

theorem passive (h : ValidMem μ) (ha : Down μ a) (hb : Down μ b) (le : a ≤ b) :
    (Trace.mk a [(μ, μ)] b).Valid :=
  singleton h h le_rfl ha hb le (fun _ yes no => (no yes).elim)

theorem one_put (hm : ValidMem μ) (ha : Down μ a) (wr : Publishes μ a m) :
    (Trace.mk a [(μ, extend μ m)] m.view).Valid ∧
    store m.loc m.val ⟨a, [(μ, extend μ m)], m.view⟩ () := by
  have le := update_le wr.advance wr.update
  have ok := singleton hm wr.valid subset_extend ha (wr.valid.causal _ in_extend) le (by
    intro d hit new
    have eq := (mem_extend.mp hit).resolve_right new
    subst d
    exact ⟨le, le_rfl, wr.advance⟩)
  exact ⟨ok, .seed ok ⟨μ, m, rfl, wr.new, rfl, rfl, rfl, wr.update⟩⟩

theorem join_valid (s : (Trace.mk a [(μ, θ)] b).Valid) (t : (Trace.mk b [(θ, ρ)] w).Valid) :
    (Trace.mk a [(μ, θ), (θ, ρ)] w).Valid ∧ (Trace.mk a [(μ, ρ)] w).Valid := by
  have u := s.mem (μ, θ) (by simp)
  have v := t.mem (θ, ρ) (by simp)
  have first := s.first (μ, θ) (by simp)
  have last : Down ρ w := by simpa using t.last
  have le := s.order.trans t.order
  have left (d : Msg n V) (h : d ∈ θ) (new : d ∉ μ) :
      a ≤ d.view ∧ d.view ≤ w ∧ a d.loc < d.time := by
    obtain ⟨lo, hi, gt⟩ := s.bound (μ, θ) (by simp) d h new
    exact ⟨lo, hi.trans t.order, gt⟩
  have right (d : Msg n V) (h : d ∈ ρ) (new : d ∉ θ) :
      a ≤ d.view ∧ d.view ≤ w ∧ a d.loc < d.time := by
    obtain ⟨lo, hi, gt⟩ := t.bound (θ, ρ) (by simp) d h new
    exact ⟨s.order.trans lo, hi, (s.order _).trans_lt gt⟩
  constructor
  · refine ⟨?_, by simp, ?_, ⟨(θ, ρ), by simp, last⟩, le, ?_⟩
    · simpa using And.intro u v
    · simpa using And.intro first (down_more u.2.2 first)
    · simpa using And.intro left right
  · refine singleton u.1 v.2.1 (u.2.2.trans v.2.2) first last le ?_
    intro d h new
    by_cases mid : d ∈ θ
    · exact left d mid new
    · exact right d h mid

theorem join {P : Traces.Beh n V Y} {K : Y → Traces.Beh n V X} {y : Y}
    (s : (Trace.mk a [(μ, θ)] b).Valid) (t : (Trace.mk b [(θ, ρ)] w).Valid)
    (u : P ⟨a, [(μ, θ)], b⟩ y) (v : K y ⟨b, [(θ, ρ)], w⟩ x) :
    (Trace.mk a [(μ, ρ)] w).Valid ∧ Traces.bind P K ⟨a, [(μ, ρ)], w⟩ x := by
  obtain ⟨ok, done⟩ := join_valid s t
  have tr : Traces.bind P K ⟨a, [(μ, θ), (θ, ρ)], w⟩ x :=
    .seed ok ⟨_, _, y, u, v, le_rfl, rfl⟩
  exact ⟨done, .step tr (.mumble (xs := []) (ys := [])) done⟩

theorem sound_run (r : Run p μ a ρ w x) (hm : ValidMem μ) (ha : Down μ a) :
    (Trace.mk a [(μ, ρ)] w).Valid ∧ p.concrete ⟨a, [(μ, ρ)], w⟩ x := by
  induction r with
  | ret => exact ⟨passive hm ha ha le_rfl, _, [_], _, rfl, sound .ret hm ha⟩
  | get rd tail ih =>
    obtain ⟨hb, le⟩ := read_info rd hm ha
    obtain ⟨ok, tr⟩ := ih hm hb
    exact join (passive hm ha hb le) ok ⟨_, [_], _, rfl, sound rd hm ha⟩ tr
  | put m wr tail ih =>
    obtain ⟨v, st⟩ := one_put hm ha wr
    obtain ⟨ok, tr⟩ := ih wr.valid (wr.valid.causal _ in_extend)
    exact join v ok st tr

end SSA.RARelease.Sequence.Proofs
