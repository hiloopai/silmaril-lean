module

public import Silmaril.Proofs.SSA.RAInterference.Weaken
public import Silmaril.Proofs.SSA.RAInterference.Rules

/-! Replay the remainder with a smaller publication using the concrete Loosen rule. -/

@[expose] public section

namespace SSA.RAInterference.Proofs

open RADKL RARelease.Sequence

variable {n : ℕ} {V X Y : Type} {μ θ ρ : Mem n V} {d m e : Msg n V}
  {a b c w : View n} {xs ys : List (Transition n V)} {p q : Prog n V X} {x : X}

open RARelease.Traces

noncomputable def addPair (d : Msg n V) (s : Transition n V) : Transition n V :=
  (extend s.1 d, extend s.2 d)

theorem adjoin_one : adjoin [d] xs = xs.map (addPair d) := by
  classical
  unfold adjoin addPair extend
  simp

theorem extend_le (h : μ ⊆ ρ) : extend μ m ⊆ extend ρ m := fun _ hit =>
  mem_add.mpr ((mem_add.mp hit).imp_right fun g => h g)

theorem extend_cancel (h : extend μ m ⊆ extend ρ m) (no : m ∉ μ) : μ ⊆ ρ := fun _ hit =>
  (mem_add.mp (h (old_mem hit))).resolve_left fun eq => no (eq ▸ hit)

private theorem factor (r : Raises d e) (hit : e ∈ μ) (v : ValidMem μ) :
    ∃ θ, μ = extend θ e ∧ d ∉ θ ∧ e ∉ θ := by
  classical
  refine ⟨μ.erase e, (Finset.insert_erase hit).symm, ?_, by simp⟩
  intro h
  obtain ⟨ne, hd⟩ := Finset.mem_erase.mp h
  exact ne (unique v hd hit r.loc r.time)

theorem factor_list (r : Raises d e)
    (both : ∀ s ∈ xs, ValidMem s.1 ∧ ValidMem s.2 ∧ e ∈ s.1 ∧ e ∈ s.2) :
    ∃ ys, xs = adjoin [e] ys ∧ Fresh [d, e] ys := by
  induction xs with
  | nil => exact ⟨[], rfl, by simp [Fresh]⟩
  | cons s xs ih =>
    obtain ⟨l, u, h, k⟩ := both _ (.head _)
    obtain ⟨μ, eq, nd, ne⟩ := factor r h l
    obtain ⟨θ, eq', nd', ne'⟩ := factor r k u
    obtain ⟨ys, es, fresh⟩ := ih (fun t ht => both t (.tail _ ht))
    refine ⟨(μ, θ) :: ys, ?_, ?_⟩
    · rw [es, adjoin_one, adjoin_one, List.map_cons, show s = addPair e (μ, θ) from Prod.ext eq eq']
    · intro m hm t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact ⟨nd, nd'⟩
        · exact ⟨ne, ne'⟩
      · exact fresh m hm t ht

private theorem weaker (r : Raises d e) (v : (Trace.mk a (adjoin [e] xs) w).Valid)
    (fresh : Fresh [d, e] xs) (all : ∀ s ∈ xs, Down (extend s.1 d) d.view) :
    (Trace.mk a (adjoin [d] xs) w).Valid := by
  rw [adjoin_one] at v ⊢
  have no := fresh e (by simp)
  have hit {s} (hs : s ∈ xs) : addPair e s ∈ xs.map (addPair e) := List.mem_map_of_mem hs
  refine ⟨?_, ?_, ?_, ?_, v.order, ?_⟩
  · intro _ ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    obtain ⟨l, u, sub⟩ := v.mem _ (hit hs)
    have inc := extend_le (m := d) (extend_cancel sub (no s hs).1)
    exact ⟨r.weaken l (no s hs).1 (all s hs),
      r.weaken u (no s hs).2 (more inc (all s hs)), inc⟩
  · apply List.pairwise_map.mpr
    have pw := List.pairwise_map.mp v.grows
    exact pw.imp_of_mem (fun hs _ le => extend_le (extend_cancel le (no _ hs).2))
  · intro _ ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact r.down (v.first _ (hit hs))
  · obtain ⟨_, ht, hv⟩ := v.last
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact ⟨addPair d s, List.mem_map_of_mem hs, r.down hv⟩
  · intro _ ht z hz nz
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    have hz' := (mem_add.mp hz).resolve_left (fun eq => nz (eq ▸ new_mem))
    exact v.bound _ (hit hs) z (old_mem hz') (fun g => (mem_add.mp g).elim
      (fun eq => (no s hs).2 (eq ▸ hz')) (fun g => nz (old_mem g)))

theorem suffix (r : Raises d e) (wr : Publishes μ a d) (new : e ∉ μ)
    (v : (Trace.mk e.view ((extend μ e, ρ) :: xs) w).Valid)
    (h : Placed w x p e.view ((extend μ e, ρ) :: xs)) :
    ∃ θ ys, Tight ((μ, θ) :: ys) ((μ, ρ) :: xs) ∧
      (Trace.mk d.view ((extend μ d, θ) :: ys) w).Valid ∧
      Placed w x p d.view ((extend μ d, θ) :: ys) := by
  obtain ⟨z, eq, nd, ne⟩ := factor r (grows h new_mem) (v.mem _ (.head _)).2.1
  obtain ⟨zs, same, fresh⟩ := factor_list (xs := xs) r (by
    intro s hs
    obtain ⟨l, u, sub⟩ := v.mem _ (.tail _ hs)
    have hit := (List.pairwise_cons.mp v.grows).1 s hs (grows h new_mem)
    exact ⟨l, u, hit, sub hit⟩)
  subst ρ
  subst xs
  let us := (μ, z) :: zs
  have form (m : Msg n V) : adjoin [m] us = (extend μ m, extend z m) :: adjoin [m] zs := by
    simp only [adjoin_one, us, List.map_cons, addPair]
  have fd : Fresh [d, e] us := by
    intro m hm s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact ⟨wr.new, nd⟩
      · exact ⟨new, ne⟩
    · exact fresh _ hm _ hs
  have hd := wr.valid.causal d new_mem
  have all : ∀ s ∈ us, Down (extend s.1 d) d.view := by
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact hd
    have hit : addPair e s ∈ adjoin [e] zs := by rw [adjoin_one]; exact List.mem_map_of_mem hs
    have sub := (grows h).trans ((List.pairwise_cons.mp v.grows).1 _ hit)
    exact more (extend_le (extend_cancel sub new)) hd
  refine ⟨extend z d, adjoin [d] zs, .here r wr.new nd ne fresh, ?_⟩
  rw [← form] at v h
  have ok := weaker r v fd all
  have rule : Rule ⟨e.view, adjoin [e] us, w⟩ ⟨e.view, adjoin [d] us, w⟩ :=
    .loosen (xs := []) e d (by simpa [Fresh, and_comm] using fd) r.loc r.val r.start r.time r.le
  have out := relax (rules rule v ok h) r.le le_rfl
  rw [form] at ok out
  exact ⟨earlier ok hd r.le, out⟩

end SSA.RAInterference.Proofs
