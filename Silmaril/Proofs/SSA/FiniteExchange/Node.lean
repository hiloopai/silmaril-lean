module

public import Silmaril.Proofs.SSA.FiniteExchange.Cut

/-! One-step expansion, choosing bound names away from a common support. -/

@[expose] public section
namespace SSA.FiniteExchange

open Nom Machine SepAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {a : S.Act} {f g : S.R a → Tree S.R X} {D B : Finset 𝔸} {x : S.R a} {c : Tree S.R X} {w v : W}

/-- A normalized representative of a primitive outcome. -/
def Branch (M : Machine 𝔸 S W) (a : S.Act) (w : W) (D B : Finset 𝔸) (x : S.R a) (v : W) :=
  ∃ O, M.step a w = some O ∧ Res.mk B (x, v) ∈ O ∧ B ⊆ supp (x, v) ∧ Disjoint B (supp w) ∧ Disjoint B D

theorem Branch.step (h : Branch M a w D B x v) (s : Supports (↑D : Set 𝔸) (Tree.node a f)) :
    M.Step (Tree.node a f) w B (f x) v := by
  obtain ⟨O, i, j, k, l, m⟩ := h
  exact ⟨a, f, O, x, rfl, i, j, k, ⟨D, s, m⟩, l, rfl⟩

theorem invert (h : M.Step (Tree.node a f) w B c v) (d : Disjoint B D) :
    ∃ x, Branch M a w D B x v ∧ c = f x := by
  obtain ⟨b, k, O, x, e, i, j, m, _, l, r⟩ := h
  obtain rfl := Tree.node_act_inj e
  obtain rfl := Tree.node_inj e
  exact ⟨x, ⟨O, i, j, m, l, d⟩, r⟩

theorem div_node (e : M.Equivariant) (s : Supports (↑D : Set 𝔸) (Tree.node a f)) :
    M.Diverges (Tree.node a f) w ↔ ∃ B x v, Branch M a w D B x v ∧ M.Diverges (f x) v := by
  constructor
  · intro h
    rcases h.unfold with j | ⟨_, _, _, p, k⟩
    · exact (Tree.bot_ne_node _ _ j.symm).elim
    obtain ⟨π, r, d⟩ := p.rename e D
    obtain ⟨x, t, u⟩ := invert r d
    exact ⟨_, x, _, t, u ▸ k.smul e π⟩
  · rintro ⟨_, _, _, p, k⟩; exact k.step (p.step s)

theorem exit_node (e : M.Equivariant) (s : Supports (↑D : Set 𝔸) (Tree.node a f)) (o) :
    M.ExitsTo (Tree.node a f) w o ↔
      ∃ B x v p, Branch M a w D B x v ∧ M.ExitsTo (f x) v p ∧ o = Res.nu B p := by
  constructor
  · rintro ⟨_, _, _, k, rfl⟩
    obtain ⟨_, _, _, i, r⟩ := k.avoiding e D
    generalize j : Tree.node a f = c at i
    cases i with
    | ret => exact (Tree.ret_ne_node _ _ _ j.symm).elim
    | step h m k =>
      rw [← j] at h
      obtain ⟨x, t, rfl⟩ := invert h.step m
      exact ⟨_, x, _, _, t, ⟨_, _, _, k.exits, rfl⟩, r⟩
  · rintro ⟨_, _, _, _, p, ⟨_, _, _, k, rfl⟩, rfl⟩
    exact ⟨_, _, _, .step (p.step s) k, rfl⟩

theorem fault_node (e : M.Equivariant) (s : Supports (↑D : Set 𝔸) (Tree.node a f)) :
    M.Faults (Tree.node a f) w ↔ M.step a w = none ∨
      ∃ B x v, Branch M a w D B x v ∧ M.Faults (f x) v := by
  constructor
  · rintro ⟨_, u, b, k, r, t, i⟩
    cases r with
    | refl => exact .inl (Tree.node_act_inj t ▸ i)
    | step p r =>
      obtain ⟨π, h, d⟩ := p.rename e D
      obtain ⟨x, l, m⟩ := invert h d
      have j : M.Faults _ _ := ⟨_, u, b, k, r, t, i⟩
      exact .inr ⟨_, x, _, l, m ▸ j.smul e π⟩
  · rintro (i | ⟨_, _, _, p, _, u, b, k, r, t, i⟩)
    · exact ⟨_, _, _, _, .refl .., rfl, i⟩
    · exact ⟨_, u, b, k, .step (p.step s) r, t, i⟩

theorem node_cong (e : M.Equivariant) (s : Supports (↑D : Set 𝔸) (Tree.node a f))
    (t : Supports (↑D : Set 𝔸) (Tree.node a g))
    (h : ∀ B x v, Branch M a w D B x v → M.out (f x) v = M.out (g x) v) :
    M.out (Tree.node a f) w = M.out (Tree.node a g) w := by
  have i := fun B x v p => out_eq_iff.mp (h B x v p)
  rw [out_eq_iff, fault_node e s, fault_node e t]
  refine ⟨by grind, fun n => ⟨fun o => ?_, ?_⟩⟩
  · rw [exit_node e s, exit_node e t]
    constructor <;> rintro ⟨B, x, v, p, k, l, m⟩
    all_goals
      have j := ((i _ _ _ k).2 (fun u => n (.inr ⟨_, _, _, k, u⟩))).1 p
      exact ⟨B, x, v, p, k, by tauto, m⟩
  · rw [div_node e s, div_node e t]; grind

end SSA.FiniteExchange
