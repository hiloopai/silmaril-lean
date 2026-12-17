module

public import Silmaril.SSA.LocalDivergence.Runs.Defs

/-!
# Separate the first feedback handoff from unchanged internal turns

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
row 5 and the plan at `153324c3c2e422a8ec4db99276edf78bd1c7926d`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.RunLimit

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

variable {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {t : 𝔸} {D_R D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q}
  {a : A} {b : A'} {p g₁ : Part 𝔸 W Fml}

namespace Proofs

abbrev Joined (S : ActSig.{u}) (E : Env 𝔸 W Fml Y) (A : Type u) :=
  Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q

variable {v w : Joined S E A} {d : A → Tree (thrSigF 𝔸 Fml S).R Y}

/-- The two readings share internal steps until they disagree on a
return. The witness carries a divergent tail, not only reachability. -/
theorem first_change {α : Type u} {L R : Sys α} {x : α} (same : ∀ s, L.bot s → R.bot s)
    (yes : L.Div x) :
    R.Div x ∨ ∃ y z, L.SReach x y ∧ R.SReach x y ∧ L.step y z ∧ ¬ R.step y z ∧ L.Div z := by
  by_cases h : ∃ y z, L.SReach x y ∧ R.SReach x y ∧ L.step y z ∧ ¬ R.step y z ∧ L.Div z
  · exact .inr h
  left
  refine ⟨fun y => L.SReach x y ∧ R.SReach x y ∧ L.Div y, ⟨.refl, .refl, yes⟩, ?_⟩
  rintro y ⟨l, r, div⟩
  rcases div.unfold with bot | ⟨z, st, tail⟩
  · exact .inl (same _ bot)
  have other : R.step y z := by
    by_contra no
    exact h ⟨y, z, l, r, st, no, tail⟩
  exact .inr ⟨z, other, l.tail st, r.tail other, tail⟩

theorem merge_steps {α β : Type u} {L : Sys α} {R : Sys β} {P : α → β → Prop} {μ : α → ℕ}
    (sim : L.WSim R P μ) {x y : α} {u : β} (rel : P x u) (path : L.SReach x y) :
    ∃ v, R.SReach u v ∧ P y v := by
  induction path with
  | refl => exact ⟨u, .refl, rel⟩
  | tail _ step ih =>
    obtain ⟨v, hv, h⟩ := ih
    rcases sim.step _ _ _ h step with ⟨_, w, a, b, c⟩ | ⟨c, _⟩
    · exact ⟨w, (hv.tail a).trans b, c⟩
    · exact ⟨v, hv, c⟩

omit [Nominal 𝔸 Y] [Nominal 𝔸 A] [MulAction (FinPerm 𝔸) E.Q] in
theorem changed_step (st : (W3r M sem E (Tree.go c)).joined.step v w)
    (no : ¬ (W3r M sem E (Sum.elim Tree.ret d)).joined.step v w) :
    ∃ i a r g, v.2.1.out.val i = some (.inr a, r) ∧
      let y := (v.2.2.1.setThr i (Tree.dagger c a) r).putTok i (v.2.1.tok.val i)
      BigJoin (y.part (E.part v.2.2.2.2)) y.slots g ∧
      w = (w.1, (v.2.1.dropOut i).dropTok i, y, g, v.2.2.2.2) := by
  rcases st with step | move
  · exact (no (.inl step)).elim
  cases move with
  | mk fit rs mv fit' fresh =>
    cases rs with
    | thr hr side => exact (no (.inr (.mk fit (.thr hr side) mv fit' fresh))).elim
    | @resume pool old g q i x r o free absent prod =>
      cases x with
      | inl y => exact (no (.inr (.mk fit (RsThr.resume (d := Sum.elim Tree.ret d) (z := Sum.inl y) free absent prod) mv fit' fresh))).elim
      | inr a =>
        cases mv with
        | cont out _ _ => exact ⟨i, a, r, g, out, prod, rfl⟩

omit [Nominal 𝔸 Y] [Nominal 𝔸 A] [MulAction (FinPerm 𝔸) E.Q] in
theorem after_take (never : NoOut M sem (E.resume M sem (Tree.go c) (fun _ => False)) v)
    (yes : (W3r M sem E (Tree.go c)).joined.Div v) :
    (W3r M sem E (Sum.elim Tree.ret d)).joined.Div v := by
  rcases first_change (L := (W3r M sem E (Tree.go c)).joined) (R := (W3r M sem E (Sum.elim Tree.ret d)).joined)
    (fun _ h => h) yes with div | ⟨x, _, path, _, st, no, _⟩
  · exact div
  obtain ⟨i, _, _, _, out, _⟩ := changed_step st no
  exact (Option.some_ne_none _ (out.symm.trans (never _ (reach_resume_iff.mpr path.reach) i))).elim

end Proofs
end SSA.Pool.RunLimit
