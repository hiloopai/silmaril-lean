module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Cut

/-!
# Replay of the infinite suffix with sibling threads intact

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

variable {J : Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {t : 𝔸} {D_R D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q}
  {a : A} {b : A'} {p g₁ : Part 𝔸 W Fml}

namespace Proofs

-- After the first result is consumed there are no other results.
-- At equal known sets this allows the merged pool to be split again.
omit [MulAction (FinPerm 𝔸) E.Q] [Nominal 𝔸 A] in
private theorem resplit {v : GState S E A} (no : v.2.1.out.dom = ∅)
    (br : BRel sem E (Tree.go c) (v.1, v.2.1, v.2.2.1) (v.1, σ, q))
    (good : GoodRev M sem v.1 σ (E.part q)) :
    FRelRev M sem E (Tree.go c) (v.1, σ, q) (v.1, v.2.1, v.2.2.1) := by
  obtain ⟨s, r, un, pr, jr, ids⟩ := br
  change Unret v.2.1.out.dom v.2.1 s at un
  rw [no] at un
  obtain rfl := un.func (Unret.refl _)
  exact ⟨r, pr, jr, Finset.Subset.refl _, fun _ _ => Finset.subset_union_left, good, ids⟩

abbrev Enabled (E : Env 𝔸 W Fml Y) (F : E.Q → Prop) (q : E.Q) (flag : Bool) : Signal → Prop
  | .autonomous => Halted E F ∧ F q
  | .marked => (F = fun _ => False) ∧ flag = true

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem merged_signal (H : Square M sem J J' sd c c' τ) {v : GState S E A} {flag : Bool}
    (openGate : (F = fun _ => False) ∧ flag = true ∨ Halted E F ∧ F q)
    (br : BRel sem E (Tree.go c) (v.1, v.2.1, v.2.2.1) (v.1, σ, q))
    (win : Goal F (sys M sem (E.loop M sem c F)) v) :
    ∃ z, Enabled E F q flag z ∧ z.holds M sem E q v.1 σ := by
  rcases openGate with ⟨rfl, fl⟩ | ⟨stop, done⟩
  · exact ⟨.marked, ⟨rfl, fl⟩, (resume_merge H.hW H.hM).inf br (goal_inf win)⟩
  · exact ⟨.autonomous, ⟨stop, done⟩, stop.2 q done, DivF.div stop.2 ((goal_div stop win).divF H.hW H.hM br) done⟩

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem split_signal (H : Square M sem J J' sd c c' τ) {w : GState S E A} {z : Signal}
    (good : GoodRev M sem w.1 σ (E.part q))
    (br : BRel sem E (Tree.go c) (w.1, w.2.1, w.2.2.1) (w.1, σ, q))
    (no : w.2.1.out.dom = ∅) (enabled : Enabled E F q w.2.2.2 z)
    (yes : z.holds M sem E q w.1 σ) :
    Goal F (sys M sem (E.loop M sem c F)) w := by
  have split := resplit no br good
  cases z with
  | marked =>
    obtain ⟨rfl, flag⟩ := enabled
    have i := (resume_splitRev H.hW).inf split yes
    have j : (sys M sem (E.resume M sem (Tree.go c) fun _ => False)).Inf (w.1, w.2.1, w.2.2.1) :=
      inf_resume_iff.mpr (Sys3.inf_apart_false_iff.mpr i)
    obtain ⟨D', σ', x', fl⟩ := w
    change fl = true at flag
    subst fl
    exact .inl ((gate_open _).inf rfl j)
  | autonomous =>
    obtain ⟨stop, done⟩ := enabled
    have e : w.2.2.1.2.2 = q := split.q_eq
    exact goal_of_div stop (e.symm ▸ done) ((resume_splitRev H.hW).div split yes.2)

end Proofs

end SSA.Pool.UniformSwap
