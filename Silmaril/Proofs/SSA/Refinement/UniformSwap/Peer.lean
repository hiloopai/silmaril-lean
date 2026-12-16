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

theorem reroute (H : Square M sem J J' sd c c' τ) {v w : GState S E A}
    {R : Finset 𝔸} {x y : A} {r : Part 𝔸 W Fml}
    (padEq : w.1 = v.1 ∪ R) (openGate : (F = fun _ => False) ∧ w.2.2.2 = true ∨ Halted E F ∧ F q)
    (ht : σ.pool.val t = some (Tree.dagger c x, r)) (known : Known E v.1 σ q)
    (good : GoodRev M sem v.1 σ (E.part q))
    (le : LeRev M sem w.1 (Tree.dagger c x) (Tree.dagger c y) r)
    (br : BRel sem E (Tree.go c) (v.1, v.2.1, v.2.2.1) (v.1, σ, q))
    (br' : BRel sem E (Tree.go c) (w.1, w.2.1, w.2.2.1) (w.1, σ.setThr t (Tree.dagger c y) r, q))
    (no : w.2.1.out.dom = ∅) (win : Goal F (sys M sem (E.loop M sem c F)) v) :
    Goal F (sys M sem (E.loop M sem c F)) w := by
  have sub : v.1 ⊆ w.1 := padEq.symm ▸ Finset.subset_union_left
  have more := more_sim H.hW H.hE H.hsem known.env R
  have rel : MoreRel E v.1 R (v.1, σ, q) (w.1, σ, q) := by
    refine ⟨Finset.Subset.refl _, known, 1, fun _ _ => rfl, ?_⟩
    change (w.1, σ, q) = (v.1.map (1 : FinPerm 𝔸).toEmbedding ∪ R, (1 : FinPerm 𝔸) • σ, (1 : FinPerm 𝔸) • q)
    rw [FinPerm.map_eq_of_fixes fun _ _ => rfl, one_smul, one_smul, padEq]
  have newGood := GoodRev.setThr (good.mono sub) ht le.safe' (Finset.Subset.refl _) (stopOk_empty _)
  have split := resplit no br' newGood
  have cmp := LeRev.poolLe H.hW H.hM H.hE H.hI H.hsem le (Finset.Subset.refl _) ht
    (known.mono sub) (good.mono sub)
  rcases openGate with ⟨rfl, flag⟩ | ⟨stop, done⟩
  · have i := (resume_merge H.hW H.hM).inf br (goal_inf win)
    have i' := (resume_splitRev H.hW).inf split (cmp.infs (more.inf rel i))
    have j : (sys M sem (E.resume M sem (Tree.go c) fun _ => False)).Inf (w.1, w.2.1, w.2.2.1) :=
      inf_resume_iff.mpr (Sys3.inf_apart_false_iff.mpr i')
    obtain ⟨D', σ', x', fl⟩ := w
    change fl = true at flag
    subst fl
    exact .inl ((gate_open _).inf rfl j)
  · have d := DivF.div stop.2 ((goal_div stop win).divF H.hW H.hM br) done
    obtain ⟨Z, ρ, h, d'⟩ := cmp.divAt q ⟨w.1, σ, Sys.Reach.refl _, more.div rel d⟩
    have dv : DivF M sem E F (w.1, σ.setThr t (Tree.dagger c y) r, q) := ⟨_, h, done, d'⟩
    have e : w.2.2.1.2.2 = q := split.q_eq
    exact goal_of_div stop (e.symm ▸ done) ((resume_splitRev H.hW).div split (DivF.div stop.2 dv done))

end Proofs

end SSA.Pool.UniformSwap
