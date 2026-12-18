module

public import Silmaril.SSA.StagePrefix.Keep.Thms

/-! Independent proofs for the loop stage proposed by Neel Krishnaswami
in *ssa-v2*, §4.15. See `docs/ssa/ssa-v2/comparisons/stage-prefix.md`. -/

public section

universe u

namespace SSA.Pool.StagePrefix

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.Vc314fd3e.SC.Pool.Env (goOn)
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y A : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
  {R : Y ⊕ A → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}

namespace Proofs

variable {ok : (Env.lazyOf M sem E G R F).Q → Prop} {u v : Point S E A}
  (d : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R Y)

/-- From a shut gate, either the whole marked behavior is possible without
collection, or there is a first collection with a marked suffix. Feedback
requires an earlier mark in the prefix unless the gate exception applies.
Use `keep` on the same prefix for the invariants needed by StageLink. -/
theorem first_collection (start : AtStart u)
    (shut : u.2.2.2 = false)
    (h : (sys M sem ((Env.lazyOf M sem E G R F).gate ok)).Inf u) :
    let H := (Env.lazyOf M sem E G R F).gate ok
    let P := before M sem H
    let T := before M sem (goOn M sem E F d)
    (P.Inf u ∧ T.Inf (beside u)) ∨
    ∃ (w : Point S E A) (acc : Bool) (v : Point S E A),
      let x := lzOf w.2.2.1
      let y := lzOf v.2.2.1
      P.Reach u w ∧ AtStart w ∧ T.Reach (beside u) (beside w) ∧
      (sys M sem H).move w acc v ∧ (sys M sem H).Inf v ∧
      (sys M sem (Env.lazyOf M sem E G R F)).Inf (v.1, v.2.1, .inl y) ∧
      ∃ t z p tk B whole,
        v.2.2.1 = .inl y ∧ v.1 = w.1 ∪ B ∪ supp (𝔸 := 𝔸) whole.1 ∧
        FitsAt sem w.2.1 x.prod whole ∧
        LzThr M sem (SSA.SC.Pool.Env.liberal M sem E F) G R
          (LzSt.start S Y x.prod x.env x.seen) B B (.cont t z p tk) y ∧
        Move sem w.2.1 x.prod (.cont t z p tk) v.2.1 (LzSt.shown y) ∧
        Fits sem v.2.1 (LzSt.shown y) ∧ Disjoint B (w.1 ∪ supp (𝔸 := 𝔸) whole.1) ∧
        (acc = true → F x.env.env) ∧
        (∀ a, z = Sum.inr a → ok w.2.2.1 ∨
          ∃ s r, P.Reach u s ∧ P.move s true r ∧ P.Reach r w ∧
            T.Reach (beside u) (beside s) ∧ T.move (beside s) true (beside r) ∧
            T.Reach (beside r) (beside w)) := by
  intro H P T
  rcases first_inf h with hi | ⟨w, acc, v, pre, hm, ne, post⟩
  · exact .inl ⟨hi, inf d start hi⟩
  obtain ⟨sw, path⟩ := reach d start pre
  obtain ⟨t, z, p, tk, B, whole, eq, names, fit, cont, mv, fits, fresh, mark, guard⟩ := take sw hm ne
  have raw := (gate_sim ok).inf rfl post
  rw [eq] at raw
  refine .inr ⟨w, acc, v, pre, sw, path, hm, post, raw, t, z, p, tk, B, whole,
    eq, names, fit, cont, mv, fits, fresh, mark, ?_⟩
  intro a ha
  rcases guard a ha with flag | allow
  · obtain ⟨s, r, p₁, m, p₂⟩ := marked pre shut flag
    obtain ⟨ss, q₁⟩ := reach d start p₁
    obtain ⟨sr, m'⟩ := move d ss m
    exact .inr ⟨s, r, p₁, m, p₂, q₁, m', (reach d sr p₂).2⟩
  · exact .inl allow

end Proofs

end SSA.Pool.StagePrefix
