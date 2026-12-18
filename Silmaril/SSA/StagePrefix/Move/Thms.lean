module

public import Silmaril.SSA.StagePrefix.First.Thms
public import Silmaril.SSA.KrishnaswamiUnifForward.Thread.PoolLazyFwd.Shared.Defs
import Silmaril.Proofs.SSA.StagePrefix.Move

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

variable {ok : (Env.lazyOf M sem E G R F).Q → Prop} {u v : Point S E A}
  (d : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R Y)

/-- One gated move preserves its mark when the flag is forgotten. -/
theorem drop_move {acc : Bool} (h : (sys M sem ((Env.lazyOf M sem E G R F).gate ok)).move u acc v) :
    (sys M sem (Env.lazyOf M sem E G R F)).move (u.1, u.2.1, u.2.2.1) acc (v.1, v.2.1, v.2.2.1) :=
  Proofs.drop_move h

theorem drop_step (h : (sys M sem ((Env.lazyOf M sem E G R F).gate ok)).step u v) :
    (sys M sem (Env.lazyOf M sem E G R F)).step (u.1, u.2.1, u.2.2.1) (v.1, v.2.1, v.2.2.1) :=
  Proofs.drop_step h

/-- Until collection the same steps are available with any continuation. -/
theorem step (start : AtStart u) (h : (before M sem ((Env.lazyOf M sem E G R F).gate ok)).step u v) :
    AtStart v ∧ (sys M sem (goOn M sem E F d)).step (beside u) (beside v) :=
  Proofs.step d start h

/-- A noncollecting observer move keeps the rest empty, including in the
projection to the liberal observer with a fixed continuation. -/
theorem move {acc : Bool} (start : AtStart u)
    (h : (before M sem ((Env.lazyOf M sem E G R F).gate ok)).move u acc v) :
    AtStart v ∧ (before M sem (goOn M sem E F d)).move (beside u) acc (beside v) :=
  Proofs.move d start h

/-- Recover the very label used by the gate, the matching continuation and
pool move, and the fits and freshness needed at a stage boundary. -/
theorem take {acc : Bool} (start : AtStart u)
    (h : (sys M sem ((Env.lazyOf M sem E G R F).gate ok)).move u acc v)
    (ne : v.2.1.out.dom ≠ u.2.1.out.dom) :
    let x := lzOf u.2.2.1
    let y := lzOf v.2.2.1
    ∃ t z p tk B whole,
      v.2.2.1 = .inl y ∧ v.1 = u.1 ∪ B ∪ supp (𝔸 := 𝔸) whole.1 ∧
      FitsAt sem u.2.1 x.prod whole ∧
      LzThr M sem (SSA.SC.Pool.Env.liberal M sem E F) G R
        (LzSt.start S Y x.prod x.env x.seen) B B (.cont t z p tk) y ∧
      Move sem u.2.1 x.prod (.cont t z p tk) v.2.1 (LzSt.shown y) ∧
      Fits sem v.2.1 (LzSt.shown y) ∧ Disjoint B (u.1 ∪ supp (𝔸 := 𝔸) whole.1) ∧
      (acc = true → F x.env.env) ∧ (∀ a, z = Sum.inr a → u.2.2.2 = true ∨ ok u.2.2.1) :=
  Proofs.take start h ne

end SSA.Pool.StagePrefix
