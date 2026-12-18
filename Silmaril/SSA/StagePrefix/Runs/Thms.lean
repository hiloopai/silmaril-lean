module

public import Silmaril.SSA.StagePrefix.Move.Thms
import Silmaril.Proofs.SSA.StagePrefix.Runs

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

/-- Every finite prefix projects without collection, for any continuation. -/
theorem reach (start : AtStart u) (h : (before M sem ((Env.lazyOf M sem E G R F).gate ok)).Reach u v) :
    AtStart v ∧ (before M sem (goOn M sem E F d)).Reach (beside u) (beside v) :=
  Proofs.reach d start h

/-- The infinite branch of `first_inf` projects with infinitely many
marked moves and no collection, even for an arbitrary continuation. -/
theorem inf (start : AtStart u) (h : (before M sem ((Env.lazyOf M sem E G R F).gate ok)).Inf u) :
    (before M sem (goOn M sem E F d)).Inf (beside u) :=
  Proofs.inf d start h

/-- The witness to setting the flag lies strictly inside the pre-collection
system, so its mark also transfers under `move`. -/
theorem marked
    (h : (before M sem ((Env.lazyOf M sem E G R F).gate ok)).Reach u v)
    (shut : u.2.2.2 = false) (set : v.2.2.2 = true) :
    ∃ a b, (before M sem ((Env.lazyOf M sem E G R F).gate ok)).Reach u a ∧
      (before M sem ((Env.lazyOf M sem E G R F).gate ok)).move a true b ∧
      (before M sem ((Env.lazyOf M sem E G R F).gate ok)).Reach b v :=
  Proofs.marked h shut set

end SSA.Pool.StagePrefix
