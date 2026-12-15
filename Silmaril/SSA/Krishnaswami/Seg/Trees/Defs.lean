module

public import Silmaril.SSA.Krishnaswami.Run.Rounds.Thms
public import Silmaril.SSA.Krishnaswami.Tree.DaggerLaws.Thms
public import Silmaril.SSA.Krishnaswami.Tree.Fs.Thms
public import Silmaril.SSA.Krishnaswami.Seg.Elgot.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/Trees.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The trees with a finite support are a complete Elgot monad (model 5.1, 5.3)

* `Tree.dagger_unif`: uniformity for the iteration of trees.  With `Tree.dagger_fix`,
  `Tree.dagger_bind` and `Tree.dagger_codiag` these are the four laws.
* `FsTree.ret`, `FsTree.bind`, `FsTree.dagger`: the unit, sequencing and iteration of the trees with
  a finite support.  The Kleisli maps are the finitely supported functions (`FsTree.Adm`); for one
  that is not, `bind` and `dagger` are `⊥`.
* `fsTree 𝔸 S : ElgotMonad 𝔸`.
-/

@[expose] public section

universe a u

namespace SSA

open Nom OmegaCompletePartialOrder Dom

namespace FsTree

variable {𝔸 : Type a} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  [∀ k, MulAction (FinPerm 𝔸) (S.Arg k)] [∀ k, MulAction (FinPerm 𝔸) (S.Ret k)]
  {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-- The Kleisli maps: the functions with a finite support. -/
def Adm (f : X → FsTree 𝔸 S Y) : Prop :=
  ∃ s : Finset 𝔸, FunSupports (↑s : Set 𝔸) fun x => (f x).1

/-- The unit. -/
def ret (x : X) : FsTree 𝔸 S X :=
  ⟨Tree.ret x, supp x, fun π hπ => by
    rw [Tree.smul_ret, smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_coe.2 ha)]⟩

/-- Sequencing. -/
noncomputable def bind (t : FsTree 𝔸 S X) (f : X → FsTree 𝔸 S Y) : FsTree 𝔸 S Y :=
  Tree.fs 𝔸 (Tree.bind t.1 fun x => (f x).1)

/-- Iteration. -/
noncomputable def dagger (f : X → FsTree 𝔸 S (Y ⊕ X)) (x : X) : FsTree 𝔸 S Y :=
  Tree.fs 𝔸 (Tree.dagger (fun x => (f x).1) x)

end FsTree

end SSA
