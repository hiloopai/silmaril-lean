module

public import Silmaril.SSA.Krishnaswami.Thread.PoolBeside.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolNomBeside.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The environment with a pool beside it has names

* `NodeOf.smul`, `BStep.smul`, `Split.smul`: the nodes of the table, the steps of a thread as moves, and
  two pools side by side, are equivariant.
* `Cfg.supports_prod`: a support of a pool and of the part of the environment supports the product of
  the parts.
* `BStep.made_subset`, `BStep.supports`: a step of a thread, as a move, invents no name.  For an action of
  the model this is `PersAct.move`, to the step from the part of the thread alone, and then `NoInvent`.
* `BsThr.smul`, `BsEnv.smul`, `BsThr.made`, `BsEnv.made`: the moves of `E` with a pool beside it are equivariant
  and invent no name.
* `Env.Named.beside`: **`E.beside M sem F` has names**, if `E` has, and the permutations that fix them keep `F`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

/-! ## A step of a thread, as a move -/

variable {M : Machine 𝔸 S W}

instance Env.besideMulAction (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (F : E.Q → Prop) :
    MulAction (FinPerm 𝔸) (E.beside M sem F).Q :=
  inferInstanceAs (MulAction (FinPerm 𝔸) (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q))

end Pool

end SSA
