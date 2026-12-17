module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffR.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolRename.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidForget.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDNames.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/EffREnd.lean
   Revision 4b7f6b5085ac930ff26a10957c82338f8e0799eb. See docs/ssa/ssa-v2/krishnaswami-run-effects.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

/-- A stationary observer with its frame stored in the state. -/
def Env.quiet (𝔸 W Fml X : Type u) : Env 𝔸 W Fml X where
  Q := Part 𝔸 W Fml
  part := id
  move := fun _ _ _ _ _ _ => False

instance Env.quiet.instMulAction : MulAction (FinPerm 𝔸) (Env.quiet 𝔸 W Fml X).Q :=
  inferInstanceAs (MulAction (FinPerm 𝔸) (Part 𝔸 W Fml))

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

section Start

variable (S) (sem : Fml → Set (Part 𝔸 W Fml)) (X)

/-- Some named observer and initial table fit the part with at least the given names. -/
def HasStart (D : Finset 𝔸) (p : Part 𝔸 W Fml) : Prop :=
  ∃ (E : Env 𝔸 W Fml X) (_ : MulAction (FinPerm 𝔸) E.Q) (D₁ : Finset 𝔸) (q : E.Q) (t : 𝔸)
    (T : Tbl 𝔸 W Fml) (o : Option Fml), D ⊆ D₁ ∧ Start E D₁ T t p o q ∧
      Fits sem (Cfg.one T t (⊥ : Tree (thrSigF 𝔸 Fml S).R X) p o) (E.part q)

end Start

end Pool

end SSA
