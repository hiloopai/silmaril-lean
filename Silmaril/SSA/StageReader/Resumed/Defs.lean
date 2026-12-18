module

public import Silmaril.SSA.KrishnaswamiUnifForward.Thread.PoolLazyFwd.Shared.Defs
public import Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLiberalSoundB.Defs

/-! Joining a resumed round to an external pool in Neel Krishnaswami’s loop stage. -/

@[expose] public section

universe u

namespace SSA.Pool.StageReader

open Nom SepAlg
open SSA.Vc314fd3e.SC.Pool.Env (goOn)
open SSA.Ve4af7af9.SC.Pool (LibJoinF)
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y Z : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]

/-- A round with a continuation represents an external pool through
one intermediate pool beside the liberal observer. -/
def Resumed (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸)
    (d : Z → Tree (thrSigF 𝔸 Fml S).R Y)
    (w : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (goOn M sem E (fun _ => False) d).Q)
    (s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) : Prop :=
  ∃ π v m, BRel sem (SSA.SC.Pool.Env.liberal M sem E (fun _ => False)) d w v ∧
    LibJoinF M sem E G π v s m

end SSA.Pool.StageReader
