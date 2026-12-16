module

public import Silmaril.SSA.ImplementationMaps.Validity.Thms

/-! # Observing blocked runs in Neel Krishnaswami's model pullback -/

@[expose] public section

namespace SSA.Ref.ImplementationMaps

open Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

/-- In this auxiliary machine a blocked instruction faults. This preserves
every transition of a run, including transitions that bind names. -/
noncomputable def strict (M : Machine 𝔸 S W) : Machine 𝔸 S W := pull M Tree.op

/-- On a successful collapse there is no blocked branch hidden alongside the
exits. This condition is on the implementations, never on the caller. -/
def Unblocked {Sg : Sig} {I : Model 𝔸 Sg W} (F : Syntax I) : Prop :=
  ∀ a w, Accepts I.M (F.code a) w → ¬ I.M.Blocked (F.code a) w

end SSA.Ref.ImplementationMaps
