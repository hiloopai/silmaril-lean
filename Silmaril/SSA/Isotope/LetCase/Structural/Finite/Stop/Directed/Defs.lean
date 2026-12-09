module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Defs
public import Silmaril.SSA.Isotope.LetCase.Ordered.Directed.Defs

/-! # Runs in the directed pending-request model

`drun d ρ` runs an exact LetCase derivation over the signature `DirSig Ψ S T`
in the directed trace model `dirModel`. That model is #6781's pending-request
model, except that `hi` also behaves as `lo` at the same operand.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open Ordered.Directed (DirSig dirModel)

variable {α Ψ : Type} [HasTy Ψ (Ty α)] {S T : Ty α}

/-- Run an exact derivation in the directed pending-request model. -/
def drun {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty (DirSig Ψ S T) n} {A : Ty α}
    (d : Derivation (DirSig Ψ S T) Γ₀ β t A) (ρ : Isotope.Semantics.BoundEnv (Val α) β) :
    Obs α (DirSig Ψ S T) (Val α A) :=
  d.denote (Val α) dirModel (fun x => x.elim) ρ

end Silmaril.Isotope.LetCase.Structural.Finite.Stop
