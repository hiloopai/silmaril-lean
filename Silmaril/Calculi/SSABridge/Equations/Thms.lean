module

public import Silmaril.Calculi.SSABridge.Syntax.Thms
public import Silmaril.SSA.Krishnaswami.Iter.Eqv.Thms
public import Silmaril.SSA.Isotope.LetIter.AbortSequence.Normalization.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Kleisli.Thms
import Silmaril.Proofs.Calculi.SSABridge.Equations

/-! # Neel Krishnaswami's λ_iter equations in native LetIter

The source has a sequencing rule for abort. Native `AbortEquiv` adds that
rule, and admits uniformity with a square in the extended relation.
-/

public section

namespace Silmaril.Calculi.SSABridge

open Isotope.LetIter.LocallyNameless
open AbortNormalization (sequenceAborts)
open Elgot

variable {S : SSA.Sig} {Γ : SSA.Ctx S} {A : S.Ty} {a b : SSA.Tm S .imp Γ A}

/-- Preservation of the whole source theory, including pure uniformity. -/
theorem toIter_eqv (e : SSA.Eqv a b) :
    AbortEquiv false .nil (context Γ) (toIter a) (toIter b) (typeCode A) :=
  Proofs.toIter_eqv e

/-- Explicit sequencing of aborts suffices in the base native theory. -/
theorem sequenceAborts_eqv (e : SSA.Eqv a b) :
    Equiv false .nil (context Γ)
      (sequenceAborts (toIter a)) (sequenceAborts (toIter b)) (typeCode A) :=
  AbortNormalization.sequenceAborts_repaired (toIter_eqv e)

universe u

/-- Equality in every lawful native set-valued Elgot interpretation respecting
the pure opcodes. The input environment can be open. -/
theorem toIter_denote_eq [DecidableEq S.Base] (F : S.Base → Type u)
    {m : Type u → Type u} [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]
    (M : Isotope.Semantics.InstructionModel (Ty.denote F) (Op S) m)
    (hp : M.RespectsPure (ε := Bool)) (e : SSA.Eqv a b)
    (ρ : Isotope.Semantics.BoundEnv (Ty.denote F) (context Γ)) :
    (derivation a).denote (Ty.denote F) M (fun x => x.elim) ρ =
      (derivation b).denote (Ty.denote F) M (fun x => x.elim) ρ :=
  Isotope.LetIter.Semantics.Categorical.denote_eq_of_abortEquiv_nil F M hp (toIter_eqv e) _ _ ρ

end Silmaril.Calculi.SSABridge
