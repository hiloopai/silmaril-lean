module

public import Silmaril.SSA.RunEffects.Return.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolRename.Thms
public import Silmaril.SSA.Krishnaswami.Thread.SafeDNames.Thms
import Silmaril.Proofs.SSA.RunEffects.Forget

/-! Name support for (E6) of **Neel Krishnaswami**. An admitted
return is supported by the names of the code and its initial part.
Otherwise the read-only predicate can use bottom. -/

public section

namespace SSA.RunEffects.Reserved

universe u

open Nom Pool Refinement
open scoped ProdAlg

variable {A F W X : Type u} [DecidableEq A] [Infinite A] [Nominal A F] {S : ActSig.{u}}
  [NomSepAlg A W] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Sp : Finset A → Set (Part A W F)} {D : Finset A}
  {c d : Tree (thrSigF A F S).R X} {p : Part A W F}

variable (hw : NomSepAlg.W1 A W) (he : M.Equivariant)
  (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))
  {s : Finset A}
include hw he hs

/-- The names in the bound need not even contain D. -/
theorem Admits.supports_result {x : X} (a : Admits sem c p) (hc : Supports (↑D : Set A) c)
    (hp : supp p ⊆ D) (le : LeRet M sem s c (Tree.ret x) p) : Supports (↑D : Set A) x :=
  Proofs.supports_result hw he hs a hc hp le

theorem RoR.forget (hc : Supports (↑D : Set A) c) (hp : supp p ⊆ D)
    (h : RoR M sem (D ∪ s) c p) : RoR M sem D c p :=
  Proofs.forget_ro hw he hs hc hp h

theorem UnitR.forget {π : Pred} (hc : Supports (↑D : Set A) c) (hp : supp p ⊆ D)
    (h : UnitR M sem (D ∪ s) c p π) : UnitR M sem D c p π := by
  cases π <;> first
    | exact RoR.forget hw he hs hc hp h | exact DetR.reserve h D | exact NbR.forget hw he hs hc h

end SSA.RunEffects.Reserved
