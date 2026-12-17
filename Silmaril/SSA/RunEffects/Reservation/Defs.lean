module

public import Silmaril.SSA.RunEffects.Bounds.Defs

/-!
# Pool effects with a separate reservation for the deterministic witness

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/invariant-safety.md`
§7.1 at `0af874d6671c7b922dcf4a89ff9b70799fc559a2`.
Silmaril implements this design alongside the fixed-reservation reading.
-/

@[expose] public section

namespace SSA.RunEffects.Reserved

universe u

open Nom Pool Refinement
open scoped ProdAlg

variable {A F W X : Type u} [DecidableEq A] [Infinite A] [Nominal A F] {S : ActSig.{u}}
  [NomSepAlg A W] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]

variable (M : Machine A S W) (sem : F → Set (Part A W F))
  (Sp : Finset A → Set (Part A W F)) (D : Finset A)
  (c : Tree (thrSigF A F S).R X) (p : Part A W F)

/-- One exit and value per entry, or a bottom bound. -/
abbrev RoR : Prop := Ro M sem (fun _ => ∅) D c p

/-- Both the witness and the comparison use the enlarged reservation.
The witness may depend on the part. -/
def DetR : Prop := ∃ s : Finset A, Det M sem (fun _ => ∅) (D ∪ s) c p

/-- Only the fifth observation of the comparison with bottom is required. -/
abbrev NbR : Prop := ShowsStuckS M sem Sp D c ⊥ p

def UnitR : Pred → Prop
  | .ro => RoR M sem D c p
  | .det => DetR M sem D c p
  | .nb => NbR M sem (fun _ => ∅) D c p

end SSA.RunEffects.Reserved
