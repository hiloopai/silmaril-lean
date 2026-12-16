module

public import Silmaril.SSA.RecordDerivations.Defs
public import Silmaril.SSA.BaseRuleRepair.StandardRecords.Thms

/-! # Witness use at intermediate labels in Neel Krishnaswami's base calculus -/

@[expose] public section
namespace SSA.RecordDerivations
open Ref SSA.Std BaseStructure BasePreservation.Escape
variable {N : Type} [DecidableEq N] [Infinite N]

/-- A syntactic condition. In a nonempty context this includes the
predicates in ghost instructions, as well as ordinary variable occurrences. -/
def Omits {l k : sig.LTy} : {Δ : Ctx sig} → RTm (model N) Δ l (.lab k) → Prop
  | [], _ => True
  | _ :: Γ, t => ∃ v : RTm (model N) Γ l (.lab k), v.wk = t

/-- Every original rule except label transitivity. -/
def NoCut (b : Rule) : Prop := b ≠ .transLab

/-- The only check concerns the middle term of an outer label transitivity
inference outside a record-only subderivation. Refinements, region equations and all four kinds of judgements
inside the typing and region proofs are unrestricted. -/
inductive Scoped : Site.J N → Prop
  | reg {m L r P ε} : Proven (.reg m L r P ε) → Scoped (.reg m L r P ε)
  | lab {m L t M} : Proven (.lab m L t M) → Scoped (.lab m L t M)
  | eqReg {L r s P} : Proven (.eqReg L r s P) → Scoped (.eqReg L r s P)
  | eqLab {X : Site.J N → Prop} {b L t u M} : NoCut b →
      Step (specs N) (HeapTypicality.effects N) X b (.eqLab L t u M) →
      (∀ i, X i → Scoped i) → Scoped (.eqLab L t u M)
  | record {L t u M} : Outer RecordRule (.eqLab L t u M) → Scoped (.eqLab L t u M)
  | cut {L t v u M} : Omits v → Scoped (.eqLab L t v M) → Scoped (.eqLab L v u M) →
      Scoped (.eqLab L t u M)

end SSA.RecordDerivations
