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

/-- Check the middle term of label transitivity and the terms in the five
typing premises of simulation. Only the latter's auxiliary system need not
be recoverable from the conclusion. No record, effect or typing proof is checked. -/
def Check (b : Rule) : Site.J N → Prop
  | .eqLab _ t _ _ => b = .transLab → Omits t
  | .lab _ _ t _ => b = .fixSim → Omits t
  | _ => True

/-- All label inferences, with a scope check on auxiliary terms.
The entire derivation below any typing or region equation is unrestricted. -/
inductive Scoped : Site.J N → Prop
  | reg {m L r P ε} : Proven (.reg m L r P ε) → Scoped (.reg m L r P ε)
  | lab {m L t M} : Proven (.lab m L t M) → Scoped (.lab m L t M)
  | eqReg {L r s P} : Proven (.eqReg L r s P) → Scoped (.eqReg L r s P)
  | eqLab {X : Site.J N → Prop} {b L t u M} :
      Step (specs N) (HeapTypicality.effects N) (fun i => Check b i ∧ X i) b (.eqLab L t u M) →
      (∀ i, X i → Scoped i) → Scoped (.eqLab L t u M)

/-- These outer rules never require an additional scope check. -/
def NoAuxiliary (b : Rule) : Prop := b ≠ .transLab ∧ b ≠ .fixSim

end SSA.RecordDerivations
