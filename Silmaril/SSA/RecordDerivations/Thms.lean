module

public import Silmaril.SSA.RecordDerivations.Hide.Thms
public import Silmaril.SSA.RecordDerivations.Pointwise.Thms
import Silmaril.Proofs.SSA.RecordDerivations.Binary
import Silmaril.Proofs.SSA.RecordDerivations.Reassemble

/-! # Deriving record meet directly in Neel Krishnaswami's refined SSA -/

public section
namespace SSA.RecordDerivations
open Ref SSA.Std BaseStructure BasePreservation.Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
    {L K : LTyR (model N) Γ l} {M V : LTyR (model N) Γ k}
    {t u : RTm (model N) Γ l (.lab k)}

/-- Build a checked outer inference using the original one-step constructors. -/
theorem Outer.step {R : Rule → Prop} {b : Rule}
    (e : Step (specs N) (HeapTypicality.effects N) (Outer R) b (.eqLab L t u M)) (h : R b) :
    Outer R (.eqLab L t u M) :=
  .eqLab h e (fun _ a => a)

/-- Forget the check on the outer label inferences. -/
theorem Outer.derive {R : Rule → Prop} {i : Site.J N} (d : Outer R i) : Proven i :=
  Proofs.derive d

/-- A global rule check suffices, though the region and typing proofs need no such check. -/
theorem Outer.of_on {R : Rule → Prop} {i : Site.J N}
    (d : On (specs N) (HeapTypicality.effects N) R i) : Outer R i :=
  Proofs.from_on d

/-- Combine even different stoup refinements and entry records.
No agreement of the two proof trees or their internal interfaces is assumed. -/
theorem join (d : Outer Direct (.eqLab L t u M)) (e : Outer Direct (.eqLab K t u V)) :
    Proven (.eqLab (L.meet K) t u (M.meet V)) :=
  Proofs.join d e

/-- The original binary meet conclusion by induction on direct label derivations.
Regions may diverge, contain choice and use unrestricted replacement proofs. -/
theorem meet (d : Outer Direct (.eqLab L t u M)) (e : Outer Direct (.eqLab L t u V)) :
    Proven (.eqLab L t u (M.meet V)) :=
  Proofs.meet d e

/-- Record operations with arbitrary label transitivity. The two derivations
may compare the same handlers by entirely different intermediate labels. -/
theorem meet_record (d : Outer RecordRule (.eqLab L t u M)) (e : Outer RecordRule (.eqLab L t u V)) :
    Proven (.eqLab L t u (M.meet V)) :=
  Proofs.meet_record d e

/-- Merge independent record proofs at different stoups. This form composes
directly with stoup-let and recursive congruence. -/
theorem join_record (d : Outer RecordRule (.eqLab L t u M)) (e : Outer RecordRule (.eqLab K t u V)) :
    Proven (.eqLab (L.meet K) t u (M.meet V)) :=
  let h := Proofs.both d.derive e.derive
  ((Proofs.related d).meet (Proofs.related e)).realize h.1 h.2

end SSA.RecordDerivations
