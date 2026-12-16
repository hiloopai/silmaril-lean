module

public import Silmaril.SSA.HeapTypicality.Terms.Thms
public import Silmaril.SSA.Krishnaswami.Par.Only.Thms
import Silmaril.Proofs.SSA.HeapTypicality.Rigidity
import Silmaril.Proofs.SSA.HeapTypicality.Transfer
import Silmaril.Proofs.SSA.HeapTypicality.Criterion

/-! Neel Krishnaswami’s C1 and C2 for fixed data, assertions and finite heaps. -/

public section

namespace SSA.HeapTypicality

open Ref SSA.Std Silmaril.SSA.AssertionCompleteness

variable {N : Type} [DecidableEq N] [Infinite N] {I : Implementation N}

/-- The specifications alone force agreement wherever the standard machine does not fault. -/
theorem standard_sub (hs : I.Specified) : (mach N).Sub I.machine :=
  Proofs.standard_sub hs

/-- The unspecified cases are exactly faults of the standard machine. -/
theorem specified_iff : I.Specified ↔ (mach N).Sub I.machine :=
  ⟨standard_sub, Proofs.specified_of_sub⟩

/-- Defaulting a missing read to zero gives a second implementation. -/
theorem distinct_implementation : ∃ J : Class N, J.val ≠ standard N :=
  Proofs.distinct_implementation

/-- Persistence on all safe inputs also forces faults on missing cells. -/
theorem rigid (hs : I.Specified) (hp : ∀ a, I.machine.PersAct a) : I = standard N :=
  Proofs.rigid hs hp

/-- Any two preconditions and exit types with the same denotations suffice. -/
theorem eqReg_transfer (hs : I.Specified) {Γ : Ctx sig} {l : sig.LTy}
    {P : Assn (model N) Γ} {L : LTyR (model N) Γ l}
    {P' : Assn I.model Γ} {L' : LTyR I.model Γ l}
    (hP : P'.sat = P.sat) (hL : L'.post = L.post) {r s : Reg sig Γ l}
    (h : EqReg L (realize (model N) r) (realize (model N) s) P) :
    EqReg L' (realize I.model r) (realize I.model s) P' :=
  Proofs.eqReg_transfer hs hP hL h

/-- All real regions, arbitrary refined exits, every compatible frame.
There is no locality, termination or loop-free premise. -/
theorem typical : (language N).Typical (distinguished N) :=
  Proofs.typical

/-- A single standard derivation suffices for validity in the fixed class.
Conversely, for these real programs, validity implies such a derivation. -/
theorem uniform_blocks {Γ : Ctx sig} {A : sig.Ty} {P : Assn (model N) Γ}
    {U : Assn (model N) (A :: Γ)} {φ : Fx} {r s : Reg sig Γ (.arr A)} {d n d' n' : ℕ}
    (hr : Block A d n (realize (model N) r)) (hs : Block A d' n' (realize (model N) s))
    (hp : Named P) (hb : OneLive n (realize (model N) r) P) :
    (∀ J, (language N).Valid J (.arr A U φ) r s P) ↔
      Der (specs N) (effects N) (.eqReg (.arr A U φ) (realize (model N) r) (realize (model N) s) P) :=
  ⟨fun h => (equation_iff hr hs hp hb).mp (h (distinguished N)),
    fun h => typical (.arr A U φ) r s P ((equation_iff hr hs hp hb).mpr h)⟩

/-- C1 with the derivation oracle at the standard model is equivalent to
representability of partially correct terms and faithfulness of the
quotient in any one specified implementation. -/
theorem criterion (J : Class N) :
    (language N).C1 (distinguished N) (specs N) (effects N) ↔
      ∀ {Γ l} (L : LTyR (model N) Γ l) (P : Assn (model N) Γ),
        (∀ r, TypReg L (realize (model N) r) P → ∃ t : Terms.Region L P, t.term = r) ∧
          Function.Injective (Terms.interpret (L := L) (P := P) J) :=
  Proofs.criterion J

end SSA.HeapTypicality
