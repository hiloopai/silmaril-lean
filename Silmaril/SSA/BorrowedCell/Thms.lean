module

public import Silmaril.SSA.BorrowedCell.Defs
import Silmaril.Proofs.SSA.BorrowedCell.Columns
import Silmaril.Proofs.SSA.BorrowedCell.Hiding

/-! # Existential label hiding using owned cells

Independent proofs about Neel Krishnaswami's SSA-v2 base label equations,
§4.11. Based on the Silmaril contributors' heap rules, argument recovery
and witness elimination. Developed with OpenAI Codex.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/borrowed-cell.md`. -/

@[expose] public noncomputable section

namespace SSA.BorrowedCell

open Ref SSA.Std Nom SepAlg RuleCorrespondence HeapTypicality BaseRuleRepair
open WitnessViews (Reads)
open RecordSaturation (hidden)
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A Y : sig.Ty} {l : sig.LTy}

local notation "I" => model N

variable {L : LTyR (model N) Γ l} {t u : RTm (model N) Γ l (.lab (.arr A))}
  {P : Assn (model N) (A :: Y :: Γ)} {φ : Fx}
local notation "TE" => TypedEquation (baseSpecs N) (effects N)

/-- Each hidden entry separately admits finitely many reversible writes,
ending with an argument unique among compatible fragments. -/
theorem ex_entries {k : sig.LTy} {r s : RTm I Γ l (.lab k)} {T : LTyR I (Y :: Γ) k}
    (h : Entries T.ex) (d : TE L.wk r.wk s.wk T) : TE L r s T.ex :=
  Proofs.ex_of_cores (Proofs.cores h) d

/-- Minimal specialization remainders suffice leaf by leaf, with the
witness sort unchanged throughout the record. -/
theorem ex_of_cores {k : sig.LTy} {r s : RTm I Γ l (.lab k)} {T : LTyR I (Y :: Γ) k}
    (h : CoreEntries T) (d : TE L.wk r.wk s.wk T) : TE L r s T.ex :=
  Proofs.ex_of_cores h d

/-- It suffices to test the minimal footprints of one specialization remainder
after the reversible-key and argument tests. -/
theorem on_core (es : List (Tm sig .pure Γ Y))
    (h : Encodable (RecordBasis.basis (WitnessElimination.Table.core P es)))
    (d : TE L.wk t.wk u.wk (.arr A P φ)) : TE L t u (.arr A (hidden P) φ) :=
  Proofs.on_core es h d

/-- The unchanged remainder can identify the address and original contents.
Neither has to be available as a pure expression. -/
theorem of_guide (c : WitnessPackets.Fresh.Code N A) {R : Assn I (Operand :: Γ)}
    {V : Assn I (A :: Γ)} (g : Reads R)
    (h : ∀ γ x p, p ∈ V.sat (γ, x) → ∃ (k : N) (v : Val N) (f : Heap N),
      f ∈ R.sat (γ, (k, v)) ∧ Join (Heap.single k v) f p) : Encodable V :=
  Proofs.guide c g h

/-- Any finite jointly injective column encoding suffices. -/
theorem of_columns {n : ℕ} (c : Columns N Γ A n) {V : Assn I (A :: Γ)}
    (h : c.available V) : Encodable V := Proofs.columns c h

/-- The sort determines a sufficient number of columns.
No decomposition of the witness, or bound on its support, is required. -/
theorem of_width (R : Fin (width A) → Assn I (Operand :: Γ)) (g : ∀ i, Reads (R i))
    {V : Assn I (A :: Γ)} (h : Available R V) : Encodable V := by
  obtain ⟨c, rfl⟩ := Proofs.enoughColumns R g
  exact of_columns c h

/-- Necessary for this method only. A write cannot change the set of owned keys. -/
theorem no_ambient {V : Assn I (A :: Γ)} (h : Encodable V)
    {γ : (model N).env Γ} {x : (model N).ty A} {w : Heap N}
    (p : w ∈ V.sat (γ, x)) (free : Disjoint w.dom (supp γ)) :
    supp (𝔸 := N) x ⊆ supp γ := Proofs.no_ambient h p free

end SSA.BorrowedCell
