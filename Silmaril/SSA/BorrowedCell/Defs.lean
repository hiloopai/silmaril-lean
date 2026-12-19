module

public import Silmaril.SSA.RuleCorrespondence.HeapRules
public import Silmaril.SSA.WitnessElimination.Table.Defs
public import Silmaril.SSA.WitnessViews.Defs

/-! # Reversible writes at an existential label entry

Independent proofs about Neel Krishnaswami's SSA-v2 base label equations,
§4.11. Based on the Silmaril contributors' heap rules, argument recovery
and witness elimination. Developed with OpenAI Codex.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/borrowed-cell.md`. -/

@[expose] public noncomputable section

namespace SSA.BorrowedCell

open Ref SSA.Std Nom SepAlg
open WitnessViews (Reads)
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A Y : sig.Ty}

local notation "I" => model N

abbrev Loc : sig.Ty := .base .loc
abbrev Word : sig.Ty := .base .val
/-- A standard write takes an address and a replacement word. -/
abbrev Operand : sig.Ty := .prod Loc Word

/-- The two observations choose the forward and reverse writes.
The two heaps agree on the remainder outside the cell. -/
def Turn (R S : Assn I (Operand :: Γ)) (δ : (model N).env Γ) (p q : Heap N) : Prop :=
  ∃ (k : N) (a b : Val N) (f : Heap N),
    Join (Heap.single k a) f p ∧ Join (Heap.single k b) f q ∧
    p ∈ R.sat (δ, (k, b)) ∧ q ∈ S.sat (δ, (k, a))

theorem Turn.smul {R S : Assn I (Operand :: Γ)} {δ : (model N).env Γ} {p q : Heap N}
    (h : Turn R S δ p q) (π : FinPerm N) : Turn R S (π • δ) (π • p) (π • q) := by
  obtain ⟨k, a, b, f, i, j, h, g⟩ := h
  exact ⟨π k, π • a, π • b, π • f, Heap.smul_single π k a ▸ NomSepAlg.join_smul π i,
    Heap.smul_single π k b ▸ NomSepAlg.join_smul π j, R.smul_mem π _ _ h, S.smul_mem π _ _ g⟩

/-- A change of contents with a functional operand in each direction. -/
structure Edit (N : Type) [DecidableEq N] [Infinite N] (Γ : Ctx sig) where
  put : Assn (model N) (Operand :: Γ)
  undo : Assn (model N) (Operand :: Γ)
  readPut : Reads put
  readUndo : Reads undo

/-- Every admitted heap has an image under both observations. -/
def Edit.covers (e : Edit N Γ) (P : Assn I Γ) : Prop :=
  ∀ δ p, p ∈ P.sat δ → ∃ q, Turn e.put e.undo δ p q

/-- All images at the same environment and argument. -/
def Edit.image (e : Edit N Γ) (P : Assn I Γ) : Assn I Γ where
  sat δ := {q | ∃ p, p ∈ P.sat δ ∧ Turn e.put e.undo δ p q}
  smul_mem π δ _ h := let ⟨p, m, t⟩ := h; ⟨π • p, P.smul_mem π δ p m, t.smul π⟩

/-- One fixed finite sequence of reversible writes makes the argument
unique on compatible heaps. The sequence can be empty. -/
inductive Encodable : Assn I (A :: Γ) → Prop
  | done {P} : Reads P → Encodable P
  | step {P} (e : Edit N (A :: Γ)) : e.covers P → Encodable (e.image P) → Encodable P

/-- Check each arrow independently after hiding. -/
def Entries : {k : sig.LTy} → LTyR I Γ k → Prop
  | _, .top => True
  | _, .prod X Y => Entries X ∧ Entries Y
  | _, .arr _ P _ => Encodable P

/-! ## Readable storage for several words -/

/-- One address and old word per column, identified by stable observations.
The vector of new words determines the whole argument. -/
structure Columns (N : Type) [DecidableEq N] [Infinite N] (Γ : Ctx sig) (A : sig.Ty) (n : ℕ) where
  guide : Fin n → Assn (model N) (Operand :: Γ)
  read : ∀ i, Reads (guide i)
  word : Fin n → (model N).ty A → Val N
  perm : ∀ i (π : FinPerm N) x, word i (π • x) = π • word i x
  inj : ∀ x y, (∀ i, word i x = word i y) → x = y

/-- A common subheap identifies the slots and their old words. The
slots are distinct and lie outside that subheap, but within the input. -/
def Available {n : ℕ} (guide : Fin n → Assn I (Operand :: Γ)) (V : Assn I (A :: Γ)) : Prop :=
  ∀ γ x p, p ∈ V.sat (γ, x) → ∃ (r s : Heap N) (k : Fin n → N) (v : Fin n → Val N),
    Join r s p ∧ Function.Injective k ∧ ∀ i, r ∈ (guide i).sat (γ, (k i, v i)) ∧
      k i ∉ r.dom ∧ p.val (k i) = some (v i)

abbrev Columns.available {n : ℕ} (c : Columns N Γ A n) (V : Assn I (A :: Γ)) : Prop :=
  Available c.guide V

/-- A sufficient number of columns for an arbitrary input of this sort. -/
def width : sig.Ty → ℕ
  | .unit | .zero => 0
  | .base _ => 1
  | .prod A B => width A + width B
  | .sum A B => max (width A) (width B) + 1

/-- Choose a list independently at each entry. Require writable
encoding only on the minimal inputs remaining in `WitnessElimination.Table.core`. -/
def CoreEntries : {k : sig.LTy} → LTyR I (Y :: Γ) k → Prop
  | _, .top => True
  | _, .prod X Z => CoreEntries X ∧ CoreEntries Z
  | _, .arr _ P _ => ∃ es : List (Tm sig .pure Γ Y),
      Encodable (RecordBasis.basis (WitnessElimination.Table.core P es))

end SSA.BorrowedCell
