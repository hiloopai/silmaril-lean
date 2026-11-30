module

public import Silmaril.Logic.AnalyticalHierarchy.Thms
public import Silmaril.Logic.ArithmeticToSecondOrder.Syntax
public import Silmaril.Logic.SecondOrderArithmetic.Henkin
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic

@[expose] public section

/-! Compilation to the named formula language of second-order arithmetic. -/

namespace Silmaril.Logic.AnalyticalHierarchy.SecondOrder

open Arithmetic.Hierarchy (Quantifier)
open ArithmeticToSecondOrder (disjunction falsum term)
open SecondOrderArithmetic (Formula fullStandard)

variable {n s level : ℕ} {q : Quantifier}

/-- Names for the slots of one sort. Every live name is below the next binder name.
The two sorts have independent supplies because the target tags its variable names. -/
structure Names (size : ℕ) where
  name : Fin size → ℕ
  next : ℕ
  below : ∀ i, name i < next

namespace Names

/-- Preserve the supplied parameter names and start allocation above their maximum. -/
def ofSlots (names : Fin n → ℕ) : Names n where
  name := names
  next := Finset.univ.sup names + 1
  below i := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))

/-- Number binders add their slot at zero. -/
def push (ns : Names n) : Names (n + 1) where
  name := Fin.cases ns.next ns.name
  next := ns.next + 1
  below i := Fin.cases (Nat.lt_succ_self _) (fun j => Nat.lt_succ_of_lt (ns.below j)) i

/-- Set binders append their slot after the visible set slots. -/
def snoc (ns : Names s) : Names (s + 1) where
  name := Fin.addCases ns.name (fun _ => ns.next)
  next := ns.next + 1
  below i := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.addCases_left] using Nat.lt_succ_of_lt (ns.below j)
    · simpa only [Fin.addCases_right] using Nat.lt_succ_self ns.next

end Names

/-- Pull a native environment back to the scoped number slots. -/
def numbers (ns : Names n) (ρ : fullStandard.Env ℕ) : Arithmetic.Assignment n :=
  fun i => ρ (.inl (ns.name i))

/-- Pull a native full-standard environment back to the scoped set slots. -/
def sets (ss : Names s) (ρ : fullStandard.Env ℕ) : SetAssignment s :=
  fun i => (ρ (.inr (ss.name i))).val

/-- A sorted name is among the given parameter slots. -/
def IsParameter (ns : Names n) (ss : Names s) : ℕ ⊕ ℕ → Prop
  | .inl x => ∃ i, ns.name i = x
  | .inr X => ∃ i, ss.name i = X

/-- Compile a matrix using the supplied sorted name scopes. -/
def matrix : {n : ℕ} → Names n → Names s → Matrix n s → Formula ℕ
  | _, _, _, .bot => falsum
  | _, ns, _, .equal u v => .equal (term (fun i => .var (ns.name i)) u)
      (term (fun i => .var (ns.name i)) v)
  | _, ns, ss, .member u i => .member (term (fun j => .var (ns.name j)) u) (ss.name i)
  | _, ns, ss, .imp p r => .imp (matrix ns ss p) (matrix ns ss r)
  | _, ns, ss, .conj p r => .conj (matrix ns ss p) (matrix ns ss r)
  | _, ns, ss, .disj p r => disjunction (matrix ns ss p) (matrix ns ss r)
  | _, ns, ss, .all p => .all ns.next (matrix ns.push ss p)
  | _, ns, ss, .ex p => .ex ns.next (matrix ns.push ss p)

def bindSet : Quantifier → ℕ → Formula ℕ → Formula ℕ
  | .ex => .setEx
  | .all => .setAll

/-- Introduce a block in slot order, with each successive set binder further inside. -/
def bindBlock (q : Quantifier) : (width : ℕ) → Names s →
    (Names (s + width) → Formula ℕ) → Formula ℕ
  | 0, ss, body => body ss
  | width + 1, ss, body => bindBlock q width ss (fun inner =>
      bindSet q inner.next (body inner.snoc))

/-- Compile the alternating set prefix and its arithmetical matrix. -/
def prenex (ns : Names n) : {q : Quantifier} → {level s : ℕ} →
    Names s → Prenex q level n s → Formula ℕ
  | _, _, _, ss, .matrix p => matrix ns ss p
  | q, _, _, ss, .block width p =>
      bindBlock q (width + 1) ss (fun inner => prenex ns inner p)

/-- Compile a closed matrix to native named syntax. -/
def matrixClosed (p : Matrix 0 0) : Formula ℕ :=
  matrix (Names.ofSlots Fin.elim0) (Names.ofSlots Fin.elim0) p

/-- Compile a closed prenex presentation to native named syntax. -/
def prenexClosed (p : Prenex q level 0 0) : Formula ℕ :=
  prenex (Names.ofSlots Fin.elim0) (Names.ofSlots Fin.elim0) p

end Silmaril.Logic.AnalyticalHierarchy.SecondOrder
