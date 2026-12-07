module

public import Silmaril.Computability.BusyBeaver.Uniform.Defs
public import Silmaril.Logic.SetTheory.Trace.Graph.Defs

@[expose] public section

/-!
# A native membership sentence for blank-start halting of a `TableCode`

Configurations `(q, L, a, R)` are encoded in `ZFSet` as the nested Kuratowski pairs
`(q, (L, (a, R)))`, with numerals for naturals and stacks `s₀ :: s₁ :: …` as `(s₀, (s₁, … ∅))`.

For a table `p`, `stepFormula p c d` is a finite disjunction with one clause for each in-range
pair `(q, a)` at which `p.entry q a` is defined. Each clause matches the current configuration
against the numerals `q` and `a`. It then writes the mod-normalized symbol, moves the target
state, and either destructures the stack the head moves onto or detects `∅` there and reads the
blank symbol `0`. The formula is built symbolically from `p` and never evaluates a run.

`haltingSentence p` is the closed `graphTrace` sentence starting at the encoded blank
configuration, stepping by `stepFormula p`, and ending in a configuration with no successor.
-/

namespace Silmaril.Computability.BusyBeaver.ZFC.Native

open Silmaril.Logic.SetTheory.Inductive
open Silmaril.Logic.SetTheory.Inductive.Coding

universe u

/-! ## Encodings -/

/-- Encode a stack nearest-first as nested pairs ending in `∅`. -/
def encList : List Nat → ZFSet.{u}
  | [] => ∅
  | a :: l => ZFSet.pair (Silmaril.Logic.SetTheory.numeral a) (encList l)

/-- Encode a configuration `(q, L, a, R)` as `(q, (L, (a, R)))`. -/
def encCfg (c : TableCode.Cfg) : ZFSet.{u} :=
  ZFSet.pair (Silmaril.Logic.SetTheory.numeral c.1)
    (ZFSet.pair (encList c.2.1) (ZFSet.pair (Silmaril.Logic.SetTheory.numeral c.2.2.1)
      (encList c.2.2.2)))

/-! ## Formulas -/

/-- `x` is the numeral `k`. -/
def isNumeralAt {n : Nat} : Nat → Fin n → Formula n
  | 0, x => isEmptyAt x
  | k + 1, x => .ex (.conj (isNumeralAt k 0) (isSuccAt x.succ 0))

/-- `x = (q, (l, (a, r)))`. -/
def isCfgAt {n : Nat} (x q l a r : Fin n) : Formula n :=
  .ex (.conj (isPairAt 0 a.succ r.succ)
    (.ex (.conj (isPairAt 0 l.succ.succ (Fin.succ 0)) (isPairAt x.succ.succ q.succ.succ 0))))

/-- `x = (numeral k, (l, (a, r)))`. -/
def isCfgQAt {n : Nat} (k : Nat) (x l a r : Fin n) : Formula n :=
  .ex (.conj (isNumeralAt k 0) (isCfgAt x.succ 0 l.succ a.succ r.succ))

/-- `x = (numeral q, (l, (numeral a, r)))`. -/
def isCfgQAAt {n : Nat} (q a : Nat) (x l r : Fin n) : Formula n :=
  .ex (.conj (isNumeralAt a 0) (isCfgQAt q x.succ l.succ 0 r.succ))

/-- `y = (numeral w, l)`: push `w` onto the stack `l`. -/
def isPushAt {n : Nat} (w : Nat) (y l : Fin n) : Formula n :=
  .ex (.conj (isNumeralAt w 0) (isPairAt y.succ 0 l.succ))

/-- From the stacks `L`, `R` of the current configuration, write `w`, move right into state `t`,
and require that `d` be the resulting configuration. -/
def rightNext {n : Nat} (t w : Nat) (d L R : Fin n) : Formula n :=
  .disj
    (.ex (.ex (.conj (isPairAt R.succ.succ (Fin.succ 0) 0)
      (.ex (.conj (isPushAt w 0 L.succ.succ.succ)
        (isCfgQAt t d.succ.succ.succ 0 (Fin.succ (Fin.succ 0)) (Fin.succ 0)))))))
    (.conj (isEmptyAt R)
      (.ex (.conj (isPushAt w 0 L.succ)
        (.ex (.conj (isNumeralAt 0 0) (isCfgQAt t d.succ.succ (Fin.succ 0) 0 R.succ.succ))))))

/-- The same for a move to the left. -/
def leftNext {n : Nat} (t w : Nat) (d L R : Fin n) : Formula n :=
  .disj
    (.ex (.ex (.conj (isPairAt L.succ.succ (Fin.succ 0) 0)
      (.ex (.conj (isPushAt w 0 R.succ.succ.succ)
        (isCfgQAt t d.succ.succ.succ (Fin.succ 0) (Fin.succ (Fin.succ 0)) 0))))))
    (.conj (isEmptyAt L)
      (.ex (.conj (isPushAt w 0 R.succ)
        (.ex (.conj (isNumeralAt 0 0) (isCfgQAt t d.succ.succ L.succ.succ 0 (Fin.succ 0)))))))

/-- One instruction `i` of `p`, read at state `q` and symbol `a`, relates `c` to `d`. -/
def instrAt {n : Nat} (p : TableCode) (q a : Nat) (i : InstructionCode) (c d : Fin n) :
    Formula n :=
  .ex (.ex (.conj (isCfgQAAt q a c.succ.succ (Fin.succ 0) 0)
    (cond i.2.1
      (rightNext (i.2.2 % (p.1 + 1)) (i.1 % (p.2.1 + 1)) d.succ.succ (Fin.succ 0) 0)
      (leftNext (i.2.2 % (p.1 + 1)) (i.1 % (p.2.1 + 1)) d.succ.succ (Fin.succ 0) 0))))

/-- The clause for the table entry at `(q, a)`, or falsehood when it is undefined. -/
def entryAt {n : Nat} (p : TableCode) (q a : Nat) (c d : Fin n) : Formula n :=
  match p.entry q a with
  | none => .bot
  | some i => instrAt p q a i c d

/-- A finite disjunction. -/
def bigOr {n : Nat} : List (Formula n) → Formula n
  | [] => .bot
  | φ :: φs => .disj φ (bigOr φs)

/-- The step relation of `p` between configurations `c` and `d`. -/
def stepFormula {n : Nat} (p : TableCode) (c d : Fin n) : Formula n :=
  bigOr ((List.range (p.1 + 1)).flatMap fun q =>
    (List.range (p.2.1 + 1)).map fun a => entryAt p q a c d)

/-- `x` is the encoded blank start configuration `(0, ([], (0, [])))`. -/
def initFormula : Formula 1 := .ex (.conj (isEmptyAt 0) (isCfgAt (Fin.succ 0) 0 0 0 0))

/-- The configuration at index `0` has no successor under `p`. -/
def blockedFormula (p : TableCode) : Formula 1 := .neg (.ex (stepFormula p (Fin.succ 0) 0))

/-- The closed native sentence: a finite run of `p` from the blank start reaches a blocked
configuration. -/
def haltingSentence (p : TableCode) : Sentence :=
  Trace.Graph.graphTrace initFormula (stepFormula p (Fin.succ 0) 0) (blockedFormula p)

/-! ## Invariant -/

/-- Every state and symbol of a configuration is within the dimensions of `p`. -/
def Valid (p : TableCode) (c : TableCode.Cfg) : Prop :=
  c.1 ≤ p.1 ∧ c.2.2.1 ≤ p.2.1 ∧ (∀ s ∈ c.2.1, s ≤ p.2.1) ∧ ∀ s ∈ c.2.2.2, s ≤ p.2.1

end Silmaril.Computability.BusyBeaver.ZFC.Native
