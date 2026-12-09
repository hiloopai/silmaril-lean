module

public import Silmaril.Semantics.Pomset.Defs
public import Mathlib.Data.Fin.VecNotation

/-!
# SPARC TSO: the completed axiomatic account

Kavanagh and Brookes, *A Denotational Semantics for SPARC TSO*
(arXiv:1711.00931v4, LMCS 15(2), 2019), §2. The paper completes the axiomatic TSO
specification of the SPARC v8 manual (Appendix K.2) with fork and join axioms and
states it over program-order pomsets.

* `Act Loc Val` is the paper's TSO action set `A_TSO`: global writes `x := v`,
  reads `x = v`, the skip action `δ`, and buffer writes `x̄ := v` (§3.3). The
  program-order actions `A_PO` are the labels satisfying `Act.IsPo`.
* `ProgramOrder P` is Def. 2.2: a pomset over `A_PO` with the finite height property.
* `TsoConsistent P T σ` is Def. 2.3: the strict order `T` on the events of `P`
  satisfies axioms O, V (a/b/c), L, S, F and J from the initial state `σ`.

Deviation, disclosed: the paper's global states `Σ_PO = Loc ⇀_fin V` are *finite*
partial functions. `σ` here is an arbitrary partial function `Loc → Option Val`.
Every finite state is such a function, and axiom Vc only evaluates `σ` at the
location being read, so nothing in the axioms depends on the finiteness of `σ`.
-/

@[expose] public section

namespace Silmaril.Semantics.SparcTso

universe u v w

/-- TSO action labels `A_TSO = A_w ∪ A_r ∪ {δ} ∪ A_b`. -/
inductive Act (Loc : Type v) (Val : Type w) where
  /-- Global write `x := v` (in `A_w`). -/
  | write (x : Loc) (v : Val)
  /-- Read `x = v` (in `A_r`). -/
  | read (x : Loc) (v : Val)
  /-- Skip `δ`. -/
  | skip
  /-- Buffer write `x̄ := v` (in `A_b`). -/
  | bufWrite (x : Loc) (v : Val)
  deriving DecidableEq

namespace Act

variable {Loc : Type v} {Val : Type w}

/-- Program-order actions `A_PO = A_w ∪ A_r ∪ {δ}`. -/
def IsPo : Act Loc Val → Prop
  | bufWrite _ _ => False
  | _ => True

/-- A global write to `x`. -/
def IsWriteTo (x : Loc) : Act Loc Val → Prop
  | write y _ => y = x
  | _ => False

/-- A global write. -/
def IsWrite : Act Loc Val → Prop
  | write _ _ => True
  | _ => False

/-- A read. -/
def IsRead : Act Loc Val → Prop
  | read _ _ => True
  | _ => False

instance [DecidableEq Loc] (x : Loc) : DecidablePred (IsWriteTo (Val := Val) x) := fun a => by
  cases a <;> unfold IsWriteTo <;> infer_instance

instance : DecidablePred (IsWrite (Loc := Loc) (Val := Val)) := fun a => by
  cases a <;> unfold IsWrite <;> infer_instance

instance : DecidablePred (IsRead (Loc := Loc) (Val := Val)) := fun a => by
  cases a <;> unfold IsRead <;> infer_instance

end Act

open Pomset

variable {Loc : Type v} {Val : Type w}

/-- Program orders (Def. 2.2): pomsets over `A_PO` with the finite height property. -/
structure ProgramOrder (P : Pomset.{u} (Act Loc Val)) : Prop where
  po : ∀ e, (P.label e).IsPo
  finiteHeight : P.FiniteHeight

section Axioms

variable (P : Pomset.{u} (Act Loc Val)) (T : P.E → P.E → Prop)

/-- Reflexive closure of the candidate order `<_T`. -/
def TLe (a b : P.E) : Prop := a = b ∨ T a b

/-- Axiom O (Ordering): `<_T` totally orders the global writes of `P`. -/
def AxO : Prop :=
  ∀ w w', (P.label w).IsWrite → (P.label w').IsWrite → w ≠ w' → T w w' ∨ T w' w

/-- Axiom Va: some write `(x := v')_w` is maximal under `<_T` amongst the writes to `x`
in `⌊r⌋_T`, every write to `x` in `⌊r⌋_P` lies in `⌊w⌋_T`, and `v = v'`. -/
def AxVa (r : P.E) (x : Loc) (v : Val) : Prop :=
  ∃ w, P.label w = .write x v ∧ TLe P T w r ∧
    (∀ w', (P.label w').IsWriteTo x → TLe P T w' r → ¬ T w w') ∧
    (∀ w', (P.label w').IsWriteTo x → P.le w' r → TLe P T w' w)

/-- Axiom Vb: some write `(x := v')_w` is maximal under `<_P` amongst the writes to `x`
in `⌊r⌋_P`, `r <_T w`, and `v = v'`. -/
def AxVb (r : P.E) (x : Loc) (v : Val) : Prop :=
  ∃ w, P.label w = .write x v ∧ P.le w r ∧
    (∀ w', (P.label w').IsWriteTo x → P.le w' r → ¬ P.lt w w') ∧ T r w

/-- Axiom Vc: no write to `x` lies in `⌊r⌋_T` or `⌊r⌋_P`, and `σ(x) = v`. -/
def AxVc (σ : Loc → Option Val) (r : P.E) (x : Loc) (v : Val) : Prop :=
  (∀ w, (P.label w).IsWriteTo x → ¬ TLe P T w r) ∧
    (∀ w, (P.label w).IsWriteTo x → ¬ P.le w r) ∧ σ x = some v

/-- Axiom V (Value). -/
def AxV (σ : Loc → Option Val) : Prop :=
  ∀ r x v, P.label r = .read x v → AxVa P T r x v ∨ AxVb P T r x v ∨ AxVc P T σ r x v

/-- Axiom L (LoadOp): `r <_P a` implies `r <_T a` for every read `r`. -/
def AxL : Prop := ∀ r a, (P.label r).IsRead → P.lt r a → T r a

/-- Axiom S (StoreStore): `w <_P w'` implies `w <_T w'` for global writes. -/
def AxS : Prop := ∀ w w', (P.label w).IsWrite → (P.label w').IsWrite → P.lt w w' → T w w'

/-- Axiom F (Fork). -/
def AxF : Prop :=
  ∀ a₁ a₂ a₃, P.lt a₁ a₂ → P.lt a₁ a₃ → P.Incomparable a₂ a₃ → T a₁ a₂ ∧ T a₁ a₃

/-- Axiom J (Join). -/
def AxJ : Prop :=
  ∀ a₁ a₂ a₃, P.lt a₁ a₃ → P.lt a₂ a₃ → P.Incomparable a₁ a₂ → T a₁ a₃ ∧ T a₂ a₃

/-- Def. 2.3: the strict partial order `<_T` on the events of `P` is TSO-consistent
with `P` from the initial state `σ`. -/
structure TsoConsistent (σ : Loc → Option Val) : Prop where
  irrefl : ∀ a, ¬ T a a
  trans : ∀ {a b c}, T a b → T b c → T a c
  ordering : AxO P T
  value : AxV P T σ
  loadOp : AxL P T
  storeStore : AxS P T
  fork : AxF P T
  join : AxJ P T

/-- `<_T` is TSO-consistent with `P` from some initial state. -/
def TsoConsistentSome : Prop := ∃ σ, TsoConsistent P T σ

/-- The pomset `T = (P, <_T, Φ_P)` determined by a TSO-consistent order. -/
def TsoConsistent.toPomset {T : P.E → P.E → Prop} {σ : Loc → Option Val}
    (h : TsoConsistent P T σ) : Pomset.{u} (Act Loc Val) where
  E := P.E
  lt := T
  lt_irrefl := h.irrefl
  lt_trans := h.trans
  label := P.label

end Axioms

/-! ## The example of §2.2 -/

namespace Example22

/-- Events `0 : x:=2`, `1 : x=2`, `2 : x:=3`, `3 : x=3` with `0 < 1` and `2 < 3`.
The single location is `()`. -/
abbrev pomset : Pomset.{0} (Act Unit ℕ) where
  E := Fin 4
  lt a b := (a.val = 0 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3)
  lt_irrefl a := by omega
  lt_trans := by omega
  label := ![.write () 2, .read () 2, .write () 3, .read () 3]

/-- Ranks (positions) of `x=2 < x:=2 < x=3 < x:=3`. -/
abbrev rankTso : Fin 4 → ℕ := ![1, 0, 3, 2]

/-- Ranks (positions) of the linearisation `x:=2 < x:=3 < x=3 < x=2`. -/
abbrev rankLin : Fin 4 → ℕ := ![0, 3, 1, 2]

end Example22

end Silmaril.Semantics.SparcTso
