module

/-! Typed operations for algebraic CFG simulation. Types are fixed Lean
carriers. Pure expression trees cannot read the world or emit events. -/

@[expose] public section
namespace Silmaril.SSA.AlgebraicSimulation

/-- A name is available only at its declared, ordered list of input types
and result type. The empty list describes a constant. -/
abbrev Symbols := List Type → Type → Type

def Args : List Type → Type
  | [] => Unit
  | t :: ts => t × Args ts

abbrev Rename (P Q : Symbols) := ∀ {ts t}, P ts t → Q ts t

abbrev Pure (P : Symbols) := ∀ {ts t}, P ts t → Args ts → t

/-- An ordered operation receives the current world and returns a value,
a new world and a finite batch of observable events. -/
abbrev Ordered (F : Symbols) (W E : Type) :=
  ∀ {ts t}, F ts t → Args ts → W → t × W × List E

variable {P Q F G : Symbols} {X Y W E : Type}

/-- Fixed total wiring (including projections and literals), products and
applications of uninterpreted pure symbols. -/
inductive Term (P : Symbols) (X : Type) : Type → Type 1
  | wire {Y : Type} : (X → Y) → Term P X Y
  | pair {Y Z : Type} : Term P X Y → Term P X Z → Term P X (Y × Z)
  | app {ts : List Type} {t : Type} : P ts t → Term P X (Args ts) → Term P X t

def Term.eval {Y : Type} (p : Pure P) : Term P X Y → X → Y
  | .wire f, x => f x
  | .pair a b, x => (a.eval p x, b.eval p x)
  | .app op a, x => p op (a.eval p x)

def Term.map {Y : Type} (f : Rename P Q) : Term P X Y → Term Q X Y
  | .wire h => .wire h
  | .pair a b => .pair (a.map f) (b.map f)
  | .app op a => .app (f op) (a.map f)

/-- An explicit conditional equation with both endpoints in the same context. -/
structure Equation (P : Symbols) where
  Input : Type
  Result : Type
  guard : Input → Prop
  lhs : Term P Input Result
  rhs : Term P Input Result

def Equation.holds (e : Equation P) (p : Pure P) : Prop :=
  ∀ x, e.guard x → e.lhs.eval p x = e.rhs.eval p x

def Equation.map (f : Rename P Q) (e : Equation P) : Equation Q :=
  ⟨e.Input, e.Result, e.guard, e.lhs.map f, e.rhs.map f⟩

structure Signature where
  pure : Symbols
  ordered : Symbols
  laws : Equation pure → Prop

/-- Every declared pure equation must also be declared after translation.
The two maps preserve arity, all types and operation class by construction. -/
structure SigMap (S T : Signature) where
  pure : Rename S.pure T.pure
  ordered : Rename S.ordered T.ordered
  preserves : ∀ e, S.laws e → T.laws (e.map pure)

structure Model (S : Signature) (W E : Type) where
  pure : Pure S.pure
  ordered : Ordered S.ordered W E
  lawful : ∀ e, S.laws e → e.holds pure

/-- A terminating block body. Continuations bind typed results and can
choose a successor from those results. Loops go through CFG edges. -/
inductive Code (P F : Symbols) (X : Type) : Type 1
  | done : X → Code P F X
  | compute {A B : Type} : Term P A B → A → (B → Code P F X) → Code P F X
  | effect {ts : List Type} {t : Type} : F ts t → Args ts → (t → Code P F X) → Code P F X

def Code.map (p : Rename P Q) (f : Rename F G) : Code P F X → Code Q G X
  | .done x => .done x
  | .compute e a k => .compute (e.map p) a fun b => (k b).map p f
  | .effect op a k => .effect (f op) a fun b => (k b).map p f

/-- Execute in program order. Even an ignored result leaves the new
world and the emitted trace in the continuation. -/
def Code.eval (p : Pure P) (f : Ordered F W E) : Code P F X → W → X × W × List E
  | .done x, w => (x, w, [])
  | .compute e a k, w => (k (e.eval p a)).eval p f w
  | .effect op a k, w =>
    let (b, w', es) := f op a w
    let (x, w'', rest) := (k b).eval p f w'
    (x, w'', es ++ rest)

end Silmaril.SSA.AlgebraicSimulation
