module

public import Silmaril.SSA.RVSDG.MLIR.Graph.Feedback.StraightLine.Defs
public import Silmaril.SSA.IndexedKrishnaswami.Operations
public import Silmaril.SSA.Krishnaswami.Iter.Sem.Thms
public import Silmaril.SSA.Krishnaswami.Model.Rel.Thms

/-!
# Ordered MLIR as state-passing λ_iter

A new translation into Neel Krishnaswami's intrinsic calculus. The source
is the public grouped-wire MLIR syntax used by MemRef. Each primitive may
fail *after* updating the state. A choice runs one isolated body.
-/

@[expose] public section

namespace Silmaril.MLIRSSA.Ordered

open CategoryTheory
open Silmaril.SSA.RVSDG (Dialect Locals Tuple)
open Silmaril.SSA.RVSDG.OrderedRuntime.Structured (Values)
open Silmaril.SSA.RVSDG.MLIR.Graph.Feedback (Code Operands PortSort)

abbrev Row (V : Type) := List (PortSort V)
abbrev Scope (V : Type) := List (Row V)

variable {V : Type} {D : Dialect.{0,0} V PUnit} {g : Scope V} {a b : Row V}

/-- Finite control without feedback. All arms must admit translation. -/
def Acyclic : {g : Scope V} → {b : Row V} → Code D g b → Prop
  | _, _, .yield _ => True
  | _, _, .prim _ _ k => Acyclic k
  | _, _, .choose _ arms k => (∀ i, Acyclic (arms i)) ∧ Acyclic k
  | _, _, .feedback .. => False

abbrev Block (D : Dialect.{0,0} V PUnit) (g : Scope V) (b : Row V) :=
  {c : Code D g b // Acyclic c}

/-- State may include an event trace. Faults carry both a diagnostic and the
state at the fault, with no rollback and no continuation. -/
structure Model (D : Dialect.{0,0} V PUnit) where
  value : V → Type
  State : Type
  Fault : Type
  step {a b : Row V} : D a b → Tuple (Values value) a → EStateM Fault State (Tuple (Values value) b)

abbrev Env (M : Model D) := Locals (Values M.value)
abbrev Data (M : Model D) := Tuple (Values M.value)

/-- Extend the ordered straight-line runner to nested, isolated switches. -/
def execute (M : Model D) :
    {g : Scope V} → {b : Row V} → (c : Code D g b) → Acyclic c →
    Env M g → EStateM M.Fault M.State (Data M b)
  | _, _, .yield w, _, env => pure (w.read .nil env)
  | _, _, .prim f w k, h, env => do
      let r ← M.step f (w.read .nil env)
      execute M k h (env.snoc r)
  | _, _, .choose w arms k, h, env => do
      let .cons i x := w.read .nil env
      let r ← execute M (arms i.down) (h.1 i.down) (x, .unit)
      execute M k h.2 (env.snoc r)
  | _, _, .feedback .., h, _ => False.elim h

def run (M : Model D) (c : Block D g b) := execute M c.val c.property

/-- Base sorts hide only data layout. State and the fault tag remain
visible in the generated products and coproducts. -/
inductive AtomSort (V : Type) where
  | locals (g : Scope V)
  | row (a : Row V)
  | state
  | fault

abbrev frame (g : Scope V) : SSA.Ty (AtomSort V) := .prod (.base (.locals g)) (.base .state)
abbrev packet (a : Row V) : SSA.Ty (AtomSort V) := .prod (.base (.row a)) (.base .state)
abbrev outcome (a : Row V) : SSA.Ty (AtomSort V) :=
  .sum (.prod (.base .fault) (.base .state)) (packet a)

/-- Structural wiring and one symbol per primitive. No block or body
is interpreted by a primitive. -/
inductive Prim (D : Dialect.{0,0} V PUnit) where
  | read {g : Scope V} {a : Row V} (w : Operands g a)
  | step {a b : Row V} (op : D a b)
  | resume (g : Scope V) (a : Row V)
  | select {g : Scope V} {a : Row V} {n : Nat} (w : Operands g (.control n :: a))

def Prim.src : Prim D → SSA.Ty (AtomSort V)
  | .read (g := g) _ | .select (g := g) _ => frame g
  | .step (a := a) _ => packet a
  | .resume g a => .prod (frame g) (packet a)

def Prim.trg : Prim D → SSA.Ty (AtomSort V)
  | .read (a := a) _ => packet a
  | .step (b := b) _ => outcome b
  | .resume g a => frame (g ++ [a])
  | .select (a := a) (n := n) _ => SSA.Indexed.sum.fold (fun _ : Fin n => frame [a])

def sig (D : Dialect.{0,0} V PUnit) : SSA.Sig :=
  ⟨AtomSort V, Prim D, Empty, Prim.src, Prim.trg, Empty.elim, Empty.elim⟩

def carrier (M : Model D) : AtomSort V → Type
  | .locals g => Env M g
  | .row a => Data M a
  | .state => M.State
  | .fault => M.Fault

/-- Both outcomes are ordinary tagged values at the target. -/
def encode {ε σ α : Type} : EStateM.Result ε σ α → (ε × σ) ⊕ (α × σ)
  | .error e s => .inl (e, s)
  | .ok x s => .inr (x, s)

def action (M : Model D) : (p : Prim D) → p.src.interp (carrier M) → p.trg.interp (carrier M)
  | .read w, (env, s) => (w.read .nil env, s)
  | .step op, (x, s) => encode (M.step op x s)
  | .resume _ _, ((env, _), (r, s)) => (env.snoc r, s)
  | .select (a := a) w, (env, s) =>
      let .cons i x := w.read .nil env
      SSA.Indexed.sum.tag (P := SSA.Ty.interp (carrier M)) Sum.inl Sum.inr
        (fun _ => frame [a]) i.down ((x, .unit), s)

def interpretation (M : Model D) : SSA.Interp (sig D) SSA.TypeModel.rel where
  base := carrier M
  pop p := ↾(action M p)
  eop f := nomatch f

/-- The current frame is the newest variable. An ambient tail lets a
nested body retain this convention without capturing any enclosing names. -/
abbrev Program (D : Dialect.{0,0} V PUnit) (g : Scope V) (b : Row V) (Γ : SSA.Ctx (sig D) := []) :=
  SSA.Tm (sig D) .pure (frame g :: Γ) (outcome b)

def continueWith {Γ : SSA.Ctx (sig D)} (v : Program D g a Γ)
    (k : Program D (g ++ [a]) b (packet a :: frame g :: Γ)) : Program D g b Γ :=
  .case v (.inl (.var .z))
    (.let_ (.pop (S := sig D) (Prim.resume g a) (.pair (.var (.s .z)) (.var .z))) k)

/-- Generate strict bindings, fault propagation and finite case analysis.
The program is independent of the dialect's interpretation. -/
def compile : {g : Scope V} → {b : Row V} → (c : Code D g b) → Acyclic c →
    {Γ : SSA.Ctx (sig D)} → Program D g b Γ
  | _, _, .yield w, _, _ => .inr (.pop (S := sig D) (Prim.read w) (.var .z))
  | _, _, .prim f w k, h, _ =>
      continueWith (.pop (S := sig D) (Prim.step f) (.pop (S := sig D) (Prim.read w) (.var .z))) (compile k h)
  | _, _, .choose (params := a) w arms k, h, _ =>
      continueWith (SSA.Indexed.Iter.cases (fun _ => frame [a]) (.pop (S := sig D) (Prim.select w) (.var .z))
        (fun i => compile (arms i) (h.1 i))) (compile k h.2)
  | _, _, .feedback .., h, _ => False.elim h

def lower (c : Block D g b) : Program D g b := compile c.val c.property

end Silmaril.MLIRSSA.Ordered
