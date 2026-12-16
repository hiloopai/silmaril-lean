module

public import Silmaril.SSA.IndexedLambdaSSA.Nested.Defs
public import Silmaril.SSA.IndexedLambdaSSA.Nested.Graph

/-! # Stateful may-execution at arbitrary CFG depth -/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Nested

open Silmaril.Isotope Flat.Infinite
open LambdaSSA.Semantics (Env)

universe u v w
variable {Φ : Type u} {α A B : Type v} {σ : Type w} {b : Nat} {p : Profile}

/-- Independent possible outcomes. Success does not exclude a fault or
divergence on a different execution. A stuck computation can have none. -/
@[ext] structure Outcomes (σ : Type w) (A : Type v) where
  returns : σ → A → σ → Prop
  faults : σ → σ → Prop
  diverges : σ → Prop

namespace Outcomes

def ret (x : A) : Outcomes σ A :=
  ⟨fun s y t => x = y ∧ s = t, fun _ _ => False, fun _ => False⟩

def stuck : Outcomes σ A := ⟨fun _ _ _ => False, fun _ _ => False, fun _ => False⟩

def bind (a : Outcomes σ A) (k : A → Outcomes σ B) : Outcomes σ B where
  returns s y t := ∃ x m, a.returns s x m ∧ (k x).returns m y t
  faults s t := a.faults s t ∨ ∃ x m, a.returns s x m ∧ (k x).faults m t
  diverges s := a.diverges s ∨ ∃ x m, a.returns s x m ∧ (k x).diverges m

@[simp] theorem ret_bind (x : A) (f : A → Outcomes σ B) : (ret x).bind f = f x := by
  ext <;> simp [bind, ret, and_assoc]

variable (e : Outcomes σ (Jump α)) (rows : Fin b → Value α → Outcomes σ (Jump α))

/-- Evaluate the entry, or the block selected by the last transfer.
An invalid local index cannot activate any block. -/
def atPoint (s : σ) (P : Outcomes σ (Jump α) → σ → Prop) : Point α σ → Prop
  | .entry => P e s
  | .block i x t => ∃ h : i < b, P (rows ⟨i, h⟩ x) t

def next (s : σ) (x y : Point α σ) : Prop :=
  atPoint e rows s (fun a m => match y with
    | .entry => False
    | .block j v t => j < b ∧ a.returns m (j, v) t) x

/-- Exit labels skip the entire local frame. An infinite path consists
of completed internal transfers. A divergent activation may instead
have only a finite prefix in this frame. -/
def graph : Outcomes σ (Jump α) where
  returns s j t := ∃ x, Reach (next e rows s) x ∧
    atPoint e rows s (fun a m => a.returns m (b + j.1, j.2) t) x
  faults s t := ∃ x, Reach (next e rows s) x ∧ atPoint e rows s (fun a m => a.faults m t) x
  diverges s := (∃ path, IsPath (next e rows s) path) ∨
    (∃ x, Reach (next e rows s) x ∧ atPoint e rows s (fun a m => a.diverges m) x)

end Outcomes

variable (instr : Φ → Value α → σ → Value α → σ → Prop)
  (faults : Φ → Value α → σ → σ → Prop) (prim : Φ → Value α → σ → Prop)

/-- Use the native instruction, fault and divergence parameters directly. -/
def runs : Operations Φ α (Outcomes σ) where
  ret := Outcomes.ret
  thenDo := Outcomes.bind
  stuck := Outcomes.stuck
  call f x := ⟨instr f x, faults f x, prim f x⟩
  graph := Outcomes.graph

/-- Binary outcomes use Isotope's inductive evaluators and greatest fixed
point. Only this side of the comparison uses the native judgments. -/
def native (env : Env α) (r : LambdaSSA.Region Φ) : Outcomes σ (Jump α) where
  returns s j t := LambdaSSA.Semantics.Region.Eval instr env r s j.1 j.2 t
  faults := LambdaSSA.Semantics.Region.Fault instr faults env r
  diverges s := LambdaSSA.Semantics.External.Diverges instr prim (.region env r s)

def operand (env : Env α) (a : LambdaSSA.Tm Φ) : Outcomes σ (Value α) where
  returns := LambdaSSA.Semantics.Tm.Eval instr env a
  faults := LambdaSSA.Semantics.Tm.Fault instr faults env a
  diverges := LambdaSSA.Semantics.Tm.ExternalDiverges instr prim env a

end Silmaril.SSA.IndexedLambdaSSA.Nested
