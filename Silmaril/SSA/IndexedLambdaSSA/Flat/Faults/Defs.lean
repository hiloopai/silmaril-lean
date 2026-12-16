module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite.Outcomes
public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.Resumption.Thms

/-!
# Faults and request prefixes of a padded flat λSSA graph

New Silmaril observations for the calculus of **Jad Ghalayini and
Neel Krishnaswami**. The successful transition relation, primitive
faults and divergent calls are independent.
-/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Flat.Faults

open Silmaril.Isotope Flat.Infinite
open LambdaSSA.Semantics (Env extend)

universe u v w
variable {Φ : Type u} {α : Type v} {σ : Type w} {p : Profile} {b e n : Nat}
  (instr : Φ → Value α → σ → Value α → σ → Prop)
  (faults : Φ → Value α → σ → σ → Prop)

/-- A finite path through the written blocks and operands ends in a
primitive failure. Keep the state *after* the fault. -/
def Fails (env : Env α) (g : FiniteCFG p Φ b e n) (s t : σ) : Prop :=
  ReachesPrimitive instr (fun f a m => faults f a m t) env g s

/-- The native machine is poised to call this opcode. All earlier
responses succeeded. This request need not have any response. -/
def Requests (env : Env α) (r : LambdaSSA.Region Φ) (s : σ) (f : Φ) (a : Value α) (m : σ) : Prop :=
  ∃ k, LambdaSSA.Resumption.Run instr (LambdaSSA.Resumption.startRegion env r) s (.request f a k) m

/-- The corresponding invocation test on the written graph. -/
def Invokes (env : Env α) (g : FiniteCFG p Φ b e n) (s : σ) (f : Φ) (a : Value α) (m : σ) : Prop :=
  ReachesPrimitive instr (fun op arg t => op = f ∧ arg = a ∧ t = m) env g s

/-- No response, fault or divergent primitive behavior at this input.
This is a local observation at a fixed state. -/
def Blocked (prim : Φ → Value α → σ → Prop) (f : Φ) (a : Value α) (s : σ) : Prop :=
  (¬ ∃ v t, instr f a s v t) ∧ (¬ ∃ t, faults f a s t) ∧ ¬ prim f a s

/-- The precise internal transfers of a finite run, including its length.
Only positions through `k` are observed. -/
def Prefix (R : Point α σ → Point α σ → Prop) (path : Nat → Point α σ) (k : Nat) : Prop :=
  path 0 = .entry ∧ ∀ i, i < k → R (path i) (path (i + 1))

/-- A final successful jump from a specified point of the written graph. -/
def ExitAt (env : Env α) (g : FiniteCFG p Φ b e n) (s : σ)
    (i : Fin e) (v : Value α) (t : σ) : Point α σ → Prop
  | .entry => Flat.Step instr env g.entry s (i.natAdd b) v t
  | .block j a m => ∃ hj : j < b, Flat.Step instr (extend env a) (g.block ⟨j, hj⟩) m (i.natAdd b) v t

/-- Test the next body in an outer native CFG. Only original captures
and the last payload are in scope. Inner regions use native evaluation. -/
def At (env : Env α) (entry : LambdaSSA.Region Φ) (rows : Fin b → LambdaSSA.Region Φ)
    (s : σ) (P : Env α → LambdaSSA.Region Φ → σ → Prop) : Point α σ → Prop
  | .entry => P env entry s
  | .block i a t => ∃ hi : i < b, P (extend env a) (rows ⟨i, hi⟩) t

def Next (env : Env α) (entry : LambdaSSA.Region Φ) (rows : Fin b → LambdaSSA.Region Φ)
    (s : σ) (x y : Point α σ) : Prop :=
  At env entry rows s (fun env' body m => match y with
    | .entry => False
    | .block j a t => j < b ∧ LambdaSSA.Semantics.Region.Eval instr env' body m j a t) x

def FaultAt (env : Env α) (entry : LambdaSSA.Region Φ) (rows : Fin b → LambdaSSA.Region Φ)
    (s t : σ) : Point α σ → Prop :=
  At env entry rows s (fun env' body m => LambdaSSA.Semantics.Region.Fault instr faults env' body m t)

end Silmaril.SSA.IndexedLambdaSSA.Flat.Faults
