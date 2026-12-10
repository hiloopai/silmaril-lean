module

public import Silmaril.Semantics.NondeterministicTrace.Interpretation.Defs
import Silmaril.Proofs.Semantics.NondeterministicTrace.Interpretation.Base

/-! # Finite paths and least solutions for concrete monads and their transformers -/

@[expose] public section
namespace Silmaril.Semantics.NondeterministicTrace.TraceView

open Silmaril.Elgot
universe u

variable {M N : Type u → Type u} {W A B : Type u} [Iterate M] [Monoid W]
  (E : TraceView M W)

theorem paths_eq_read (f : A → M (B ⊕ A)) (a : A) :
    E.paths f a = E.read (iter f a) := by
  funext s
  rw [E.read_iter]
  exact Set.ext fun ⟨b, w⟩ => (Finite.mem_iter _ _ b w).symm

theorem least_eq_read (f : A → M (B ⊕ A)) (a : A) :
    E.least f a = E.read (iter f a) := by
  funext s
  rw [E.read_iter]
  exact (congrFun (Finite.iter_eq_lfp (E.transitions f)) (E.init a s)).symm

/-- All nondeterministic returned values and ordered monoidal logs. -/
def finite (W : Type u) [Monoid W] : TraceView (Finite W) W where
  Input := PUnit
  Config := id
  Result := id
  init a _ := a
  pc := id
  pc_init _ _ := rfl
  read p _ := p.outcomes
  faithful := fun eq => Finite.outcomes_injective (congrFun eq .unit)
  edge p _ := p
  read_iter _ _ _ := rfl

/-- Partial computations have trivial logs and at most one outcome. -/
def part : TraceView Part PUnit.{u + 1} where
  Input := PUnit
  Config := id
  Result := id
  init a _ := a
  pc := id
  pc_init _ _ := rfl
  read p _ := (ofPart p).outcomes
  faithful := fun eq => Part.ext fun b => Set.ext_iff.mp (congrFun eq .unit) (b, .unit)
  edge p _ := ofPart p
  read_iter f a _ := by exact Proofs.part_iter f a

/-- Powerset nondeterminism observes exactly the possible returns. -/
def sets : TraceView SetM PUnit.{u + 1} where
  Input := PUnit
  Config := id
  Result := id
  init a _ := a
  pc := id
  pc_init _ _ := rfl
  read p _ := (ofSet p).outcomes
  faithful := fun eq => Nondet.ext fun b => Set.ext_iff.mp (congrFun eq .unit) (b, .unit)
  edge p _ := ofSet p
  read_iter f a _ := by exact Proofs.set_iter f a

variable [Monad M]

/-- Interpret a submonad by an iteration-preserving faithful embedding. -/
def restrict [Monad N] [Iterate N] (e : Embedding N M) : TraceView N W where
  Input := E.Input
  Config := E.Config
  Result := E.Result
  init := E.init
  pc := E.pc
  pc_init := E.pc_init
  read x := E.read (e.map x)
  faithful := fun h => e.injective (E.faithful h)
  edge x := E.edge (e.map x)
  read_iter f a s := by rw [e.map_iter, E.read_iter]

/-- Explicit exceptions terminate a path and remain observable. -/
def except (T : Type u) : TraceView (ExceptT T M) W where
  Input := E.Input
  Config := E.Config
  Result B := E.Result (Except T B)
  init := E.init
  pc := E.pc
  pc_init := E.pc_init
  read p := E.read p.run
  faithful := fun h => ExceptT.ext (E.faithful h)
  edge p := E.edge (p.run >>= pure ∘ Silmaril.Elgot.ExceptT.distribute)
  read_iter f a s := E.read_iter (Silmaril.Elgot.ExceptT.body f) a s

/-- External mutable state is threaded through every transition. Faithfulness
compares observations for *every* initial state. -/
def state (S : Type u) : TraceView (StateT S M) W where
  Input := S × E.Input
  Config A := E.Config (A × S)
  Result B := E.Result (B × S)
  init a s := E.init (a, s.1) s.2
  pc c := (E.pc c).1
  pc_init a s := congrArg Prod.fst (E.pc_init (a, s.1) s.2)
  read p s := E.read (p.run s.1) s.2
  faithful := fun h => StateT.ext fun s => E.faithful (funext fun t => congrFun h (s, t))
  edge p c := E.edge (p.run (E.pc c).2 >>= pure ∘ Silmaril.Elgot.StateT.distribute) c
  read_iter f a s := E.read_iter (Silmaril.Elgot.StateT.body f) (a, s.1) s.2

end Silmaril.Semantics.NondeterministicTrace.TraceView
