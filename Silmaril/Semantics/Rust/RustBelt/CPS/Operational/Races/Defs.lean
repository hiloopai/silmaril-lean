module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Defs

/-!
# POPL 2018 λRust contextual data races

Port of [frozen `races.v` lines 7–72](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/races.v#L7-72)
at revision `eec05e0aa61e2e8346ab380d0930bbaca4cc1a31`
(file SHA-256 `8758493bf9485baf75163e6fcbbc39f41dff2052fd85882822b0e024a3e7fd66`).
-/

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS

open Operational (Access LitNe Location LockState NonracingAccesses)
open Iris.ProgramLogic

/-- Read, write and free are poised independently of their heap guards.
CAS may be poised for both a read and a write on the same heap. -/
inductive NextAccessHead : Expr → Heap → Access → Location → Prop where
  | read {o l heap} :
      NextAccessHead (.read o (.lit (.loc l))) heap (.read, o) l
  | write {o l e v heap} :
      e.toValue = some v → NextAccessHead (.write o (.lit (.loc l)) e) heap (.write, o) l
  | casFail {l lock e₁ e₂ expected replacement old heap} :
      e₁.toValue = some (.lit expected) → e₂.toValue = some (.lit replacement) →
      heap l = some ⟨lock, .lit old⟩ → LitNe expected old →
      NextAccessHead (.cas (.lit (.loc l)) e₁ e₂) heap (.read, .sc) l
  | casSuc {l lock e₁ e₂ expected replacement old heap} :
      e₁.toValue = some (.lit expected) → e₂.toValue = some (.lit replacement) →
      heap l = some ⟨lock, .lit old⟩ → LitEq heap expected old →
      NextAccessHead (.cas (.lit (.loc l)) e₁ e₂) heap (.write, .sc) l
  | free {size base i heap} :
      0 ≤ i → i < size →
      NextAccessHead (.free (.lit (.int size)) (.lit (.loc base))) heap (.free, .na2) (base.shift i)

def NextAccessThread (thread : Expr) (heap : Heap) (a : Access) (l : Location) : Prop :=
  ∃ (context : Context) (e : Expr), NextAccessHead e heap a l ∧ thread = context.fill e

/-- Two distinct positions in the pool are poised to access the same location. -/
def NextAccesses (threads : List Expr) (heap : Heap) (a b : Access) (l : Location) : Prop :=
  ∃ before e₁ between e₂ after,
    threads = before ++ e₁ :: (between ++ e₂ :: after) ∧
    NextAccessThread e₁ heap a l ∧ NextAccessThread e₂ heap b l

/-- Two poised accesses to the same location must both be SC or both be reads. -/
def NonracingThreadpool (threads : List Expr) (heap : Heap) : Prop :=
  ∀ l a b, NextAccesses threads heap a b l → NonracingAccesses a b

def HeadReducible (e : Expr) (heap : Heap) : Prop :=
  ∃ result next children, HeadStep e heap result next children

/-- Excludes the explicit fault even when the same head can also take a different step. -/
def HeadReducesWithoutFault (e : Expr) (heap : Heap) : Prop :=
  ∀ result next children, HeadStep e heap result next children → result ≠ Expr.stuck

/-- The cell lock required by a poised access that can step without fault.
Whole-block validity for free still comes from `HeadStep.free`. -/
def AccessAllowsLock : Access → LockState → Prop
  | (.read, .sc), .rst _ | (.read, .na1), .rst _ => True
  | (.read, .na2), .rst n => 0 < n
  | (.write, .sc), .rst n | (.write, .na1), .rst n => n = 0
  | (.write, .na2), .wst | (.free, _), _ => True
  | _, _ => False

abbrev Config := List Expr × Heap

/-- Finite schedules of the existing Iris language instance for CPS. -/
abbrev Reaches : Config → Config → Prop :=
  FromMathlib.Relation.ReflTransGen Language.ErasedStep

/-- At every finitely reachable configuration every thread is a value or can step. -/
def Safe (initial : Config) : Prop :=
  ∀ reached, Reaches initial reached → ∀ e ∈ reached.1, PrimStep.NotStuck (e, reached.2)

end Silmaril.Semantics.Rust.RustBelt.CPS
