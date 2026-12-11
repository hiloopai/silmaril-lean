module

public import Silmaril.Logic.Lem.Library.Strings.Pattern.Terms
public import Silmaril.Logic.Lem.Pattern.Linker.Defs
import Silmaril.Proofs.Logic.Lem.Library.Strings.Pattern.Views

/-! # Certified pattern heads from scalar conversions and list constructors -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Strings.Patterns
open Core Pattern Datatype.Adapter Elaboration
open Scalar (char string)

variable {base : TypeModel} {F : Fragment} {M : @Model (Scalar.types base) F} {n : Nat}
  (k : Kit base M) (T : Coverage.Table (Scalar.types base))

section
variable {d : Nat} {Γ : Ctx n d} (δ : TyEnv n) (ρ : @Env n d (Scalar.types base) δ Γ)
  (s : Term F Γ string)

theorem Kit.empty_test :
    letI := Scalar.types base
    (k.isEmpty s).eval M δ ρ = true ↔ s.eval M δ ρ = k.empty.value M δ :=
  Proofs.empty_test k δ ρ s

theorem Kit.cons_test (y : UInt8 × List UInt8) :
    letI := Scalar.types base
    s.eval M δ ρ = k.make.value M δ y ↔
      (k.nonempty s).eval M δ ρ = true ∧ (k.split s).eval M δ ρ = y :=
  Proofs.cons_test k δ ρ s y

theorem Kit.empty_route (x : List UInt8) :
    letI := Scalar.types base
    letI := Coverage.observations (table T rfl)
    Cube.accepts [([], false)] (observe δ string x) → x = k.empty.value M δ :=
  Proofs.empty_route T k δ x

theorem Kit.cons_route (x : List UInt8) :
    letI := Scalar.types base
    letI := Coverage.observations (table T rfl)
    Cube.accepts [([], true)] (observe δ string x) →
    ∃ y : UInt8 × List UInt8, x = k.make.value M δ y ∧
      ∀ p, observe δ (.prod char string) y p = observe δ string x (false :: p) :=
  Proofs.cons_route T k δ x

end

theorem Kit.empty_eval (δ : TyEnv n) :
    letI := Scalar.types base
    k.empty.value M δ = ([] : List UInt8) := Proofs.empty_eval k δ

theorem Kit.make_eval (δ : TyEnv n) (p : UInt8 × List UInt8) :
    letI := Scalar.types base
    k.make.value M δ p = p.1 :: p.2 := Proofs.make_eval k δ p

def Kit.nil :
    letI := Scalar.types base
    letI := Coverage.observations (table T rfl)
    Constant M (string : Ty n) :=
  letI := Scalar.types base
  letI := Coverage.observations (table T rfl)
  { value := k.empty
    test := k.isEmpty
    law δ ρ s := k.empty_test δ ρ s
    route? := some ⟨[([], false)], [], fun δ x h =>
      ⟨x, ⟨k.empty_route T δ x h, rfl⟩, fun _ => rfl⟩⟩ }

def Kit.cons :
    letI := Scalar.types base
    letI := Coverage.observations (table T rfl)
    View M (.ctor (k.make (n := n))) :=
  letI := Scalar.types base
  letI := Coverage.observations (table T rfl)
  { test := k.nonempty
    select := k.split
    law δ ρ s y := k.cons_test δ ρ s y
    route? := some ⟨[([], true)], [false], fun δ x h => k.cons_route T δ x h⟩ }

def Kit.head (cons : Bool) :
    letI := Scalar.types base
    letI := Coverage.observations (table T rfl)
    Head M n :=
  letI := Scalar.types base
  letI := Coverage.observations (table T rfl)
  { arity := if cons then 2 else 0
    instantiate a := if h : string = a then some (h ▸
      if cons then .applied 1 (.prod char string) k.make (k.cons T) else .constant (k.nil T))
      else none }

/-- Work in the final frame without giving arbitrary symbols primitive meanings. -/
def headAt {f : Frame} (s : Linker.ImportAt f (Scalar.model base))
    (lists : @Includes f.types _ _ f.runtime (@Core.Lists.model f.types))
    (t : Coverage.Table f.types)
    (r : @Resolver f.types (Coverage.observations (table t s.types)) _ f.runtime n)
    (cons : Bool) : @Head f.types (Coverage.observations (table t s.types)) _ f.runtime n := by
  obtain ⟨h, inc⟩ := s
  cases f; cases h
  letI := Scalar.types base
  letI := Coverage.observations (table t rfl)
  exact (Kit.mk inc lists r.data r.primitives).head t cons

end Silmaril.Logic.Lem.Library.Strings.Patterns
