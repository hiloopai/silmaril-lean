module

public import Silmaril.Logic.Lem.Recursion.Examples.Machine.Exports
public import Silmaril.Logic.Lem.Library.Structural.Source.Thms
public import Silmaril.Logic.Lem.Library.Collections.Sets.Iteration.Core.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers

/-! # Independent observations at the PPC functions' declared types -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Examples.Machine
open Core Library.Structural
open scoped Shallow
set_option maxRecDepth 60000
noncomputable section

variable (isa : Bool)

def family := ((prepared isa).val.groups.families.find? (fun f => f.schema.header.names == ["maybe"])).get
  (by cases isa <;> lem_rfl)
def prior := (family isa).schema.header.old
theorem header_eq : (family isa).schema.header = Maybe.header (prior isa) := by cases isa <;> lem_rfl

def allocated := header_eq isa ▸ (family isa).schema.group
theorem profile : allocated isa = Maybe.group (prior isa) :=
  Library.Structural.Source.shape_injective (by cases isa <;> lem_rfl)

theorem original : (allocated isa).Realizes (types isa) :=
  (Library.Structural.Source.reheader (header_eq isa)).mpr
    ((prepared isa).val.groups.realizes _ (List.mem_of_find?_eq_some (Option.some_get _).symm))

theorem law : (Maybe.group (prior isa)).Realizes (types isa) := profile isa ▸ original isa

/-- The Maybe allocated alongside ordering in this particular file link. -/
def reprOption {n} (δ : TyEnv n) (a : Ty n) :
    Option (@Val n (types isa) δ a) ≃ @Val n (types isa) δ (Maybe.ty a) :=
  (Maybe.view (law isa) (fun _ => @Ty.denote n (types isa) δ a)).symm

theorem carriers : Library.Collections.Carriers (types isa) := (project isa).prepared.carriers
abbrev Carrier (δ : TyEnv 1) := @Val _ (types isa) δ state
abbrev elements (δ : TyEnv 1) := Library.Collections.Sets.Iteration.carrier (carriers isa) δ

/-- The first matching index, translated by the initial accumulator. -/
def locate {α : Type} (xs : List α) (x : α) (i : Nat) : Option Nat :=
  letI := Classical.decEq α
  (xs.idxOf? x).map (i + ·)

def expected : (o : Op) → (δ : TyEnv o.scheme.arity) → @Val _ (types isa) δ o.scheme.body
  | .optMap, δ => fun f xs => xs.filterMap fun x => (reprOption isa δ (.param (1 : Fin 2))).symm (f x)
  | .pos, δ => fun _ xs x i => reprOption isa δ .nat (locate xs x i)
  | .take, _ => fun n xs acc => (acc.reverse ++ xs.take n, xs.drop n)
  | .fix, δ => fun _ n f x =>
    (elements isa δ).symm (Library.Collections.Sets.Iteration.bounded
      (Library.Collections.Sets.Iteration.decoded (carriers isa) δ f) n (elements isa δ x))

end
end Silmaril.Logic.Lem.Recursion.Examples.Machine
