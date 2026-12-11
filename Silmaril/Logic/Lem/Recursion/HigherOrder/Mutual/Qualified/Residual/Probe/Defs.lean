module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual.Example
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # A public permutation and a strictly smaller quantified scheme -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual.Probe
open Core
open Example (cls start layout? policy target pair?)
open scoped Shallow

def source := lem_files% ["probe.lem" =>
"class (Test 'a)
  val probe : 'a -> bool
end
val wide : forall 'b 'a. Test 'b, Test 'a => bool -> 'a -> 'b -> bool
val narrow : forall 'a. Test 'a => bool -> 'a -> bool
let rec wide b x y = if b then narrow false x else wide true x y
and narrow b x = if b then probe x else narrow true x
"]

def changed := lem_files% ["probe.lem" =>
"class (Test 'a)
  val probe : 'a -> bool
end
val wide : forall 'b 'a. Test 'b, Test 'a => bool -> 'a -> 'b -> bool
val narrow : forall 'a. Test 'a => bool -> 'a -> bool
let rec wide b x y = if b then probe y else wide true x y
and narrow b x = if b then probe x else narrow true x
"]

def file (bad : Bool) : Surface.File := if bad then changed.val[0] else source.val[0]

universe u
def two {P : Fin 2 → Sort u} (a : P 0) (b : P 1) : ∀ i, P i :=
  Fin.cases a (Fin.cases b fun i => i.elim0)

abbrev ps := ["a","b"]
abbrev xs := ["wide","narrow"]
abbrev sig : Signature 2 2 := ⟨fun _ => .bool,
  two (.arr (.param 0) (.arr (.param 1) .bool)) (.arr (.param 0) .bool)⟩
abbrev test : Classes.Class := ⟨["Probe","Test"], [("probe", .arr (.param 0) .bool)], false⟩
abbrev A : Classes.Requirement 2 := ⟨test, 0⟩
abbrev B : Classes.Requirement 2 := ⟨test, 1⟩
abbrev live := [A]
abbrev order : Fin 2 → Prefix 2 := two ⟨B, [A]⟩ ⟨A, []⟩

def plain : Exports ps sig where
  sig := two ⟨["b","a"], .arr .bool (.arr (.param 1) (.arr (.param 0) .bool))⟩
    ⟨["a"], .arr .bool (.arr (.param 0) .bool)⟩
  index := two Fin.rev (fun _ => 0)
  injective := by refine two ?_ ?_ <;> decide +kernel
  named := by refine two ?_ ?_ <;> decide +kernel
  typed := by refine two ?_ ?_ <;> rfl

def schemes : Layout ps sig order where
  plain := plain
  written := two (⟨A, [B]⟩ : Prefix 2) (⟨⟨test, 0⟩, []⟩ : Prefix 1)
  keys := by refine two ?_ ?_ <;> rfl
  typed := by refine two ?_ ?_ <;> rfl

variable (isa bad : Bool)
def layout := Shallow.success (layout? isa (file bad) "Probe") (by cases isa <;> cases bad <;> lem_rfl)
def jobs := (layout isa bad).val.val.2
def prelude := Shallow.success
  (Elaboration.compileWith 64 (start isa) (Classes.Adapter.hooks (cls isa) 64) (jobs isa bad).dropLast)
  (by cases isa <;> cases bad <;> lem_rfl)
def previous := (prelude isa bad).val.1
def scope? := match (jobs isa bad).getLast? with
  | some (.install s ..) => some s
  | _ => none
def scope := (scope? isa bad).get (by cases isa <;> cases bad <;> lem_rfl)
def decl := (file bad).decls[3]'(by cases bad <;> decide +kernel)
def pair := (pair? (decl bad).val).get (by cases bad <;> lem_rfl)
theorem on : (previous isa bad).rules = some (policy isa) := (prelude isa bad).val.2.extension.rules_eq
def info := Classes.Adapter.inventory ((cls isa).readNotes (on isa bad)) (scope isa bad).visible
def checked := rows? (previous isa bad) (scope isa bad) (info isa bad) ps xs sig (pair bad) 64
def rows := (checked isa bad).get (by cases isa <;> cases bad <;> lem_rfl)

theorem collected : (rows isa bad).val.uses 0 = (if bad then [B] else []) ∧ (rows isa bad).val.uses 1 = [A] := by
  constructor <;> cases isa <;> cases bad <;> lem_rfl

def group? := (rows isa bad).val.check? live order 64 schemes
theorem accepts : (group? isa false).isSome := by cases isa <;> lem_rfl
def origin := ((group? isa false).get (accepts isa)).val

theorem clauses : (decl false).val = .value (.recursive .all (List.ofFn (origin isa).binding)) := by
  rw [show (origin isa).toRows = (rows isa false).val from ((group? isa false).get _).property,
    (rows isa false).property]
  lem_rfl

abbrev members := worker sig live
variable {T : TypeModel} (δ : TyEnv 2)

def unfoldOnce (f : @Table T _ _ members δ Id) : Table members δ Id :=
  let next : Env δ (ctx members) := two
    (fun da b x y => if (show Bool from b) then f ⟨1, da⟩ false x else f ⟨0, da⟩ true x y)
    (fun da b x => if (show Bool from b) then da.1 x else f ⟨1, da⟩ true x)
  fun z => next z.1 z.2

def answer : @Table T _ _ members δ Id :=
  let result : Env δ (ctx members) := two (fun da _ x _ => da.1 x) (fun da _ x => da.1 x)
  fun z => result z.1 z.2

/-- Values at the original arities and orders. Agreement with the solution
of the parsed equations is a theorem, including at coincident carriers. -/
def values : (i : Fin 2) → (η : TyEnv (plain.sig i).params.length) → @Val _ T η (schemes.spec i).lower.body :=
  two (fun _ _ da _ x _ => da.1 x) (fun _ da _ x => da.1 x)

def candidate : @Model T schemes.lowered.fragment := fun _ c => c.property ▸ values c.val

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual.Probe
