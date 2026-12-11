module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Install
public import Silmaril.Logic.Lem.Numeric.Class.Qualified.Install
public import Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Defs
public import Silmaril.Logic.Lem.Shallow.Checkpoint.Defs
import all Silmaril.Logic.Lem.Shallow.Notation
import all Init.Data.String.Defs

/-! # A higher-order mutual group and a nondecreasing control -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Tick
open scoped Shallow
open Elaboration (Component)

def mutualFiles := lem_files% ["mutual.lem" =>
"class (Has 'a) val keep : 'a -> bool end
class (C ''n) val test : vector bool ''n -> bool end
val tickleft [`leftalias`] : forall 'a ''n. Has 'a, C ''n; ''n >= 1 => bool -> 'a -> vector bool ''n -> bool
val tickright : forall 'a ''n. C ''n, Has 'a; ''n >= 1 => bool -> 'a -> vector bool ''n -> bool
let rec tickleft b x xs = if b then keep x else let next = tickright in next true x xs
and tickright b x xs = if b then test xs else tickleft true x xs
"]

def cycleFiles := lem_files% ["mutual.lem" =>
"class (Has 'a) val keep : 'a -> bool end
class (C ''n) val test : vector bool ''n -> bool end
val tickleft [`leftalias`] : forall 'a ''n. Has 'a, C ''n; ''n >= 1 => bool -> 'a -> vector bool ''n -> bool
val tickright : forall 'a ''n. C ''n, Has 'a; ''n >= 1 => bool -> 'a -> vector bool ''n -> bool
let rec tickleft b x xs = if b then keep x else let next = tickright in next b x xs
and tickright b x xs = if b then test xs else tickleft b x xs
"]

abbrev D := Numeric.Vector.types .unit
abbrev t := Surface.Target.isabelle
abbrev base := Numeric.Adapter.Constrained.combined t .unit
abbrev policy := (Numeric.Class.rules t).union (base.union (rules t) rfl) rfl

theorem outer : (Numeric.Class.rules t).target = (base.union (rules t) rfl).target := rfl
theorem inner : ((Numeric.Adapter.rules t .unit).union (Classes.Adapter.rules t) rfl).target =
    (Numeric.Adapter.Constrained.rules t .unit).target := rfl

def cls : Component (Numeric.Class.rules t) policy D := .left outer
def basePart : Component base policy D :=
  (Component.left (a := base) (b := rules t) rfl).trans (.right outer)
def extra : Component (rules t) policy D :=
  (Component.right (a := base) (b := rules t) rfl).trans (.right outer)
def num : Component (Numeric.Adapter.rules t .unit) policy D :=
  ((Component.left (a := Numeric.Adapter.rules t .unit) (b := Classes.Adapter.rules t) rfl).trans
    (.left inner)).trans basePart
def ordinary : Component (Classes.Adapter.rules t) policy D :=
  ((Component.right (a := Numeric.Adapter.rules t .unit) (b := Classes.Adapter.rules t) rfl).trans
    (.left inner)).trans basePart
def mixed : Component (Numeric.Adapter.Constrained.rules t .unit) policy D :=
  (Component.right inner).trans basePart

def hooks : Elaboration.Hooks (some policy) D :=
  let families := Numeric.Class.Qualified.hooks cls num rfl
    (classes := fun _ hr => some (Numeric.Adapter.Constrained.site ordinary mixed hr))
  (Numeric.Class.hooks cls).orElse (families.orElse (Numeric.Adapter.Constrained.adapter t .unit _ basePart))

def plan : Elaboration.Planner := fun target s d =>
  match d.val with
  | .value (.recursive _ bs) => some (.ok {families := bs.map Recursion.Source.name})
  | _ => hooks.plan target s d

def file (loop : Bool) := if loop then cycleFiles.val[0]'(by decide) else mutualFiles.val[0]'(by decide)
def start := Elaboration.World.start policy D
def layout (loop : Bool) := Shallow.success (Elaboration.layoutWith plan t
  (Elaboration.origin (file loop)) 128 (Elaboration.fileScope [] start (file loop) "Mutual") (file loop).decls)
  (by cases loop <;> lem_rfl)
def jobs (loop : Bool) := (layout loop).val.val.2
def prelude (loop : Bool) := Shallow.success (Elaboration.compileWith 128 start hooks (jobs loop).dropLast)
  (by cases loop <;> lem_rfl)
def previous := (prelude false).val.1
theorem common (loop : Bool) : (prelude loop).val.1 = previous := by cases loop <;> lem_rfl
def scope? (loop : Bool) := match (jobs loop).getLast? with | some (.install s ..) => some s | _ => none
def scope (loop : Bool) := (scope? loop).get (by cases loop <;> lem_rfl)
theorem on : previous.rules = some policy := (prelude false).val.2.extension.rules_eq
theorem types : previous.types = D := (prelude false).val.2.extension.types_eq
def notes := cls.readNotes on
def site := Numeric.Adapter.Constrained.site ordinary mixed on

abbrev plain : Numeric.Source.Signature :=
  ⟨⟨["a"], ["n"]⟩, [.le (.lit 1) (.var 0)], .arr .bool (.arr (.param 0) (.arr (.vector .bool (.var 0)) .bool))⟩
abbrev has : Numeric.Class.Need plain :=
  .ordinary ⟨⟨["Mutual", "Has"], [("keep", .arr (.param 0) .bool)], false⟩, 0⟩
abbrev test : Numeric.Class.Need plain :=
  .length ["Mutual", "C"] 0 (.prod (.arr (.vector .bool (.var 0)) .bool) .bool)

abbrev header : Header 2 where
  params := plain.params
  ranges := plain.scheme.ranges
  name i := if i = 0 then "tickleft" else "tickright"
  dom _ := .bool
  cod _ := .arr (.param 0) (.arr (.vector .bool (.var 0)) .bool)
  first i := if i = 0 then has else test
  rest i := [if i = 0 then test else has]

def route (i j : Fin 2) : header.Route i j where
  pick x := if i = j then x else x.rev
  nominal := by revert i j; decide +kernel
  layout := by revert i j; decide +kernel

def sample : header.Index := ⟨fun _ => 1, by decide +kernel⟩

variable (loop : Bool)
def decl := (file loop).decls[4]'(by cases loop <;> decide)
def pair? : Surface.DeclNode → Option (Fin 2 → Source.Binding)
  | .value (.recursive .all [l, r]) => some (fun i => if i = 0 then l else r)
  | _ => none
def pair := (pair? (decl loop).val).get (by cases loop <;> lem_rfl)
def read (i : Fin 2) := readRow header previous notes (scope loop) (some site) sample i (pair loop i) 128
theorem accepts : ∀ i, (read loop i).toOption.isSome := by
  refine Fin.forall_fin_two.mpr ?_; constructor <;> cases loop <;> lem_rfl

def origin : Origin header previous notes (scope loop) where
  nonempty := by decide
  populated := ⟨sample⟩
  valid := by cases loop <;> lem_rfl
  active := by cases loop <;> decide +kernel
  slot := by cases loop <;> decide +kernel
  fresh := by refine Fin.forall_fin_two.mpr ?_; constructor <;> constructor <;> cases loop <;> lem_rfl
  route := route
  binding := pair loop
  row i := (read loop i).toOption.get (accepts loop i)

theorem clauses : (decl loop).val = .value (.recursive .all (List.ofFn (origin loop).binding)) := by
  cases loop <;> lem_rfl

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Tick
