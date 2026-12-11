module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered.Read
public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Tick.Thms
import all Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Pattern.Resolver.Defs
import all Init.Data.String.Defs

/-! # Interleaved wildcard rows at two differently qualified schemes -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered.Probe
open Core
open scoped Shallow
open Tick (header previous notes site sample t start)

def files := lem_files% ["mutual.lem" =>
"class (Has 'a) val keep : 'a -> bool end
class (C ''n) val test : vector bool ''n -> bool end
val tickleft [`leftalias`] : forall 'a ''n. Has 'a, C ''n; ''n >= 1 => bool -> 'a -> vector bool ''n -> bool
val tickright : forall 'a ''n. C ''n, Has 'a; ''n >= 1 => bool -> 'a -> vector bool ''n -> bool
let rec tickleft true x _ : bool = keep x
and tickright true _ xs = test (xs : vector bool ''n)
and tickleft _ x xs = tickright true x xs
and tickright _ x xs = tickleft true x xs
"]

def file := files.val[0]'(by decide)
def decl := file.decls[4]'(by decide)
def bs := match decl.val with
  | .value (.recursive _ rows) => rows
  | _ => []

def planner : Elaboration.Planner := fun target s d =>
  match d.val with
  | .value (.recursive _ rows) => some (.ok {families := (rows.map Source.name).eraseDups})
  | _ => Tick.hooks.plan target s d

def planned := Shallow.success (Elaboration.layoutWith planner t (Elaboration.origin file) 128
  (Elaboration.fileScope [] start file "Mutual") file.decls) (by lem_rfl)

def prelude := Shallow.success (Elaboration.compileWith 128 start Tick.hooks planned.val.val.2.dropLast) (by lem_rfl)
theorem common : prelude.val.1 = previous := by lem_rfl
def scope? := match planned.val.val.2.getLast? with | some (.install s ..) => some s | _ => none
def scope := scope?.get (by lem_rfl)

def heads (j : Fin bs.length) : Clauses.Head (bs.get j) :=
  (Clauses.head? _).get (by revert j; decide +kernel)

abbrev vec : header.params.Ty := .vector .bool (.var 0)

def layout : Layout header bs where
  order := ⟨by lem_rfl, heads⟩
  count _ := 2
  rest _ j := if j = 0 then .param 0 else vec
  result _ := .bool
  split _ := rfl
  arity := by decide +kernel

def binders (i : Fin 2) (j : Fin (layout.rows i).length) : Numeric.Source.Locals (header.plain i) :=
  let x := ("x", Numeric.Ty.param 0)
  let xs := ("xs", vec)
  if j.val = 0 then (if i = 0 then [x] else [xs]) else [xs, x]

def read (i j) := readRHS previous notes scope layout (some site) sample i j (binders i j) 128

theorem reads : ∀ i j, (read i j).toOption.isSome := by
  refine Fin.forall_fin_two.mpr ?_
  constructor <;> refine Fin.forall_fin_two.mpr ?_ <;> constructor <;> lem_rfl

def rhs (i j) := (read i j).toOption.get (reads i j)

def lib : Pattern.Linker.Imports previous.frame :=
  ⟨previous.dataLaw (by rw [Tick.on]; rfl), (by
    letI := previous.types
    exact ⟨(letI := Tick.D; (Tick.extra.includes Tick.on Tick.types).hom), by lem_rfl⟩)⟩

variable (v : header.Index)
def patterns (i : Fin 2) :=
  Pattern.Source.arms? (ps := header.params.types) (resolver previous scope .standard () lib v)
    (specialize v.val (header.initial i)) (Pattern.Expression.packed (Clauses.inputs (layout.args v) i)) (layout.rows i)

theorem accepts : ∀ i, (patterns v i).isSome := by
  refine Fin.forall_fin_two.mpr ?_; constructor <;> lem_rfl

def arms (i : Fin 2) := (patterns v i).get (accepts v i)

theorem captures : letI := previous.types
    ∀ i j, ((arms v i).pat j).scope (specialize v.val (header.initial i)) =
      specialize v.val ((rhs i j).binders ++ header.initial i) := by
  refine Fin.forall_fin_two.mpr ?_
  constructor <;> refine Fin.forall_fin_two.mpr ?_ <;> constructor <;> lem_rfl

theorem full : ∀ i, (arms v i).Exhaustive := by
  refine Fin.forall_fin_two.mpr ?_
  constructor <;> apply Pattern.Source.Arms.of_covered (r := .bool) _ (fun _ => .bool true) <;> lem_rfl

def matrix : Matrix (h := header) previous notes scope .standard bs where
  signed i := ((checkSigned previous notes scope header (some site) i 128).get
    (by revert i; refine Fin.forall_fin_two.mpr ?_; constructor <;> lem_rfl)).down
  layout := layout
  lib := lib
  view := ()
  lists := previous.listsLaw (by rw [Tick.on]; rfl)
  rhs := rhs
  arms := arms
  scope := captures
  covers := .inl full

def group : Group header previous notes scope .standard where
  nonempty := (Tick.origin false).nonempty
  populated := ⟨sample⟩
  valid := by lem_rfl
  active := by decide +kernel
  slot := by decide +kernel
  fresh := by refine Fin.forall_fin_two.mpr ?_; constructor <;> constructor <;> lem_rfl
  route := Tick.route
  binding := bs
  row := matrix

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered.Probe
