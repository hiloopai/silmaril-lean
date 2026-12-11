module

public import Silmaril.Logic.Lem.Library.Structural.Maybe.Thms
public import Silmaril.Logic.Lem.Library.Structural.Adapter
public import Silmaril.Logic.Lem.ToIsabelle.Basic.Parsed
public import Silmaril.Logic.Lem.Datatype.Adapter.Patterns
public import Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Library.Structural.Source.Thms

/-! # The Isabelle tag directives and their original matches in a logical link -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Structural.Maybe.Source.Tags
open Core Shallow Structural.Source

set_option maxRecDepth 40000

def files := lem_files% [
"bool.lem" => "val not : bool -> bool
let not b = match b with
  | true -> false
  | false -> true
end",
"basic_classes.lem" => "val unsafe_structural_equality : forall 'a. 'a -> 'a -> bool",
"function.lem" => "open import Bool Basic_classes",
"maybe.lem" => "open import Bool Basic_classes Function
type maybe 'a =\x20
  | Nothing
  | Just of 'a
val isJust : forall 'a. maybe 'a -> bool
let isJust mb = match mb with\x20
  | Just _ -> true
  | Nothing -> false
end
declare isabelle target_rep function isJust x = not (unsafe_structural_equality x Nothing)
val isNothing : forall 'a. maybe 'a -> bool
let isNothing mb = match mb with\x20
  | Just _ -> false
  | Nothing -> true
end
declare isabelle target_rep function isNothing x = (unsafe_structural_equality x Nothing)"]

def base := (success (Datatype.Adapter.prepare .isabelle TypeModel.unit files.val) (by lem_rfl)).val

def family : Datatype.Adapter.Family := base.families[0]'(by decide +kernel)

theorem family_eq : base.families = [family] := by lem_rfl
theorem header_eq : family.schema.header = header old := by lem_rfl

def allocated : Datatype.Group (header old) := header_eq ▸ family.schema.group

theorem profile : allocated = group old := shape_injective (by lem_rfl)

def check : Checked base (header old) (group old) :=
  ⟨family, family_eq, by lem_rfl, header_eq, profile⟩

variable {D : TypeModel} (h : (group old).Realizes D)

open ToIsabelle.Basic.Example.Checked (logical)
open Elaboration
noncomputable section

def sourceAdapter (p : Datatype.Adapter.Prepared) :=
  let m := @Indreln.Compile.quantifierModel p.types
  let basic := logical (D := p.types) (Basis.on m) (Basis.onSelf m)
  (basic.combine (Structural.adapter .isabelle p) rfl).combine (p.withPatterns .isabelle) rfl

def components := sourceAdapter (check.plan h)
def dev := files.link _ D (components h).hooks (by lem_rfl)
def scheme : Scheme := ⟨1, .arr (nominal 0) .bool⟩
def ref (r : Comparison) := (value? (dev h).development r.subject scheme).get (by cases r <;> lem_rfl)
def neg := (value? (dev h).development ["Bool", "not"] ⟨0, .arr .bool .bool⟩).get (by lem_rfl)
def eqRef := (value? (dev h).development Basic.Op.structural.key Basic.Op.structural.scheme).get (by lem_rfl)
def absent := (value? (dev h).development ["Maybe", "Nothing"]
  ⟨1, (header old).self Datatype.Adapter.anchor 0⟩).get (by lem_rfl)

def comparisons := (dev h).development.files.jobs.filterMap fun job =>
  match job with
  | .install s d _ => match identify .isabelle s d.val with
    | some (.comparison r) => some r
    | _ => none
  | _ => none

theorem sites : comparisons h = [.isJust, .isNothing] := by lem_rfl

theorem neg_eq : (neg h).apply Fin.elim0 = Bool.not := by
  funext b; cases b <;> lem_rfl

variable (δ : TyEnv 1)
def hitAt (i : Fin 2) (x : Input D (k := 0) δ) :=
  if test (check.original h) check.eq sizes (params D (k := 0) δ) 0 i x then true else false
def rowsAt (r : Comparison) (x : Input D (k := 0) δ) :=
  if hitAt h δ 1 x then r.present else if hitAt h δ 0 x then !r.present else r.present
theorem code (r : Comparison) : (ref h r).apply δ = rowsAt h δ r := by cases r <;> lem_rfl

abbrev anchor : Fin 0 → Nat := Datatype.Adapter.anchor

def nothing : Input D (k := 0) δ :=
  cast (congrArg (fun ν => @Val _ D (params D (k := 0) δ) ((header old).self ν 0))
    (Subsingleton.elim anchor sizes)) ((absent h).apply (params D (k := 0) δ))

def equal : Input D (k := 0) δ → Input D (k := 0) δ → Bool :=
  (eqRef h).apply (fun _ => @Ty.denote _ D δ (nominal 0))

def negOp : Bool → Bool := (neg h).apply Fin.elim0
/-- Evaluate the two printer forms at the actual linked globals. -/
def printed (r : Comparison) (x : Input D (k := 0) δ) : Bool :=
  let eq := equal h δ x (nothing h δ)
  if r.present then negOp h eq else eq

end
end Silmaril.Logic.Lem.Library.Structural.Maybe.Source.Tags
