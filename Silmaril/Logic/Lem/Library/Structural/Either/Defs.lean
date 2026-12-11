module

public import Silmaril.Logic.Lem.Library.Structural.Source.Thms
public import Silmaril.Logic.Lem.Datatype.Adapter.Patterns
public import Silmaril.Logic.Lem.Directives.Linker.Hooks
public import Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Library.Structural.Source.Thms

/-! # Pinned Either definitions on their allocated datatype -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Structural.Either.Source
open Core Shallow Structural.Source

set_option maxRecDepth 40000

def files := lem_files% ["either.lem" => "type either 'a 'b
  = Left  of 'a
  | Right of 'b
val isLeft : forall 'a 'b. either 'a 'b -> bool
let inline isLeft = function
  | Left _ -> true
  | Right _ -> false
end
val isRight : forall 'a 'b. either 'a 'b -> bool
let inline isRight = function
  | Right _ -> true
  | Left _ -> false
end
val either : forall 'a 'b 'c. ('a -> 'c) -> ('b -> 'c) -> either 'a 'b -> 'c
let either fa fb x = match x with
  | Left a -> fa a
  | Right b -> fb b
end"]

def base := (success (Datatype.Adapter.prepare .hol TypeModel.unit files.val) (by lem_rfl)).val

def family : Datatype.Adapter.Family := base.families[0]'(by decide +kernel)

theorem family_eq : base.families = [family] := by lem_rfl
theorem header_eq : family.schema.header = header old := by lem_rfl

def allocated : Datatype.Group (header old) := header_eq ▸ family.schema.group

theorem profile : allocated = group old := shape_injective (by lem_rfl)

def check : Checked base (header old) (group old) :=
  ⟨family, family_eq, by lem_rfl, header_eq, profile⟩

variable {D : TypeModel} (h : (group old).Realizes D)

def components := ((check.plan h).withPatterns .hol).combine (Directives.Linker.adapter .hol D) rfl
def dev := files.link _ D (components h).hooks (by lem_rfl)
def args (k : Nat) (i : Fin 2) : Ty (k+2) :=
  (([.param 0, .param 1] : List (Numeric.Ty (k+2) 0)).get i).erase Fin.elim0

def nominal (k : Nat) : Ty (k+2) := .named Either.head sizes (args k)

def params (D : TypeModel) {k : Nat} (δ : TyEnv (k+2)) : TyEnv 2 :=
  fun i => @Ty.denote _ D δ (args k i)

abbrev Input (D : TypeModel) {k : Nat} (δ : TyEnv (k+2)) := @Val _ D δ (nominal k)

def casesRef := (value? (dev h).development ["Either", "either"]
  ⟨3, .arr (.arr (.param 0) (.param 2)) (.arr (.arr (.param 1) (.param 2)) (.arr (nominal 1) (.param 2)))⟩).get (by lem_rfl)

def leftRef := (value? (dev h).development ["Either", "isLeft"]
  ⟨2, .arr (nominal 0) .bool⟩).get (by lem_rfl)

def rightRef := (value? (dev h).development ["Either", "isRight"]
  ⟨2, .arr (nominal 0) .bool⟩).get (by lem_rfl)

variable {k : Nat} (δ : TyEnv (k+2))

def hit (i : Fin 2) (x : Input D δ) : Bool :=
  if test (check.original h) check.eq sizes (params D δ) 0 i x then true else false

def left (x : Input D δ) : (δ 0).carrier :=
  project (check.original h) check.eq sizes (params D δ) 0 (0 : Fin 2) x (0 : Fin 1)

def right (x : Input D δ) : (δ 1).carrier :=
  project (check.original h) check.eq sizes (params D δ) 0 (1 : Fin 2) x (0 : Fin 1)

def rows {R : Type} (f : (δ 0).carrier → R) (g : (δ 1).carrier → R) (x : Input D δ) : R :=
  if hit h δ 0 x then f (left h δ x) else if hit h δ 1 x then g (right h δ x) else f (left h δ x)

theorem cases_code (δ : TyEnv 3) : (casesRef h).apply δ = rows (R := (δ 2).carrier) h (k := 1) δ := by lem_rfl

theorem left_code (δ : TyEnv 2) :
    (leftRef h).apply δ = rows h (k := 0) δ (fun _ => true) (fun _ => false) := by lem_rfl

theorem right_code (δ : TyEnv 2) :
    (rightRef h).apply δ = (fun x => if hit h (k := 0) δ 1 x then true
      else if hit h (k := 0) δ 0 x then false else true) := by lem_rfl

end Silmaril.Logic.Lem.Library.Structural.Either.Source
