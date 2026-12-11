module

public import Silmaril.Logic.Lem.Library.Structural.Source.Thms
public import Silmaril.Logic.Lem.Datatype.Adapter.Patterns
public import Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Library.Structural.Source.Thms

/-! # Pinned Maybe definitions on their allocated datatype -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Structural.Maybe.Source
open Core Shallow Structural.Source

set_option maxRecDepth 40000

def files := lem_files% ["maybe.lem" => "type maybe 'a =\x20
  | Nothing
  | Just of 'a
val maybe : forall 'a 'b. 'b -> ('a -> 'b) -> maybe 'a -> 'b
let maybe d f mb = match mb with\x20
  | Just a -> f a
  | Nothing -> d
end
val isJust : forall 'a. maybe 'a -> bool
let isJust mb = match mb with\x20
  | Just _ -> true
  | Nothing -> false
end
val isNothing : forall 'a. maybe 'a -> bool
let isNothing mb = match mb with\x20
  | Just _ -> false
  | Nothing -> true
end
val fromMaybe : forall 'a. 'a -> maybe 'a -> 'a
let fromMaybe d mb = match mb with
   | Just v  -> v
   | Nothing -> d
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

def dev := files.link _ D ((check.plan h).withPatterns .hol).hooks (by lem_rfl)

def args (k : Nat) (i : Fin 1) : Ty (k+1) :=
  (Datatype.Template.arguments ([.param 0] : List (Numeric.Ty (k+1) 0)) i).erase Fin.elim0

def nominal (k : Nat) : Ty (k+1) := .named Maybe.head sizes (args k)

def params (D : TypeModel) {k : Nat} (δ : TyEnv (k+1)) : TyEnv 1 :=
  fun i => @Ty.denote _ D δ (args k i)

abbrev Input (D : TypeModel) {k : Nat} (δ : TyEnv (k+1)) := @Val _ D δ (nominal k)

def casesRef := (value? (dev h).development ["Maybe", "maybe"]
  ⟨2, .arr (.param 1) (.arr (.arr (.param 0) (.param 1)) (.arr (nominal 1) (.param 1)))⟩).get (by lem_rfl)

def fromRef := (value? (dev h).development ["Maybe", "fromMaybe"]
  ⟨1, .arr (.param 0) (.arr (nominal 0) (.param 0))⟩).get (by lem_rfl)

def justRef := (value? (dev h).development ["Maybe", "isJust"]
  ⟨1, .arr (nominal 0) .bool⟩).get (by lem_rfl)

def nothingRef := (value? (dev h).development ["Maybe", "isNothing"]
  ⟨1, .arr (nominal 0) .bool⟩).get (by lem_rfl)

variable {k : Nat} (δ : TyEnv (k+1))

def hit (i : Fin 2) (x : Input D δ) : Bool :=
  if test (check.original h) check.eq sizes (params D δ) 0 i x then true else false

def payload (x : Input D δ) : (δ 0).carrier :=
  project (check.original h) check.eq sizes (params D δ) 0 (1 : Fin 2) x (0 : Fin 1)

/-- The first row supplies total code even on the unreachable failure path. -/
def rows {R : Type} (d : R) (f : (δ 0).carrier → R) (x : Input D δ) : R :=
  if hit h δ 1 x then f (payload h δ x) else if hit h δ 0 x then d else f (payload h δ x)

theorem cases_code (δ : TyEnv 2) : (casesRef h).apply δ = rows (R := (δ 1).carrier) h (k := 1) δ := by lem_rfl

theorem from_code (δ : TyEnv 1) :
    (fromRef h).apply δ = (fun d => rows h (k := 0) δ d id) := by lem_rfl

theorem just_code (δ : TyEnv 1) :
    (justRef h).apply δ = rows h (k := 0) δ false (fun _ => true) := by lem_rfl

theorem nothing_code (δ : TyEnv 1) :
    (nothingRef h).apply δ = rows h (k := 0) δ true (fun _ => false) := by lem_rfl

end Silmaril.Logic.Lem.Library.Structural.Maybe.Source
