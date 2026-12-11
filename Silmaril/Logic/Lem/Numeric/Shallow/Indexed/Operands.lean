module

public import Silmaril.Logic.Lem.Numeric.Shallow.Thms
public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # An operand and a result with independent element types and lengths -/

public section
namespace Silmaril.Logic.Lem.Numeric.Indexed.Operands
open scoped Shallow
set_option maxRecDepth 30000

def nodes := lem_files% ["nodes.lem" =>
"type tag ''w 'a = Tag of vector 'a ''w
let keep (x : 'a) (y : vector 'b ''n) = x"]
def client := lem_files% ["client.lem" =>
"open import Nodes
let mk (y : vector 'a ''i) x : tag ''j 'b = keep x y"]
def annotated := lem_files% ["client.lem" =>
"open import Nodes
let mk (y : vector 'a ''i) (x : tag ''j 'b) : tag ''j 'b = keep x y"]

variable {t : Surface.Target} (ht : t = .hol ∨ t = .isabelle)
def prior := nodes.standard t (by rcases ht with rfl | rfl <;> lem_rfl)
def linked := client.resume (prior ht) (by rcases ht with rfl | rfl <;> lem_rfl)
def reference := annotated.resume (prior ht) (by rcases ht with rfl | rfl <;> lem_rfl)

theorem prior_ok : Standard.linkSources t _ = .ok (prior ht) := nodes.standard_ok _
theorem linked_ok : Standard.linkAfter (prior ht) _ = .ok (linked ht) := client.resume_ok _ _
theorem reference_ok : Standard.linkAfter (prior ht) _ = .ok (reference ht) := annotated.resume_ok _ _

abbrev tag : Ty 2 2 := .named ⟨["Nodes"], "tag", 1, 1⟩ (fun _ => .var 1) (fun _ => .param 1)
abbrev spec : Ty 2 2 := .arr (.vector (.param 0) (.var 0)) (.arr tag tag)

private def body? (p : FamilyProfile) : Option (Ty 2 2) :=
  if h : p.arity = 2 ∧ p.lengths = 2 then some (cast (congrArg₂ Ty h.1 h.2) p.scheme.body)
  else none

def ty := (body? (((linked (t := .hol) (.inl rfl)).development.world.familyAt ["Client", "mk"]).get
  (by lem_rfl)).profile).get (by lem_rfl)
abbrev profile : FamilyProfile := ⟨2, 2, [], ty⟩

theorem shape : ty = spec := by decide +kernel

def inferred := (Shallow.family? (linked ht).development ["Client", "mk"] profile).get
  (by rcases ht with rfl | rfl <;> lem_rfl)
def declared := (Shallow.family? (reference ht).development ["Client", "mk"] profile).get
  (by rcases ht with rfl | rfl <;> lem_rfl)

/-- Supplying the inferred annotation explicitly leaves the entire
installed world, including the interpretation of both families, unchanged. -/
theorem world_eq : (linked ht).development.world = (reference ht).development.world := by
  rcases ht with rfl | rfl <;> lem_rfl

/-- Both clients export the same function on all pairs of widths and
pointed carriers. The equality uses the original nominal interpretation. -/
theorem value_eq : (inferred ht).atModel rfl =
    (declared ht).atModel (congrArg Elaboration.World.types (world_eq ht).symm) := by
  rcases ht with rfl | rfl <;> lem_rfl

end Silmaril.Logic.Lem.Numeric.Indexed.Operands
