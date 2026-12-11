module

public import Silmaril.Logic.Lem.Numeric.Shallow.Indexed
public import Silmaril.Logic.Lem.Numeric.Adapter.Standard.Thms
public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # A Standard client at a parameter-changing constructor edge -/

public section
namespace Silmaril.Logic.Lem.Numeric.Indexed
open scoped Shallow
set_option maxRecDepth 30000

def nodes := lem_files% ["nodes.lem" =>
"type tag ''w 'a = Tag of vector 'a ''w
and pack 'a ''w = Pack of tag ''w (list 'a)"]
def client := lem_files% ["client.lem" =>
"open import Nodes
let mk x : pack 'a ''n = Pack (Tag x)"]

variable {t : Surface.Target} (ht : t = .hol ∨ t = .isabelle)
def prior := nodes.standard t (by rcases ht with rfl | rfl <;> lem_rfl)
def linked := client.resume (prior ht) (by rcases ht with rfl | rfl <;> lem_rfl)

theorem prior_ok : Standard.linkSources t _ = .ok (prior ht) := nodes.standard_ok _
theorem linked_ok : Standard.linkAfter (prior ht) _ = .ok (linked ht) := client.resume_ok _ _

def g := ((prior (t := .hol) (.inl rfl)).prepared.groups.indexed[0]'(by decide +kernel)).schema
abbrev inner : g.header.Index := ⟨0, by decide +kernel⟩
abbrev outer : g.header.Index := ⟨1, by decide +kernel⟩
abbrev inn : g.group.Tag inner := ⟨0, by decide +kernel⟩
abbrev out : g.group.Tag outer := ⟨0, by decide +kernel⟩

/-- Extract the argument functions exactly as stored, including the
order of the two kinds. A separate structural equality checks the profile. -/
private def arrow? (p : FamilyProfile) : Option (Ty 1 1 × Ty 1 1) := do
  if h : p.arity = 1 ∧ p.lengths = 1 then
    let .arr a b := cast (congrArg₂ Ty h.1 h.2) p.scheme.body | none
    return (a, b)
  else none

def mkTypes := (arrow? (((linked (t := .hol) (.inl rfl)).development.world.familyAt ["Client", "mk"]).get
  (by lem_rfl)).profile).get (by lem_rfl)
def tagTypes := (arrow? (g.labels.ctorFamily inner inn).profile).get (by lem_rfl)
def packTypes := (arrow? (g.labels.ctorFamily outer out).profile).get (by lem_rfl)
abbrev Arrow := Ty 1 1 × Ty 1 1
abbrev profile (p : Arrow) : FamilyProfile := ⟨1, 1, [], .arr p.1 p.2⟩
abbrev name : Surface.Path := ⟨⟨default, "Client"⟩, [⟨default, "mk"⟩]⟩

def mk := (Shallow.family? (linked ht).development (Elaboration.components name) (profile mkTypes)).get
  (by rcases ht with rfl | rfl <;> lem_rfl)
def tag := (Shallow.family? (prior ht).development ["Nodes", "Tag"] (profile tagTypes)).get
  (by rcases ht with rfl | rfl <;> lem_rfl)
def pack := (Shallow.family? (prior ht).development ["Nodes", "Pack"] (profile packTypes)).get
  (by rcases ht with rfl | rfl <;> lem_rfl)

theorem exports : Standard.Variant.Indexed.Exported (prior ht).development.world g :=
  ((Standard.Variant.Indexed.exports? (prior ht) g).get (by rcases ht with rfl | rfl <;> lem_rfl)).down

abbrev width : Core.NumExpr 1 := .var 0
abbrev element : Ty 1 1 := .param 0
abbrev box (x : String) (a : Ty 1 1) : Ty 1 1 := .named ⟨["Nodes"], x, 1, 1⟩ (fun _ => width) (fun _ => a)
abbrev mkSpec : Arrow := (.vector (.list element) width, box "pack" element)
abbrev tagSpec : Arrow := (.vector element width, box "tag" element)
abbrev packSpec : Arrow := (box "tag" (.list element), box "pack" element)

theorem mk_shape : mkTypes = mkSpec := by decide +kernel
theorem tag_shape : tagTypes = tagSpec := by decide +kernel
theorem pack_shape : packTypes = packSpec := by decide +kernel

abbrev T := Vector.types (prior ht).prepared.types
theorem before : (prior ht).development.world.types = T ht :=
  (prior ht).development.files.extension.types_eq.trans (prior ht).prepared.vectors.symm
theorem after : (linked ht).development.world.types = T ht :=
  (linked ht).development.files.extension.types_eq.trans (prior ht).prepared.vectors.symm

theorem tag_profile : (g.labels.ctorFamily inner inn).profile = profile tagTypes := by lem_rfl
theorem pack_profile : (g.labels.ctorFamily outer out).profile = profile packTypes := by lem_rfl

attribute [local irreducible] linked prior g mkTypes tagTypes packTypes

/-- The rule at the original allocation. This expression never looks
up a symbol or evaluates a linked body. -/
def constructor (i : g.header.Index) (c : g.group.Tag i)
    {p : FamilyProfile} (h : (g.labels.ctorFamily i c).profile = p) : p.scheme.Values (T ht) :=
  letI := (prior ht).development.world.types
  cast (congrArg₂ (fun (q : FamilyProfile) D => q.scheme.Values D) h (before ht))
    ((g.labels.ctorFamily i c).denote (exports ht).layout.model)

@[expose] def present {p q : Arrow} {D : Core.TypeModel} (h : p = q) (v : (profile p).scheme.Values D) :
    (profile q).scheme.Values D := h ▸ v

/-- Instantiate the first constructor at lists of elements and the
second at the elements themselves, preserving the entire length. -/
def inject {D : Core.TypeModel} (f : (profile tagSpec).scheme.Values D)
    (z : (profile packSpec).scheme.Values D) : (profile mkSpec).scheme.Values D :=
  fun ν ok δ xs => z ν ok δ (f ν ok (fun i => Core.listCarrier (δ i)) xs)

def injections : (profile mkSpec).scheme.Values (T ht) :=
  inject (present tag_shape (constructor ht inner inn tag_profile))
    (present pack_shape (constructor ht outer out pack_profile))

abbrev world := (prior ht).development.world
abbrev ext := (prior ht).development.files.extension
def data := (world ht).dataIncludes (ext ht).rules_eq (before ht)
def vec :=
  let p := (prior ht).prepared
  (Adapter.operations {p.numericPart with primitives := p.vectors.symm ▸ p.numericPart.primitives}
    (w := world ht) (ext ht).rules_eq (before ht)).vec

private def first := (Adapter.select (profile tagTypes).scheme [] [(tagTypes.1, mkTypes.1)] default).toOption.get
  (by lem_rfl)
private def second := (Adapter.select (profile packTypes).scheme []
  [(packTypes.1, tagTypes.2.subst first.types first.sizes), (packTypes.2, mkTypes.2)] default).toOption.get (by lem_rfl)

private abbrev Symbol (p : Arrow) (F : Core.Fragment) := Core.Hom (profile p).scheme.fragment F
private abbrev fam {F : Core.Fragment} {p : Arrow} (f : Symbol p F) : Family F :=
  ⟨1, 1, (profile p).scheme, f⟩
private abbrev Same (a b : Ty 1 1) := ∀ ν, Satisfies [] ν → a.erase ν = b.erase ν
private theorem admitAll (ν : Assignment 1) : Satisfies [] ν := by simp [Satisfies]

private def direct {F} {p q r : Arrow} (f : Symbol p F) (z : Symbol q F)
    (τ υ : Fin 1 → Ty 1 1) (σ η : Fin 1 → Core.NumExpr 1)
    (input : Same r.1 (p.1.subst τ σ)) (middle : Same (p.2.subst τ σ) (q.1.subst υ η))
    (output : Same (q.2.subst υ η) r.2) : (profile r).scheme.Body F :=
  let x := Expr.leaf (F := F) (cs := []) (a := r.1) (Γ := (show Context 1 1 0 from fun _ => Fin.elim0).push r.1)
    fun _ _ => .var 0
  let y := ((fam f).global τ σ (fun _ _ => admitAll _)).expr.app (x.convert input)
  let b := ((fam z).global υ η (fun _ _ => admitAll _)).expr.app (y.convert middle)
  .convert (.lam (b.convert output)) (fun _ _ => rfl)

/-- The two applications with their exact substitutions and conversions.
The world equation checks that this is the batch installed by the linker. -/
def body : (profile mkTypes).scheme.Body (world ht).frag :=
  direct (tag ht).hom (pack ht).hom first.types second.types first.sizes second.sizes
    (Solver.compatible_sound (by decide +kernel)) (Solver.compatible_sound (by decide +kernel))
    (Solver.compatible_sound (by decide +kernel))

abbrev batch :=
  letI := T ht
  (profile mkTypes).scheme.definitions (data ht).hom (vec ht).hom (body ht)

def installed := (world ht).install
  (Adapter.batch (before ht) (data ht) (vec ht) (profile mkTypes).scheme (body ht) ["Client", "mk"])

end Silmaril.Logic.Lem.Numeric.Indexed
