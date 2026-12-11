module

public import Silmaril.Logic.Lem.Directives.Refactoring.Meaning
public import Silmaril.Logic.Lem.CrossTarget.Compound.Variants
public import Silmaril.Logic.Lem.Standard.Variant.Imports

/-! # Matching fresh constructor identities through the allocated layout -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Refactoring.Variants
open Core Elaboration CrossTarget.Compound
open Datatype.Adapter (Schema scheme)
open Standard.Variant (Exported)

variable {w l r : World} (e : Extension w l) (f : Extension w r)

/-- Anonymous symbols of the original interpretation include tag tests
and selectors generated during pattern lowering. -/
def imports {n d : Nat} {Γ : Ctx n d} {a : Ty n} (x : Term l.frag Γ a) : List (Pair l r) :=
  (ToHOL.refs x).filterMap fun ref => do
    let ⟨p, _⟩ ← project? e (.global (Γ := Fin.elim0) ref)
    let .global g := p.erase | none
    return .ofReduct e.hom f.hom ((Development.runtime_reduct e).trans (Development.runtime_reduct f).symm) g.sym

variable {t : Surface.Target} {ss ps : Sources} (x : Standard.Linked t ss) (y : Standard.Linked t ps)

/-- Accept a regular group only at the actual installation of its
ordered members. This also handles paths inside nested modules. -/
def layout? (g : Schema) : Option (PLift (Exported x.development.world g)) := do
  let ds ← Standard.Variant.declaration? x g.header.modulePath g.header.names
  if same : Standard.Variant.Unique x.prepared.groups g then
    have exported : Exported x.development.world g := by
      obtain ⟨h, operations⟩ := ds.property.1.regular ds.property.2 same
      exact ⟨h, operations⟩
    return ⟨exported⟩
  else none

variable (types : x.development.world.types = y.development.world.types)

def constructorsOf (g : Schema) (size : g.header.lengths = 0)
    (left : Exported x.development.world g) (right : Exported y.development.world g) :
    List (Pair x.development.world y.development.world) :=
  (List.finRange g.header.names.length).flatMap fun i =>
    (List.finRange (g.group.body i).count).filterMap fun c => do
      let name ← ((g.group.body i).constructorName c).attach
      let k := g.header.modulePath ++ [name.val]
      let a ← Library.Lists.Inline.Check.resolve x.development.world k (scheme g.group i c).body
      let b ← Library.Lists.Inline.Check.resolve y.development.world k (scheme g.group i c).body
      return ⟨_, a.sym, b.sym, constructors types left right size name.property a.found b.found⟩

/-- Each source declares the variant independently. The two sets of
constructor identities agree because both implement the same tag and
ordered fields on the realized carrier. No paired source link is assumed. -/
def published : List (Pair x.development.world y.development.world) :=
  x.prepared.groups.families.flatMap fun family =>
    let g := family.schema
    if size : g.header.lengths = 0 then
      match layout? x g, layout? y g with
      | some left, some right => constructorsOf x y types g size left.down right.down
      | _, _ => []
    else []

variable {s : Scheme}

theorem atTypes {D : TypeModel} (hl : l.types = D) (hr : r.types = D)
    (a : Body l.frag s) (b : Body r.frag s) (h : Agree (hl.trans hr.symm) a b) :
    a.value (l.runtimeAt hl) = b.value (r.runtimeAt hr) := by
  cases hl
  exact funext fun δ => h δ _

theorem globalValue {D : TypeModel} {F : Fragment} (M : @Model D F) (c : F.Const s) :
    (Indreln.Binders.global (n := s.arity) c).value M = M s c :=
  funext fun δ => eq_of_heq ((Ref.mk s c Ty.param).eval_term s.body.subst_id M δ _)

/-- Compare whole polymorphic values under the typed representation pairs.
All instances and unmatched symbols remain distinct during comparison. -/
def symbols? (ps : List (Pair l r)) (x : l.frag.Const s) (y : r.frag.Const s) (passes := 2) :
    Option (PLift (l.runtimeAt e.types_eq s x = r.runtimeAt f.types_eq s y)) := do
  let a : Body l.frag s := Indreln.Binders.global (n := s.arity) x
  let b : Body r.frag s := Indreln.Binders.global (n := s.arity) y
  let pairs := ps ++ imports e f (expand l (Inline.eta a) passes)
  let h ← term? pairs (e.types_eq.trans f.types_eq.symm) (Inline.eta a) (Inline.eta b) passes
  have eq := atTypes (s := s) e.types_eq f.types_eq _ _ h.down
  return ⟨(globalValue _ x).symm.trans ((Linker.eta_value _ a).symm.trans
    (eq.trans ((Linker.eta_value _ b).trans (globalValue _ y))))⟩

end Silmaril.Logic.Lem.Directives.Refactoring.Variants
