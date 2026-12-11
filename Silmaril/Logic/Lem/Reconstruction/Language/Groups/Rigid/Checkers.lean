module

public import Silmaril.Logic.Lem.Reconstruction.Language.Groups.Rigid.Modes

/-! # Fixed nominal witnesses and rigid checkers of a parameterized group -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid
open Core Elaboration Indreln.Source
variable {g : Store} {s : Scope} {ms : List Surface.Relation} {rs : List Surface.Rule}

def checkerName (ms : List Surface.Relation) (i : Fin ms.length) : String :=
  ((ms.get i).check.map (·.val)).getD ""

def ctorName (rs : List Surface.Rule) (k : Fin rs.length) : String :=
  (rs.get k).name.val ++ "_witness"

def checkerSite (h : Relations g s ms rs) (v : h.header.Index) (i : Fin ms.length) : Qualified.RigidSite :=
  ⟨h.params, h.header.sizes v, h.header.dicts v, .arr (Adapter.named s.path (Adapter.witnessName ms i))
    (Adapter.maybeTy (Adapter.bundleTy ((h.sig v) i).types))⟩

/-- The result constructors belong to the imported nominal Maybe. -/
structure MaybeHeader (g : Store) (s : Scope) : Prop where
  head : s.visible.typeAt ["Maybe", "maybe"] = some Adapter.maybeHead
  nothing : g.known ["Maybe", "Nothing"] ⟨1, Adapter.maybeTy (.param 0)⟩
  just : g.known ["Maybe", "Just"] ⟨1, .arr (.param 0) (Adapter.maybeTy (.param 0))⟩

/-- Each member requests a witness and checker, with no search modes.
Check the stored fields before any program or type model is chosen. -/
structure Checkers (h : Relations g s ms rs) where
  requests : ∀ i, Adapter.HasW ms i ∧ (ms.get i).check.isSome
  noModes : Adapter.NoModes ms
  maybe : MaybeHeader g s
  distinct : (ms.map (·.name.val) ++ List.ofFn (checkerName ms) ++ List.ofFn (ctorName rs)).Nodup
  fresh : ∀ i, g.Vacant (s.key (checkerName ms i)) ∧ s.available (checkerName ms i)
  constructors : ∀ k, g.Vacant (s.key (ctorName rs k)) ∧ s.available (ctorName rs k)
  types : (witnessNames ms).Nodup ∧ ∀ x ∈ witnessNames ms, x ∉ reserved ++ (Adapter.environment s).typeNames
  children : Fin rs.length → List (Fin ms.length)
  calls : ∀ v k, Calls (ps := h.params) (ms := ms) (h.sig v) (rs.get k).premise.val (children k)
  arguments : ∀ k e, e ∈ (rs.get k).args → Ordinary (List.ofFn (memberNames ms)) e.val
  base : h.header.Index
  stable : ∀ v, h.shape v children = h.shape base children
  fixed : Adapter.Polymorphic.Fixed (h.shape base children)
  unambiguous : ∀ v, ((h.header.dicts v).map Prod.fst).Nodup
  body : Fin ms.length → ModeBody h.header
  site : ∀ v i, Qualified.rigidSite (signature h.header (body i)) (domain h.header (body i) v) = checkerSite h v i

namespace Checkers
variable {h : Relations g s ms rs} (m : Checkers h)

abbrev profile (i : Fin ms.length) := signature h.header (m.body i)
abbrev index (i : Fin ms.length) := domain h.header (m.body i)
abbrev layout := Adapter.Polymorphic.layout (h.shape m.base m.children)

theorem fixed_at (v : h.header.Index) : Adapter.Polymorphic.Fixed (h.shape v m.children) :=
  (m.stable v).symm ▸ m.fixed

include m in
/-- Substitution here tests independence. A type parameter cannot
survive as a field of a nullary witness. -/
theorem closed_field (v : h.header.Index) (k : Fin rs.length) (j) :
    (((h.rule v k).locals j).subst (fun _ => (.bool : Ty 0))).subst Fin.elim0 = (h.rule v k).locals j :=
  m.fixed_at v k j

include m in
theorem no_parameter (v : h.header.Index) (k : Fin rs.length) (j) (i : Fin h.params.length) :
    (h.rule v k).locals j ≠ Ty.param i := by
  intro eq; have fixed := m.closed_field v k j
  rw [eq] at fixed; cases fixed

include m in
theorem same_fields (v w : h.header.Index) (k : Fin rs.length) : (h.rule v k).locals = (h.rule w k).locals := by
  have e := Indreln.Generation.Shape.mk.inj ((m.stable v).trans (m.stable w).symm)
  have fields := congrArg Indreln.Generation.Constructor.locals (congrFun (eq_of_heq e.2) k)
  exact eq_of_heq (Indreln.Telescope.mk.inj fields).2

def ctorType (s : Scope) (ms : List Surface.Relation) {n} (r : Indreln.Generation.Constructor n ms.length) : Ty n :=
  let wit := fun i => Adapter.named s.path (Adapter.witnessName ms i)
  Ty.arrows r.locals.types (Ty.arrows (fun j => wit (r.child j)) (wit r.head))

/-- A single closed scheme per rule, with locals followed by child
witnesses in source order. Only the checker has hidden inputs. -/
def ctor (k : Fin rs.length) : Ty 0 := ctorType s ms (m.layout.ctor k)

def publication (_ : Checkers h) : Publication :=
  let pred := h.header.publication (ms.map (·.name.val))
  let ctors := List.ofFn (ctorName rs)
  {pred with
    types := (witnessNames ms).map (Adapter.nullary s.path)
    constructors := ctors
    values := pred.values ++ ctors
    families := pred.families ++ List.ofFn (checkerName ms)}

def publish : Store :=
  let pred := h.header.publish g s (memberNames ms)
  let key := fun i => s.key (checkerName ms i)
  {pred with
    values := ((List.finRange rs.length).map fun k => (s.key (ctorName rs k), ⟨0, m.ctor k⟩)) ++ pred.values
    numeric := ((List.finRange ms.length).map fun i => .signature (key i) (m.profile i)) ++ pred.numeric
    rigidModes := ((List.finRange ms.length).map key) ++ pred.rigidModes}

end Checkers
end Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid
