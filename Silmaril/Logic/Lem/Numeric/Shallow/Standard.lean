module

public import Silmaril.Logic.Lem.Numeric.Shallow.Application
public import Silmaril.Logic.Lem.Standard.Thms

/-! # From source installation jobs and imports to named native functions -/

public section
namespace Silmaril.Logic.Lem.Shallow
open Elaboration Numeric
variable {t : Surface.Target} {reg : Registry} {w : World} {fs : List Surface.File}
  {b : Build t reg w fs} {path : Key} {p : FamilyProfile}

/-- The typed import and the whole-family projection agree at the
client's exact lists, even for sizes absent from the erased type. -/
theorem FamilyValue.imported (v : FamilyValue b path p) {ns x sizes args a}
    (u : Numeric.Adapter.Imported b.world ns x sizes args a) {T : Core.TypeModel} (hd : b.world.types = T)
    (key : ns.Resolves (components x) v.key) (hs : p.lengths = sizes.length) (ht : p.arity = args.length) :
    letI := T
    let ν := fun i => sizes.get (Fin.cast hs i)
    let τ := fun i => args.get (Fin.cast ht i)
    ∃ ok : Satisfies p.scheme.ranges ν, a = (p.scheme.body.erase ν).subst τ ∧
      HEq (u.term.value (b.world.runtimeAt hd) Fin.elim0)
        (v.atModel hd ν ok (fun i => (τ i).denote Fin.elim0)) := by
  obtain ⟨_, _, ok, ty, eq⟩ := u.atKey hd key v.found
  exact ⟨ok, ty, eq.trans (v.family.denote_at _ _ _ _).symm⟩

/-- Uncurry a named qualified family for arbitrary lexical dictionaries.
The required realization is furnished by the qualified binding rule. -/
theorem FamilyValue.qualified {T prior scope x rhs} {i : Numeric.Adapter.Constrained.Site prior}
    (q : Numeric.Adapter.Constrained.Body i scope x rhs) (v : FamilyValue b path q.sig.lower.profile)
    (hd : prior.types = Vector.types T) (hv : b.world.types = Vector.types T)
    (m : Numeric.Adapter.Realization (prior.runtimeAt hd) q.sig.lower.scheme q.term (b.world.runtimeAt hv))
    (found : b.world.familyAt v.key = some m.family) :
    q.sig.uncurry (v.atModel hv) = q.denote hd :=
  (congrArg q.sig.uncurry (v.realized hv m found)).trans (q.uncurry_denote hd)

/-- Identify a named whole family from a model inclusion at its canonical key. -/
theorem FamilyValue.ofIncludes {F T} {M : @Core.Model T F} {g : Family F}
    (v : FamilyValue b path g.profile) (hd : b.world.types = T)
    (f : @Pattern.Includes T _ _ (b.world.runtimeAt hd) M)
    (found : letI := T; b.world.familyAt v.key = some (g.map f.hom)) :
    v.atModel hd = g.denote M := by
  let _ := T
  let u : FamilyValue b path g.profile := ⟨v.key, v.resolves, (g.map f.hom).hom, found⟩
  exact (v.atModel_eq u hd rfl).trans (congrArg g.denote f.agrees)

/-- A sized nominal constructor is the same native family as in
the original datatype model, also after conservative extensions. -/
theorem FamilyValue.constructor {prior : World} {H : Datatype.Header} {G : Datatype.Group H}
    {law : G.Realizes prior.types} {i : H.Index} {tag : G.Tag i} {name}
    (v : FamilyValue b path (G.ctorFamily i tag).profile) (e : Extension prior b.world)
    (key : v.key = H.modulePath ++ [name]) (exposed : Datatype.Adapter.ExposesFamily prior.frame law i tag name) :
    letI := prior.types
    v.atModel e.types_eq = (G.ctorFamily i tag).denote law.model := by
  let _ := prior.types
  obtain ⟨f, found, _⟩ := Datatype.Adapter.ExposesFamily.after e exposed
  exact v.ofIncludes e.types_eq f (key.symm ▸ found)

theorem FamilyValue.later {gs other} (v : FamilyValue b path p) {b' : Build t reg w gs}
    (e : Extension b.world b'.world) (u : FamilyValue b' other p) (key : v.key = u.key) :
    u.apply = v.apply := by
  let lifted : FamilyValue b' other p := ⟨u.key, u.resolves, v.hom.comp e.hom, key ▸ e.family v.found⟩
  exact (u.apply_eq lifted rfl).trans ((v.family.denote_map e.hom _).trans
    (congrArg v.family.denote (e.runtimeAt_reduct b.files.extension.types_eq)))

end Silmaril.Logic.Lem.Shallow

namespace Silmaril.Logic.Lem.Numeric
open Elaboration (Scope World Frame Job Key publicNames bindingRhs)
open Shallow (FamilyValue)
variable {t : Surface.Target} {ss : Elaboration.Sources} (d : Standard.Linked t ss)

/-- An independently checked body in the original lexical namespace.
Both cases identify the actual canonical publication at the complete
profile. The mixed body binds the declared dictionaries in order. -/
inductive Published (path : Key) (s : Scope) (x : String) (rhs : Surface.Expr) : Prop where
  | plain (w : Frame) (b : Adapter.Body w s.visible rhs (s.familySpecs.lookup x))
      (hd : w.types = Vector.types d.prepared.types)
      (v : FamilyValue d.development path b.sig.profile) :
      Adapter.agreesWithSpec s x b.sig → v.key = s.key x →
      v.atModel (d.development.files.extension.types_eq.trans d.prepared.vectors.symm) =
        b.sig.scheme.denote (w.runtimeAt hd) b.checked.term → Published path s x rhs
  | qualified (w : World) (i : Adapter.Constrained.Site w) (b : Adapter.Constrained.Body i s x rhs)
      (hd : w.types = Vector.types d.prepared.types)
      (v : FamilyValue d.development path b.sig.lower.profile) :
      v.key = s.key x →
      v.atModel (d.development.files.extension.types_eq.trans d.prepared.vectors.symm) =
        b.sig.lower.scheme.denote (w.runtimeAt hd) b.term → Published path s x rhs

theorem Published.of_plain {s : Scope} {x rhs path w} (key : (publicNames d.development.exports).Resolves path (s.key x))
    (h : Adapter.Defines d.prepared.types w s x rhs d.development.world.frame) : Published d path s x rhs := by
  let _ := Vector.types d.prepared.types
  obtain ⟨_, _, _, b, hd, _, agrees, i, found⟩ := h
  exact .plain w b hd ⟨_, key, i.hom, found⟩ agrees rfl i.denote

theorem Published.of_qualified {s : Scope} {x rhs path w} {i : Adapter.Constrained.Site w}
    (key : (publicNames d.development.exports).Resolves path (s.key x))
    (h : Adapter.Constrained.Defines d.prepared.types i s x rhs d.development.world.frame) :
    Published d path s x rhs := by
  let _ := Vector.types d.prepared.types
  obtain ⟨_, _, _, b, hd, _, m, found⟩ := h
  exact .qualified w i b hd ⟨_, key, m.hom, found⟩ rfl m.denote

/-- Every public numeric binding in the standard linker has a
whole-function equation. No assumption about executing an instance. -/
theorem published {s l ts binding pub x rhs path}
    (job : Job.install s ⟨l, .value (.plain ts binding)⟩ pub ∈ d.development.files.jobs)
    (family : pub.families ≠ []) (shape : bindingRhs binding = some (x, rhs))
    (key : (publicNames d.development.exports).Resolves path (s.key x.val)) :
    Published d path s x.val rhs := by
  obtain ⟨_, _, h, _, body⟩ := d.numeric job family
  cases Option.some.inj (h.symm.trans shape)
  exact body.elim (fun ⟨_, h⟩ => Published.of_plain d key h) (fun ⟨_, _, h⟩ => Published.of_qualified d key h)

end Silmaril.Logic.Lem.Numeric
