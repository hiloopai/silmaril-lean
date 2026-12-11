module

public import Silmaril.Logic.Lem.ToIsabelle.Variant.Regular.Model
public import Silmaril.Logic.Lem.ToIsabelle.Variant.Thms
public import Silmaril.Logic.Lem.ToIsabelle.Variant.Slots

/-! # The final Isabelle link, including unnamed pattern operations -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Variant.Regular

open Datatype Core Elaboration
open Datatype.Adapter (Schema anchor scheme)

variable {ss : Sources} (d : Standard.Linked .isabelle ss) {g : Schema}

/-- Use Standard's declaration rule at any lexical path. The uniqueness
check excludes indexed groups with the same ordered member names. -/
theorem ofDeclared {ds} (src : Datatype.Adapter.Declared d.prepared.groups d.development.world g.header.modulePath ds)
    (names : (Datatype.Source.inductives ds).map (·.name.val) = g.header.names)
    (same : Variant.Unique d.prepared.groups g) : Variant.Exported d.development.world g :=
  (src.regular names same).elim fun h ops => ⟨h, ops⟩

/-- Complement the shared singleton lookup with a simultaneous declaration
from the checked jobs, including nested modules. Scalar and machine-word
overrides can only own singleton declarations. -/
def simultaneous? (expected : List TypeCtor → Schema) :
    Option {old // Variant.Exported d.development.world (expected old)} := do
  let f ← Library.Structural.findGroup d.prepared.groups expected
  let k := expected f.val
  if unique : Variant.Unique d.prepared.groups k then
    d.development.files.jobs.attach.findSome? fun
      | ⟨.install scope ⟨_, .types (x :: y :: ds)⟩ _, job⟩ =>
        if ok : scope.path = k.header.modulePath ∧
            (Datatype.Source.inductives (x :: y :: ds)).map (·.name.val) = k.header.names
        then some ⟨f.val, by
          have src := (d.development.install_origin job).1
          rw [ok.1] at src
          exact ofDeclared d (d.datatypes src (by simp) (by simp)) ok.2 unique⟩
        else none
      | _ => none
  else none

variable {H : Header} {G : Group H} (h : G.Realizes d.development.world.types)

/-- The final frame includes the same anonymous tests, projections and
build operations used by pattern lowering. -/
def imports : @Pattern.Includes d.development.world.types _ _ d.development.world.runtime h.model :=
  let p := d.prepared
  let owner := (Component.left (a := p.viewRules) (b := Pattern.Linker.rulesWith p.patterns .isabelle p.types) rfl).trans
    (p.casePart (p.syntaxPart p.expressionPart))
  let v := p.views owner d.development.world d.development.files.extension.rules_eq d.development.files.extension.types_eq
  includeThrough v.data.includes (Datatype.Adapter.inclusion h)

def link : Hom G.fragment d.development.world.frag :=
  letI := d.development.world.types
  (imports d h).hom

variable {V : Leaves H} (e : LeafMaps d.development.world.types V)

/-- The value of every pattern primitive at the composed assignment. -/
theorem operation {ν i c a n} (o : G.Op ν i c a) (σ : Fin H.params → Ty n) (δ : TyEnv n) :
    letI := d.development.world.types
    let r := (o.ref σ).map (link d h)
    specialize r δ (Equiv.refl _) (r.eval d.development.world.runtime δ) =
      method h (e ν (params r δ)) o := by
  let _ := d.development.world.types; intro r; erw [specialize_eval, method_eq]
  exact congrFun (congrFun (congrFun (imports d h).agrees _) (.op ν i c o)) _

theorem reduct :
    (expand (Development.runtime d.development.world)).reduct (link d h) =
      ⟨d.development.world.types, table h e⟩ := by
  let _ := d.development.world.types
  change Target.mk _ (encodeTable (@Model.reduct _ _ _ (link d h) d.development.world.runtime)) = _
  rw [link, (imports d h).agrees, table_eq]

/-- Satisfaction for all Pure judgments over this table, including
judgments outside the image of the Lem compiler. -/
theorem judgment_iff (q : Judgment G.fragment) :
    (q.map (link d h)).holds (expand (Development.runtime d.development.world)) ↔
      q.holds ⟨d.development.world.types, table h e⟩ := by
  rw [← reduct d h e]; exact plain.sat_map _ _ _

theorem linked_iff (q : Sentence G.fragment) :
    (translate q).holds ⟨d.development.world.types, table h e⟩ ↔
      (q.map (link d h)).holds (Development.runtime d.development.world) := by
  rw [← judgment_iff, ← translate_map, satisfaction, restrict_expand]

variable {w : World} (E : Variant.Exported w g) {i : g.header.Index} {c : g.group.Tag i}
  {x : String} (name : (g.group.body i).constructorName c = some x)

include name in
/-- Published ordinary constructors can have different identities from
the unnamed operations. Their values agree at the entire scheme. -/
theorem published (size : g.header.lengths = 0) {z : w.frag.Const (scheme g.group i c)}
    (found : w.lookup (g.header.modulePath ++ [x]) = some ⟨_, z⟩)
    (δ : TyEnv g.header.params) {W : g.header.Atom → Type} (a : ∀ t, g.header.values w.types anchor δ t ≃ W t) :
    letI := w.types
    ∀ xs, coordinates E.layout a (.member i) (Curried.uncurry δ _ _ (w.runtime _ z δ) xs) =
      ctor g.group W i c (args E.layout a i c xs) :=
  fun xs => (congrArg _ (E.atSymbol size name found δ xs)).trans (make E.layout a i c xs)

include name in
/-- Full specialization including phantom arguments. The returned equation
discharges the operation check in `Variant.slot_iff`. -/
theorem requested {n} (size : g.header.lengths = 0) {z : w.frag.Const (scheme g.group i c)}
    (found : w.lookup (g.header.modulePath ++ [x]) = some ⟨_, z⟩)
    (σ : Fin g.header.params → Ty n) (θ : TyEnv n) {W : g.header.Atom → Type} :
    letI := w.types
    let r := Ref.mk _ z σ
    ∀ (a : ∀ t, g.header.values w.types anchor (params r θ) t ≃ W t),
      specialize r θ (callable E.layout a i c (coordinates E.layout a (.member i)))
        (r.eval w.runtime θ) = ctor g.group W i c := by
  let _ := w.types; intro r a; erw [specialize_eval]; funext ys
  obtain ⟨xs, rfl⟩ := (args E.layout a i c).surjective ys
  erw [callable_apply]; exact published E name size found _ a xs

include name in
/-- Numeric constructor families are specialized logically. This does
not imply acceptance of a numeric parameter by the Isabelle printer. -/
theorem sized (size : g.header.lengths ≠ 0) {W : Leaves g.header} (a : LeafMaps w.types W) :
    letI := w.types
    ∃ f : Pattern.Includes w.runtime E.layout.model,
      w.familyAt (g.header.modulePath ++ [x]) = some ((g.group.ctorFamily i c).map f.hom) ∧
      ∀ ν ok δ, HEq (w.runtime _ (((g.group.ctorFamily i c).map f.hom).symbol ν ok) δ)
        (method E.layout (a ν δ) (i := i) (c := c) .ctor) := by
  let _ := w.types; have op := E.exports i c x name; simp only [Datatype.Adapter.Exports, size, ↓reduceIte] at op
  obtain ⟨f, k⟩ := op; refine ⟨f, k, fun ν ok δ => ?_⟩; erw [method_eq]
  exact (heq_of_eq ((g.group.ctorFamily i c).eval_map f.hom _ _ f.agrees ν ok δ)).trans (g.group.ctorFamily_eval i c E.layout ν ok δ)

end Silmaril.Logic.Lem.ToIsabelle.Variant.Regular
