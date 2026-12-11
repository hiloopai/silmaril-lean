module

public import Silmaril.Logic.Lem.Recursion.Spine.Search.Adapter
public import Silmaril.Logic.Lem.Recursion.Spine.Search.Site
public import Silmaril.Logic.Lem.Recursion.Spine.Search.Equality
public import Silmaril.Logic.Lem.Shallow.Targets

/-! # Read the checked search at its lexical installation site -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Search
open Core Elaboration

variable {t : Surface.Target} {r : Elaboration.Rules} {fs : List Surface.File} (p : Standard.Prepared t)
  (b : DevelopmentWith r p.types fs) (name : Elaboration.Key)

structure Linked (p : Standard.Prepared t) (b : DevelopmentWith r p.types fs) (name : Elaboration.Key) where
  before : World
  suffix : Extension before b.world
  decl : Surface.Decl
  scope : Scope
  binding : Source.Binding
  primary : scope.key (Source.name binding) = name
  source : ∃ ts, decl.val = .value (.recursive ts [binding])
  site : Site.inFiles ⟨scope, decl, publication binding, before, suffix⟩ b.files
  installed : Job.install scope decl (publication binding) ∈ b.files.jobs
  origin : Origin p.patterns before.frame scope binding
  checked : origin.premise.Lowered (w := before)
  ref : Shallow.Value b name origin.scheme
  canonical : ref.key = name
  saved : (b.world.bodyAt ref.key).isSome
  compares : ∀ (D : TypeModel) (M : @Model D b.world.frag),
    (ref.saved saved).value M = (origin.plan.body.map suffix.hom).value M

/-- Recheck at the original scope and dictionary cutoff. Compare the
entire mapped search against the saved body after all subsequent jobs. -/
def recover? (inc : Component p.rules r p.types) (hooks : Hooks (some r) p.types) :
    Option (Linked p b name) := do
  let ⟨⟨s, d, pub, w, e⟩, site, job⟩ ← Site.find? name b.files
  let hr := e.rules_eq.symm.trans b.files.extension.rules_eq
  let hd := e.types_eq.symm.trans b.files.extension.types_eq
  match src : d.val with
  | .value (.recursive ts [x]) =>
    if key : s.key (Source.name x) = name ∧ pub = publication x then
      let some m := layout? s.visible x | none
      let go := synthGroup w (hooks.runGroup w hr hd) s.visible [] (m.test.span.stop.offset + 1)
      let .ok ⟨o, h⟩ := check p inc hr hd m go.plain | none
      let some ref := Shallow.value? b name o.scheme | none
      if ok : ref.key = name ∧ (b.world.bodyAt ref.key).isSome then
        let some eq := Directives.Linker.compareBodiesWith b.world.symbolEq (ref.saved ok.2) (o.plan.body.map e.hom) | none
        return ⟨w, e, d, s, x, key.1, ⟨ts, src⟩, key.2 ▸ site, key.2 ▸ job, o, h, ref, ok.1, ok.2, eq.down⟩
      else none
    else none
  | _ => none

namespace Linked
variable {p b name} (l : Linked p b name)

theorem source_active :
    InSources fs l.scope.path l.decl.val ∧ active r.target l.decl.val :=
  ⟨(b.install_origin l.installed).1, (b.install_origin l.installed).2.1⟩

/-- The first successful payload, or the selected point on exhaustion.
Use the carriers and operations of the actual predecessor. -/
def result (δ : TyEnv 0) : @Val 0 l.before.types δ (type l.origin.a l.origin.k l.origin.v) :=
  letI := l.before.types
  fun xs q => (l.origin.plan.scan δ xs q).getD (l.origin.v.denote δ).point

theorem result_iff (δ : TyEnv 0) :
    letI := l.before.types
    ∀ xs q y, l.result δ xs q = y ↔ l.origin.plan.Finds δ q xs y ∨
      ((¬ ∃ z, l.origin.plan.Finds δ q xs z) ∧ y = (l.origin.v.denote δ).point) := by
  intro xs q y
  exact (iff_of_eq (congrArg (· = y) (l.origin.plan.value δ q xs).symm)).trans
    (l.origin.plan.returns δ q xs y)

def equalKeys? : Option (PLift (EqualKeys (w := l.before) l.origin.plan)) :=
  equality? (w := l.before) l.origin.plan (by rw [← l.suffix.rules_eq, b.files.extension.rules_eq]; rfl)

private theorem at_site {w v : World} {D : TypeModel} (e : Extension w v) (h : w.types = D)
    {s : Scheme} (u : Elaboration.Body w.frag s) (δ : TyEnv s.arity) :
    HEq (@Term.value _ D _ _ (v.runtimeAt (e.types_eq.trans h)) (u.map e.hom) δ)
      (@Term.value _ w.types _ _ w.runtime u δ) := by
  subst D
  let _ := w.types
  simp only [Term.value, Term.eval_map, e.runtime_reduct]; rfl

theorem meaning (δ : TyEnv 0) : HEq (l.ref.apply δ) (l.result δ) := by
  have same := (l.ref.saved_eq l.saved δ).symm.trans (congrFun (l.compares _ _) δ)
  have law := at_site l.suffix (l.suffix.types_eq.symm.trans b.files.extension.types_eq)
    (s := l.origin.scheme) l.origin.plan.body δ
  exact (heq_of_eq same).trans (law.trans (heq_of_eq (funext fun xs => funext fun q => l.origin.plan.value δ q xs)))

theorem targets (V : HOL4.FromLem.Family.Vocabulary 0) (stem : String) (δ : TyEnv 0) :
    HEq (l.ref.readIsabelle l.saved δ) (l.result δ) ∧ HEq (l.ref.readHOL4 l.saved V stem δ) (l.result δ) :=
  ⟨(heq_of_eq (l.ref.readIsabelle_eq ..)).trans (l.meaning δ),
   (heq_of_eq (l.ref.readHOL4_eq ..)).trans (l.meaning δ)⟩

end Linked

end Silmaril.Logic.Lem.Recursion.Spine.Search
