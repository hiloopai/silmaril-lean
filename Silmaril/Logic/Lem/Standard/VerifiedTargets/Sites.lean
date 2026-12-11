module

public import Silmaril.Logic.Lem.Standard.Thms
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.History
public import Silmaril.Logic.Lem.Resolution.Thms
import Silmaril.Proofs.Logic.Lem.Standard.VerifiedTargets.Sites

/-! # From lexical printer sites to the keys retained for native lookup -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets

open Elaboration

/-- Resolve in the scope saved on the job. Fields, modules, types, sorts and
unresolved subjects do not supply value keys. Keep the jobs themselves
for the independent artifact checks. -/
def termKey? : Job → Option Key
  | .install s ⟨l, .directive (.termRep _ .function path ..)⟩ _ =>
    (s.visible.resolve l (components path)).toOption.map Subtype.val
  | _ => none

def retainSites (sites : List Job) : Selection :=
  let keys := sites.filterMap termKey?
  fun k => keys.contains k

theorem retainSites_iff (sites : List Job) (k : Key) :
    retainSites sites k = true ↔ ∃ j ∈ sites, termKey? j = some k := by
  simp [retainSites]

variable {t dst : Surface.Target} {fs : List Surface.File} {ss : Sources}
  {reg : Registry} {w : World} {s : Scope} {l : Surface.Span} {pub : Publication}
  {kind : Surface.Component} {path : Surface.Path} {xs : List Surface.Name} {rep : Surface.TermRep} {k : Key}

theorem termKey_iff :
    termKey? (.install s ⟨l, .directive (.termRep dst .function path xs rep)⟩ pub) = some k ↔
      s.visible.Resolves (components path) k :=
  ⟨fun h => (Option.map_eq_some_iff.mp h).elim fun x hx => hx.2 ▸ x.property,
    fun h => by rw [termKey?, h.resolve l]; rfl⟩

/-- There is a job for every active term representation, and none from
an unselected target. This applies to the build returned by either linker. -/
theorem termJob_iff (b : Build t reg w fs) (owner : Key) :
    (∃ s l pub, s.path = owner ∧
      Job.install s ⟨l, .directive (.termRep dst kind path xs rep)⟩ pub ∈ b.files.jobs) ↔
      InSources fs owner (.directive (.termRep dst kind path xs rep)) ∧ t = dst :=
  Proofs.termJob_iff b owner

/-- Classify a defined representation by its original job. In the
family case `Directives.Linker.Sized.linked` recovers the definition
at that job. For empty function sites use `Build.undefinedSource`. -/
theorem classify (d : Linked t ss)
    (h : Job.install s ⟨l, .directive (.termRep dst kind path xs rep)⟩ pub ∈ d.development.files.jobs)
    (defined : rep ≠ .undefined) :
    let site : Surface.Decl := ⟨l, .directive (.termRep dst kind path xs rep)⟩
    let j := Job.install s site pub
    t = dst ∧
      ((j ∈ d.foreignSites ∧ ∃ w : World, Nonempty (Extension w d.development.world) ∧
          d.prepared.Printer w.frame s site pub) ∨
       (j ∉ d.foreignSites ∧
         ((pub.families = [] ∧ Directives.Linker.Realized t s site.val pub d.development.world) ∨
          ∃ e x, kind = .function ∧ rep = .replacement e ∧ pub = {families := [x]}))) :=
  ⟨((termJob_iff d.development s.path).mp ⟨s, l, pub, rfl, h⟩).2,
   (Classical.em _).imp (fun yes => ⟨yes, d.printer yes⟩) (fun no => ⟨no, d.replacement_cases h defined no⟩)⟩

/-- The two sides are terms in the *final* frame. This is the equation
needed by the backend comparison theorems, for every definition job. -/
theorem definition_job (a : Build t reg w fs) (P : Development.InstallPolicy) (C : Development.Contract w.frag)
    {ns : Namespace} {spec : Option Signature} {rhs : Surface.Expr}
    (job : Job.definition k ns spec rhs ∈ a.files.jobs) :
    ∃ (u : World) (sig : Signature) (b : Checked u ns sig.params [] Fin.elim0 rhs.val sig.result)
      (tail : Extension (u.extend k sig.scheme b.term (Shape.exportKey u ns spec rhs sig)) a.world),
      u.lookup k = none ∧ Admitted u ns rhs.val spec sig b.term ∧
      a.world.lookup k = some ⟨sig.scheme, tail.hom _ (.inr .fresh)⟩ ∧
      ToHOL.equation ((Indreln.Binders.global (F := u.frag.sum (single sig.scheme)) (Sum.inr Single.fresh)).map tail.hom)
        ((b.term.map Core.Hom.left).map tail.hom) ∈ (Development.linked a P C).contract.laws := by
  obtain ⟨u, sig, b, tail, fresh, ok, found, law⟩ := Development.presents P C a job
  refine ⟨u, sig, b, tail, fresh, ok, found, ?_⟩
  erw [ToHOL.equation_map]; exact law

/-- For a wider policy a positive runtime observation transfers by checking
only residual slots. The backward direction needs the runtime as a witness. -/
theorem named_valid_iff {r : Rules} {D : Core.TypeModel} {a : DevelopmentWith r D fs}
    (c : Shallow.NamedClaim a k) (P : Development.InstallPolicy)
    (C : Development.Contract (World.start r D).frag)
    (witness : Development.runtime a.world ∈ (Development.linked a P C).contract.admitted)
    (cover : ∀ N : (Development.linked a P C).Model,
      Development.CoversInstances (reduce a.files.extension (Development.assertion c.claim))
        ((Development.runtime a.world).reduct (includeImports a.files.extension))
        (N.val.reduct (includeImports a.files.extension))) :
    c.Holds ↔ (Development.plain.room (Development.linked a P C)).Entails ∅ (Development.assertion c.claim) :=
  ⟨fun h N _ => holds_of_covers a.files.extension witness N.property _ (cover N)
      ((Development.assertion_iff _ _).mpr h),
   fun h => (Development.assertion_iff _ _).mp (h ⟨_, witness⟩ (fun _ hp => hp.elim))⟩

theorem instance_sound {n d : Nat} (ids : w.Identities) (x : Core.Linked w.frag n d)
    (r : Core.Ref w.frag n) {k : Key} (found : w.lookup k = some ⟨r.scheme, r.sym⟩)
    (ok : instance? ids x = some (k, List.ofFn r.args)) : x = .global r :=
  Proofs.instance_sound ids x r found ok

end Silmaril.Logic.Lem.Standard.VerifiedTargets
