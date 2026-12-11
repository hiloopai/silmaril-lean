module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Preservation
public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Ranges
public import Silmaril.Logic.Lem.Numeric.Shallow.Standard

/-! # The direct source meaning of an actual published Standard family -/

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning
open Elaboration (Frame World Key Scope Job bindingRhs publicNames)
open Shallow (FamilyValue)

/-- Dictionary prefixes preserve every written numeric obligation. -/
theorem qualified_admits_iff {ns lookup src} {q : Adapter.Constrained.Signature}
    (h : q.Specifies ns lookup src) (ν : Assignment q.plain.params.sizes.length) :
    Satisfies q.lower.scheme.ranges ν ↔
      ∀ r ∈ (src.quant.getD ⟨[], [], []⟩).ranges, rangeHolds (named q.plain.params.sizes ν) r := by
  have exactRanges := admits_iff h.1 ν
  cases src with | mk quant _ => cases quant <;> exact exactRanges

variable {target : Surface.Target} {ss : Elaboration.Sources} (d : Standard.Linked target ss)

/-- The right hand side of each equation interprets original syntax.
The family in the final world is selected by its full profile and
canonical key. Qualified exports are observed at arbitrary dictionaries. -/
inductive Public (path : Key) (s : Scope) (x : String) (rhs : Surface.Expr) : Prop where
  | plain {w : Frame} {sig : Signature} (u : Plain w s.visible sig)
      (hd : w.types = Vector.types d.prepared.types) (v : FamilyValue d.development path sig.profile) :
      u.source = rhs → Adapter.agreesWithSpec s x sig →
      (∀ scope ty, s.familySpecs.lookup x = some (scope, ty) → SpecifiesIn scope ty sig) →
      v.key = s.key x →
      v.atModel (d.development.files.extension.types_eq.trans d.prepared.vectors.symm) = plainValue hd u →
      Public path s x rhs
  | qualified {w : World} (i : Adapter.Constrained.Site w) {b : Adapter.Constrained.Scope w}
      {q : Adapter.Constrained.Signature} (u : Qualified b q)
      (hd : w.types = Vector.types d.prepared.types) (v : FamilyValue d.development path q.lower.profile) :
      u.source = rhs → b.visible = s.visible → b.ctx = (i.inventory s.visible).context → b.table = i.table →
      (∃ ns ty, s.familySpecs.lookup x = some (ns, ty) ∧ q.Specifies ns (i.lookup ns) ty) →
      s.pendingFamilies.lookup x = some q.lower → v.key = s.key x →
      q.uncurry (v.atModel (d.development.files.extension.types_eq.trans d.prepared.vectors.symm)) =
        qualifiedValue hd (qualifiedData i hd) u → Public path s x rhs

variable {s : Scope} {x : String} {rhs : Surface.Expr} {path : Key}

private theorem Public.of_plain {w : Frame} (b : Adapter.Body w s.visible rhs (s.familySpecs.lookup x))
    (hd : w.types = Vector.types d.prepared.types) (v : FamilyValue d.development path b.sig.profile)
    (profile : Adapter.agreesWithSpec s x b.sig) (key : v.key = s.key x)
    (law : v.atModel (d.development.files.extension.types_eq.trans d.prepared.vectors.symm) =
      b.sig.scheme.denote (w.runtimeAt hd) b.term) : Public d path s x rhs := by
  obtain ⟨u, src, value⟩ := Meaning.plain b hd
  exact .plain u hd v src profile (fun _ _ h => b.specifies h) key (law.trans value.symm)

private theorem Public.of_qualified {w : World} {i : Adapter.Constrained.Site w}
    (b : Adapter.Constrained.Body i s x rhs) (hd : w.types = Vector.types d.prepared.types)
    (v : FamilyValue d.development path b.sig.lower.profile) (key : v.key = s.key x)
    (law : v.atModel (d.development.files.extension.types_eq.trans d.prepared.vectors.symm) =
      b.sig.lower.scheme.denote (w.runtimeAt hd) b.term) : Public d path s x rhs := by
  obtain ⟨u, src, value⟩ := Meaning.qualified b hd
  exact .qualified i u hd v src b.context.1 b.context.2.1 b.context.2.2 b.declared b.pending key
    ((congrArg b.sig.uncurry law).trans value.symm)

/-- Linker success, job membership, the source binding and an exported
spelling suffice. There is no hypothesis about a proposed body or value. -/
theorem published {l ts binding pub name}
    (job : Job.install s ⟨l, .value (.plain ts binding)⟩ pub ∈ d.development.files.jobs)
    (family : pub.families ≠ []) (shape : bindingRhs binding = some (name, rhs))
    (key : (publicNames d.development.exports).Resolves path (s.key name.val)) :
    Public d path s name.val rhs := by
  cases Numeric.published d job family shape key with
  | plain _ b hd v a k val => exact Public.of_plain d b hd v a k val
  | qualified _ _ b hd v k val => exact Public.of_qualified d b hd v k val

/-- Retrieve a public, source-defined family through its exported spelling.
An external symbol alone has no defining RHS to return. -/
@[expose] def publicSource? (path : Key) :
    Option {rhs : Surface.Expr // ∃ s x, Public d path s x rhs} := do
  let some k := ((publicNames d.development.exports).resolve default path).toOption | none
  d.development.files.jobs.attach.findSome? fun j =>
    match eq : j.val with
    | .install s ⟨l, .value (.plain ts b)⟩ pub =>
      match shape : bindingRhs b with
      | some (name, rhs) =>
        if keep : pub.families ≠ [] ∧ k.val = s.key name.val then
          have h : Job.install s ⟨l, .value (.plain ts b)⟩ pub ∈ d.development.files.jobs := eq ▸ j.property
          some ⟨rhs, s, name.val, published d h keep.1 shape (keep.2 ▸ k.property)⟩
        else none
      | none => none
    | _ => none

end Silmaril.Logic.Lem.Numeric.Source.Meaning
