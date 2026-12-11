module

public import Silmaril.Logic.Lem.Numeric.Shallow.Standard
public import Silmaril.Logic.Lem.Datatype.Operators.Transport

import Silmaril.Proofs.Logic.Lem.Numeric.Shallow.Forward

/-! # Pointwise and whole-family semantics of forwarded source definitions -/

public section
namespace Silmaril.Logic.Lem.Numeric
open Elaboration (Frame Scope Namespace Job bindingRhs publicNames)
open Shallow (FamilyValue)
variable {w : Frame} {ns : Namespace} {e : Surface.ExprNode} {sig : Source.Signature} {T : Core.TypeModel}
    (u : Adapter.Forward w ns e sig) (M : @Core.Model (Vector.types T) w.frag)

/-- The compiled identity reference has the complete native denotation
of the selected family, including sizes absent from the erased arrow. -/
theorem Adapter.Forward.denote :
    sig.scheme.denote M u.ref.expr = u.family.denote M :=
  Proofs.denote u M

/-- Abstract over precisely the written binders and apply the original
symbol in order. The result equals the contracted reference for every
admitted assignment, including partial and nullary forwarding. -/
theorem Adapter.Forward.eval_eta (ν : Assignment sig.params.sizes.length)
    (ok : Satisfies sig.scheme.ranges ν) (δ : Core.TyEnv sig.params.types.length) :
    letI := Vector.types T
    ∃ (ds : List sig.params.Ty) (b : sig.params.Ty), ds.length = u.binders.length ∧
      ∃ eq : sig.scheme.body.erase ν = Core.Ty.arrows (fun i => (ds.get i).erase ν) (b.erase ν),
        HEq (sig.scheme.denote M u.ref.expr ν ok δ)
          (Core.Curried.curry δ _ _ (Core.Curried.uncurry δ _ _
            (Eq.ndrec (motive := Core.Val δ) (M _ (u.family.symbol ν ok) δ) eq))) :=
  Proofs.eval_eta u M ν ok δ

variable {t : Surface.Target} {ss : Elaboration.Sources} (d : Standard.Linked t ss)

/-- Every unsigned numeric installation without open size annotations
is a forward. Both canonical symbols are present in the *final* world
and agree as entire functions at the unchanged, inhabited profile. -/
theorem forwarded {s l ts binding pub x rhs path}
    (job : Job.install s ⟨l, .value (.plain ts binding)⟩ pub ∈ d.development.files.jobs)
    (family : pub.families ≠ []) (shape : bindingRhs binding = some (x, rhs))
    (unsigned : s.familySpecs.lookup x.val = none) (bare : (Adapter.freeParams rhs).sizes = [])
    (key : (publicNames d.development.exports).Resolves path (s.key x.val)) :
    let hd := d.development.files.extension.types_eq.trans d.prepared.vectors.symm
    ∃ (sig : Source.Signature) (u : Adapter.Forward d.development.world.frame s.visible rhs.val sig)
      (v : FamilyValue d.development path sig.profile),
      (∃ ν, Satisfies sig.scheme.ranges ν) ∧ v.key = s.key x.val ∧ u.key ≠ v.key ∧
      v.atModel hd = u.family.denote (d.development.world.runtimeAt hd) :=
  Proofs.forwarded d job family shape unsigned bare key

/-- Newly advertised markers are exactly the published primary
keys. Each is an exclusive typed family after successful linking. -/
theorem family_markers {s decl pub} (job : Job.install s decl pub ∈ d.development.files.jobs) :
    let new := pub.families.map s.key
    (s.install pub decl.val).exports.symbols.families = new ++ s.exports.symbols.families ∧
    (s.install pub decl.val).visible.symbols.families = new ++ s.visible.symbols.families ∧
    ∀ k ∈ new, d.development.world.lookup k = none ∧ ∃ f, d.development.world.familyAt k = some f :=
  Proofs.family_markers d job

end Silmaril.Logic.Lem.Numeric
