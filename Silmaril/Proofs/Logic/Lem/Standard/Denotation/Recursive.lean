module

public import Silmaril.Logic.Lem.Standard.Denotation.Thms
import Silmaril.Logic.Lem.Development.Recursive.Thms
public import Silmaril.Logic.Lem.Recursion.Source.Hooks

namespace Silmaril.Logic.Lem.Standard.Denotation.Proofs
open Core Elaboration Development Recursion.Source

variable {w : World}

public theorem recursive_source {t reg fs ps} (b : Build t reg w fs) (a : CrossTarget.Scheduled.Site b.world)
    (job : a ∈ CrossTarget.Scheduled.sites b.files) (checked : Selected a.before a.scope t a.decl ps)
    {ok : a.before.rules.isSome} (tail : Extension checked.accepted.world a.after)
    (batch : Cut a.install.extension (.id _) ((Extension.install _ checked.accepted.primitives ok).comp tail))
    (P : InstallPolicy) (C : Contract w.frag)
    (supply : ∀ M f, join M f ∈ (P checked.accepted.primitives).admitted →
      (letI := M.types; f = checked.accepted.header.sig.model (checked.accepted.eval M.terms)))
    (N : (linked b P C).Model) {src} (h : src ∈ checked.bindings) :
    let q := checked.accepted
    let post := tail.comp a.suffix
    letI := N.val.types
    q.Defines src ∧
      (∀ i, b.world.lookup (a.scope.key (q.header.names.get i)) = some ((q.header.entry i).map post.hom)) ∧
      (N.val.reduct post.hom).terms = q.expand (N.val.reduct (Hom.left.comp post.hom)).terms := by
  obtain ⟨pre, cut⟩ := site_cut b job
  let q := checked.accepted
  let post := tail.comp a.suffix
  let _ := N.val.types
  let R : PrimitiveRelation _ _ := fun (M : Interpretation a.before.frag) f =>
    letI := M.types
    f = q.header.sig.model (q.eval M.terms)
  have hv := ((cut.inside batch).primitive_iff P C R).mpr (fun M _ f hf _ => supply M f hf) N.val N.property
  refine ⟨q.defines h, fun i => post.lookup (q.lookup i), ?_⟩
  funext s c
  cases c with
  | inl y => rfl
  | inr y => exact congrFun (congrFun hv s) y

end Silmaril.Logic.Lem.Standard.Denotation.Proofs
