module

public import Silmaril.Logic.Lem.Standard.Denotation.Thms
public import Silmaril.Logic.Lem.Development.Recursive.Thms
public import Silmaril.Logic.Lem.Recursion.Source.Hooks
import Silmaril.Proofs.Logic.Lem.Standard.Denotation.Recursive

/-! # Recomputing checked recursive Lem groups at variable imports -/

public section
namespace Silmaril.Logic.Lem.Standard.Denotation
open Core Elaboration Development Recursion.Source

variable {w u z : World} {ns : Scope} {bs : List Binding} {ps : List String} (q : Accepted u ns bs ps)

/-- An executable construction of the unique fresh table for this particular rule.
The rank check works independently of the preceding interpretation. -/
theorem recursive_table (M : Interpretation u.frag) (a : @Model M.types q.header.sig.fragment) :
    letI := M.types
    solutions q.group M a ↔ a = q.header.sig.model (q.eval M.terms) := by
  let _ := M.types
  exact ⟨fun h => (solutions_unique q.group M (q.total M.terms)).unique h (q.expand_valid M.terms),
    fun eq => eq.symm ▸ q.expand_valid M.terms⟩

private theorem valid (M : Interpretation q.world.frag) :
    q.group.Valid M.terms ↔ solutions q.group (M.reduct Hom.left) (M.reduct Hom.right).terms :=
  iff_of_eq (congrArg (fun N : Interpretation q.world.frag => q.group.Valid N.terms) (join_reduct M).symm)

/-- Clause validity in *all* final models is equivalent to rebuilding
the recursive table at each surviving old interpretation. -/
theorem Cut.recursive_iff (P : InstallPolicy) (C : Contract w.frag)
    {e : Extension w z} {pre : Extension w u} {ok : u.rules.isSome} {post : Extension q.world z}
    (cut : Cut e pre ((Extension.install u q.primitives ok).comp post)) :
    (∀ N ∈ (follow P e C).admitted, q.group.Valid (N.reduct post.hom).terms) ↔
    ∀ M ∈ (follow P pre C).admitted, ∀ a, join M a ∈ (P q.primitives).admitted →
      join M a ∈ canExtend P post Set.univ →
        (letI := M.types; a = q.header.sig.model (q.eval M.terms)) := by
  have h := cut.primitive_iff P C (solutions q.group)
  exact ⟨fun g M hm a ha hs => (recursive_table q M a).mp (h.mp (fun N hn => (valid q _).mp (g N hn)) M hm a ha hs),
    fun g N hn => (valid q _).mpr (h.mpr (fun M hm a ha hs => (recursive_table q M a).mpr (g M hm a ha hs)) N hn)⟩

/-- For a selected installation using the checked group batch, each
original clause or list case has its source equation in the *actual*
reduct. This uses the same clauses as `Accepted.defines`. -/
theorem recursive_source {t reg fs ps} (b : Build t reg w fs) (a : CrossTarget.Scheduled.Site b.world)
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
      (N.val.reduct post.hom).terms = q.expand (N.val.reduct (Hom.left.comp post.hom)).terms :=
  Proofs.recursive_source b a job checked tail batch P C supply N h

end Silmaril.Logic.Lem.Standard.Denotation
