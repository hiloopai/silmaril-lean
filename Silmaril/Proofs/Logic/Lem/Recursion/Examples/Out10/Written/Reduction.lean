module

public import Silmaril.Logic.Lem.Recursion.Examples.Out10.Written.Defs

public section
namespace Silmaril.Logic.Lem.Recursion.Examples.Out10.Written.Proofs
open Core Elaboration Reconstruction Indreln.Source
variable {t : Surface.Target} {p : Standard.Prepared t}
  {w v : World} {s : Scope} {d : Surface.Decl} {pub : Publication}
  (a : Reading p w v s d pub) (f : Extension w v)

private theorem reindexed {T : TypeModel} {F : Fragment} (M : Model F)
    {i j k : Comparison.Profile} (h : i = k) (z : j = k)
    (b : Indreln.Block F i.sig) (c : Indreln.Block F j.sig)
    (same : Comparison.reindex h b = Comparison.reindex z c) :
    (h.trans z.symm ▸ (b.denotes M : Tables T i) : Tables T j) = c.denotes M := by
  cases h; cases z; cases same; rfl

theorem original_eq (M : Interpretation a.before.frag)
    (data : Standard.Denotation.HasData a.before M)
    (lists : @Model.reduct M.types _ _ a.before.lists M.terms = @Lists.model M.types) :
    letI := M.types
    a.original M.terms = a.checked.original.group.linked.block.denotes M.terms := by
  let _ := M.types
  funext δ i
  exact Set.ext fun xs => a.source.derives_iff ⟨data, lists, Expression.Installed.realizes _ _⟩ i xs

theorem facts_eq (M : Interpretation a.before.frag)
    (data : Standard.Denotation.HasData a.before M)
    (lists : @Model.reduct M.types _ _ a.before.lists M.terms = @Lists.model M.types) :
    letI := M.types
    a.facts M.terms = Coverage.Inputs.facts a.batch M.terms := by
  let _ := M.types
  unfold Reading.facts
  rw [original_eq a M data lists]
  exact (reindexed M.terms _ _ _ _ a.checked.identical).trans
    (funext fun δ => (Coverage.Inputs.facts_eq a.batch M data lists δ).symm)

theorem specification_iff (M : Interpretation a.before.frag)
    (Y : @Model M.types (Indreln.Source.Adapter.fragment a.checked.witnesses.group.linked)) :
    a.specification M Y ↔ Coverage.Inputs.specification a.batch M Y := by
  refine ⟨And.left, fun ok => ⟨ok, ?_⟩⟩
  let _ := M.types
  rw [facts_eq a M ok.1 ok.2.1]
  exact ok.2.2.1

theorem realizes_iff (N : Interpretation v.frag) :
    a.realizes f N ↔ Coverage.Inputs.realizes a.batch f N := by
  have same : a.specification = Coverage.Inputs.specification a.batch :=
    funext fun M => funext fun Y => propext (specification_iff a M Y)
  unfold Reading.realizes
  rw [same]
  rfl

theorem operand (i) (ν : (a.plan i).Index) :
    HEq ((a.installation f).trees i ν) (Coverage.clauseTrees a.source (Coverage.locate a.checked.original.group.original i)).2 := by
  have move {x y : Elaboration.Frame} (eq : x = y) (cs : Coverage.ClauseTrees x s.visible a.checked.original.group.rules) k :
      HEq ((eq ▸ cs : Coverage.ClauseTrees y s.visible a.checked.original.group.rules) k).2 (cs k).2 := by cases eq; rfl
  exact (a.clauses.operand a.checked.original.group.original i ν).trans (move a.same.symm _ _)

include f in
theorem no_selector {fs} {b : DevelopmentWith (rules p) p.types fs} (site : Site p b)
    (later : Extension v b.world) :
    letI := a.before.types
    let R : Tables a.before.types (Comparison.profile (block a.checked.symbols)) :=
      a.checked.sourceRules.profile ▸ a.original a.before.runtime
    ¬ ∃ fn : Value a.before.types → Value a.before.types,
      ∀ x, (fun j => if j = 0 then x else fn x) ∈ R Fin.elim0 0 := by
  let _ := a.before.types
  have h := (a.batch.retained f later).laws (fun _ => ⟨Bool, false⟩)
  dsimp only
  erw [original_eq a (Development.runtime a.before) h.data h.lists]
  have casted := reindexed a.before.runtime a.checked.sourceRules.profile rfl
    a.checked.original.group.linked.block (block a.checked.symbols) a.checked.sourceRules.clauses
  erw [casted]
  have no := site.before_no_total a.checked a.same (f.comp later)
  rwa [a.checked.sourceRules.clauses] at no

end Silmaril.Logic.Lem.Recursion.Examples.Out10.Written.Proofs
