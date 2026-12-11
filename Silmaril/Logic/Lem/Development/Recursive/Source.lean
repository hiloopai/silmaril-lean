module

public import Silmaril.Logic.Lem.Development.Recursive.Thms
public import Silmaril.Logic.Lem.Development.Source.Thms
public import Silmaril.Logic.Lem.Recursion.Source.Hooks

/-! # Interpreting a checked recursive source group over admitted imports -/

@[expose] public section

namespace Silmaril.Logic.Lem.Development

open Core
open Recursion.Source (Accepted)

variable {w : Elaboration.World} {s : Elaboration.Scope} {bs : List Recursion.Source.Binding}
  {ps : List String} (q : Accepted w s bs ps) (C : Contract w.frag)

/-- The executable bounded expansion itself is admitted by the linked
clause equations, also for groups with ranked forwarding calls. -/
theorem accepted_admitted (M : Interpretation w.frag) (hm : M ∈ C.admitted) :
    (⟨M.types, q.expand M.terms⟩ : Interpretation _) ∈
      (C.extend Hom.left (primitives (solutions q.group))).admitted := by
  rw [Contract.admitted_extend]
  exact ⟨hm, q.expand_valid M.terms, fun _ hp => hp.elim⟩

/-- Any admitted table over an old model is the executable expansion
of that model. Use this equality when applying the source equations. -/
theorem accepted_eq (N : Interpretation (w.frag.sum q.header.sig.fragment))
    (hn : N ∈ (C.extend Hom.left (primitives (solutions q.group))).admitted) :
    N = ⟨N.types, q.expand (N.reduct Hom.left).terms⟩ := by
  have hm := ((Set.ext_iff.mp (C.admitted_extend _ _) N).mp hn).1
  exact (recursive_expansion q.group C _ hm (q.total (N.reduct Hom.left).terms)).unique
    ⟨hn, rfl⟩ ⟨accepted_admitted q C _ hm, rfl⟩

/-- Keep the declared names of the actual installation. Use the group
equations as the fresh table obligation in place of a runtime pin. -/
def acceptedEmbedding (enabled : w.rules.isSome) :
    Embedding ⟨w, C⟩ ⟨q.world, C.extend Hom.left (primitives (solutions q.group))⟩ :=
  step (.install w q.primitives enabled) C _ rfl rfl

theorem accepted_bijective (enabled : w.rules.isSome) :
    Function.Bijective (acceptedEmbedding q C enabled).reduct :=
  (acceptedEmbedding q C enabled).bijective_of_unique
    fun M hm => recursive_expansion q.group C M hm (q.total M.terms)

end Silmaril.Logic.Lem.Development
