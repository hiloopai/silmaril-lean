module

public import Silmaril.Logic.Lem.Development.Definitions.Defs
import Silmaril.Proofs.Logic.Lem.Development.Definitions

/-! # Exact and unique expansion by typed definitions -/

@[expose] public section

namespace Silmaril.Logic.Lem.Development

open Core
open Directives.Inline (extend)

variable {F G : Fragment} (ds : Definitions F G)

theorem body_equation_iff (M : Interpretation F) {s : Scheme} (c : F.Const s)
    (t : Elaboration.Body F s) :
    letI := M.types
    Lem.ToHOL.family.holds M (Lem.ToHOL.equation (Indreln.Binders.global c) t) ↔
      ∀ δ, M.terms s c δ = t.value M.terms δ :=
  Proofs.body_equation_iff M c t

theorem definition_iff (N : Interpretation (F.sum G)) (s : Scheme) (c : G.Const s) :
    letI := N.types
    Lem.ToHOL.family.holds N (definition ds s c) ↔
      N.terms s (.inr c) = ds.model (N.terms.reduct Hom.left) s c :=
  Proofs.definition_iff ds N s c

theorem definitions_iff (N : Interpretation (F.sum G)) :
    N ∈ (definitions ds).admitted ↔ N = extend ds (N.reduct Hom.left) :=
  Proofs.definitions_iff ds N

theorem define_iff (C : Contract F) (N : Interpretation (F.sum G)) :
    N ∈ (C.define ds).admitted ↔
      N.reduct Hom.left ∈ C.admitted ∧ N = extend ds (N.reduct Hom.left) := by
  rw [Contract.define, Contract.admitted_extend, Set.mem_inter_iff, Set.mem_preimage, definitions_iff]

theorem define_image (C : Contract F) :
    (C.define ds).admitted = extend ds '' C.admitted := by
  ext N
  exact (define_iff ds C N).trans
    ⟨fun h => ⟨_, h.1, h.2.symm⟩, fun ⟨M, hm, he⟩ => he ▸ ⟨hm, rfl⟩⟩

theorem define_unique (C : Contract F) (M : Interpretation F) (h : M ∈ C.admitted) :
    ∃! N ∈ (C.define ds).admitted, N.reduct Hom.left = M :=
  ⟨extend ds M, ⟨(define_iff ds C _).mpr ⟨h, rfl⟩, rfl⟩,
    fun N hn => ((define_iff ds C N).mp hn.1).2.trans (congrArg (extend ds) hn.2)⟩

end Silmaril.Logic.Lem.Development
