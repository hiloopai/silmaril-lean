module

public import Silmaril.Logic.Lem.Development.Coverage.Defs
public import Silmaril.Logic.Lem.Development.Continuation.Thms
import Silmaril.Proofs.Logic.Lem.Development.Coverage

/-! # Model coverage and consequence through mixed Lem histories -/

@[expose] public section

namespace Silmaril.Logic.Lem.Development

open Core
open Elaboration (World Extension Build)

variable {u v : World} (P : InstallPolicy) (e : Extension u v) (C : Contract u.frag)
  (Q : Set (Interpretation v.frag))

/-- Exact reduct image, allowing additional requirements on the final model. -/
theorem canExtend_image :
    Interpretation.reduct e.hom '' ((follow P e C).admitted ∩ Q) =
      C.admitted ∩ canExtend P e Q :=
  Proofs.canExtend_image P e C Q

theorem canExtend_iff (M : (Signature.mk u C).Model) :
    M.val ∈ canExtend P e Q ↔
      ∃ N, (inclusion P e C).reduct N = M ∧ N.val ∈ Q :=
  Proofs.canExtend_iff P e C Q M

theorem admitted_reachable :
    (reachable P e C).admitted = Interpretation.reduct e.hom '' (follow P e C).admitted := by
  rw [← Set.inter_univ (follow P e C).admitted, canExtend_image]
  exact Set.inter_right_comm _ _ _

theorem reachable_subset : (reachable P e C).admitted ⊆ C.admitted :=
  fun _ h => ⟨h.1.1, h.2⟩

theorem surjective_iff : Function.Surjective (inclusion P e C).reduct ↔
    C.admitted ⊆ canExtend P e Set.univ :=
  ⟨fun h M hm => (canExtend_iff P e C _ ⟨M, hm⟩).mpr ((h _).imp fun _ eq => ⟨eq, Set.mem_univ _⟩),
   fun h M => ((canExtend_iff P e C _ M).mp (h M.property)).imp fun _ hn => hn.1⟩

/-- Uniqueness concerns the tables that survive the whole history. -/
theorem bijective_iff : Function.Bijective (inclusion P e C).reduct ↔
    ∀ M ∈ C.admitted, ∃! N, M ∈ canExtend P e {N} :=
  Proofs.bijective_iff P e C

/-- With the fresh-reference specification, every interpretation on
the prepared carriers extends uniquely. The initial contract may vary
the earlier symbols on those carriers. -/
theorem fresh_bijective (types : ∀ M ∈ C.admitted, u.types = M.types) :
    Function.Bijective (inclusion freshReference e C).reduct :=
  Proofs.fresh_bijective e C types

/-- Check all final premise models, including every allowed choice of
implementation. For borrowing, take `Q` to be the reduct image of the
target models satisfying the additional facts jointly. -/
theorem all_expansions_iff (ps : Set (Sentence v.frag)) :
    (∀ N : (Signature.mk v (follow P e C)).Model, (∀ p ∈ ps, p.holds N.val) → N.val ∈ Q) ↔
      Disjoint C.admitted (canExtend P e ((Core.plain.room v.frag).modelsOf ps \ Q)) :=
  Proofs.all_expansions_iff P e C Q ps

/-- A countermodel must realize all premises and falsify the conclusion
in one expansion of one admitted import. -/
theorem entails_iff_no_countermodel (ps : Set (Sentence v.frag)) (q : Sentence v.frag) :
    (plain.room ⟨v, follow P e C⟩).Entails ps q ↔
      Disjoint C.admitted (canExtend P e ((Core.plain.room v.frag).modelsOf ps \ predicate q)) :=
  all_expansions_iff P e C (predicate q) ps

variable {t : Surface.Target} {fs gs : List Surface.File} {reg : Elaboration.Registry}
  (a : Build t reg u fs) (b : Build t a.exports a.world gs)

theorem canExtend_append (R : Set (Interpretation b.world.frag)) :
    canExtend P (a.append b).files.extension R =
      canExtend P a.files.extension (canExtend P b.files.extension R) :=
  Proofs.canExtend_append P a.files b.files R

/-- Reduct onto the prefix is surjective exactly when every admitted model has a
complete continuation through the new files. -/
theorem append_surjective_iff : Function.Surjective (appendEmbedding P C a b).reduct ↔
    (linked a P C).contract.admitted ⊆ canExtend P b.files.extension Set.univ := by
  refine Iff.trans ?_ (surjective_iff P b.files.extension _)
  let f := Set.equivOfEq (congrArg Contract.admitted (append_contract P C a b))
  exact ⟨fun h => h.comp f.symm.surjective, fun h => h.comp f.surjective⟩

end Silmaril.Logic.Lem.Development
