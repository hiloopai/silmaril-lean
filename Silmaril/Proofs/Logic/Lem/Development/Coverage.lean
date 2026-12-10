module

public import Silmaril.Logic.Lem.Development.Coverage.Defs
public import Silmaril.Logic.Lem.Development.Source.Thms
public import Silmaril.Logic.Lem.Development.Primitives.Thms

public section

namespace Silmaril.Logic.Lem.Development.Proofs

open Core
open Elaboration (World Extension)

variable {u v : World} (P : InstallPolicy) (e : Extension u v) (C : Contract u.frag)
  (Q : Set (Interpretation v.frag))

theorem canExtend_image :
    Interpretation.reduct e.hom '' ((follow P e C).admitted ∩ Q) =
      C.admitted ∩ canExtend P e Q := by
  induction e with
  | id | note | replace => exact Set.image_id _
  | add w k s t h =>
    let ds := Elaboration.define t
    change Interpretation.reduct Hom.left '' ((C.define ds).admitted ∩ Q) = _
    rw [define_image]
    ext M
    constructor
    · rintro ⟨_, ⟨⟨N, hn, rfl⟩, hq⟩, rfl⟩
      exact ⟨hn, hq⟩
    · rintro ⟨hm, hq⟩
      exact ⟨_, ⟨⟨M, hm, rfl⟩, hq⟩, rfl⟩
  | install w p h =>
    change Interpretation.reduct Hom.left '' ((C.extend Hom.left (P p)).admitted ∩ Q) = _
    erw [Contract.admitted_extend]
    ext M
    constructor
    · rintro ⟨N, ⟨⟨hn, ha⟩, hq⟩, rfl⟩
      exact ⟨hn, (N.reduct Hom.right).terms, (join_reduct N).symm ▸ ha, (join_reduct N).symm ▸ hq⟩
    · rintro ⟨hm, a, ha, hq⟩
      exact ⟨join M a, ⟨⟨hm, ha⟩, hq⟩, rfl⟩
  | comp a b ia ib =>
    change (Interpretation.reduct a.hom ∘ Interpretation.reduct b.hom) ''
      ((follow P b (follow P a C)).admitted ∩ Q) = _
    rw [Set.image_comp, ib, ia]
    rfl

theorem canExtend_iff (M : (Signature.mk u C).Model) :
    M.val ∈ canExtend P e Q ↔
      ∃ N, (inclusion P e C).reduct N = M ∧ N.val ∈ Q := by
  have he := Set.ext_iff.mp (canExtend_image P e C Q) M.val
  rw [← inclusion_hom P e C] at he
  constructor
  · intro h
    obtain ⟨N, ⟨hn, hq⟩, eq⟩ := he.mpr ⟨M.property, h⟩
    exact ⟨⟨N, hn⟩, Subtype.ext eq, hq⟩
  · rintro ⟨N, eq, hq⟩
    exact (he.mp ⟨N.val, ⟨N.property, hq⟩, congrArg Subtype.val eq⟩).2

theorem bijective_iff : Function.Bijective (inclusion P e C).reduct ↔
    ∀ M ∈ C.admitted, ∃! N, M ∈ canExtend P e {N} := by
  rw [Function.bijective_iff_existsUnique]
  constructor
  · intro h M hm
    obtain ⟨N, eq, uniq⟩ := h ⟨M, hm⟩
    refine ⟨N.val, (canExtend_iff P e C _ ⟨M, hm⟩).mpr ⟨N, eq, rfl⟩, ?_⟩
    intro K hk
    obtain ⟨L, he, rfl⟩ := (canExtend_iff P e C {K} ⟨M, hm⟩).mp hk
    exact congrArg Subtype.val (uniq L he)
  · intro h M
    obtain ⟨N, hn, uniq⟩ := h M.val M.property
    obtain ⟨L, he, rfl⟩ := (canExtend_iff P e C {N} M).mp hn
    exact ⟨L, he, fun K hk =>
      Subtype.ext (uniq K.val ((canExtend_iff P e C _ M).mpr ⟨K, hk, rfl⟩))⟩

theorem fresh_bijective (types : ∀ M ∈ C.admitted, u.types = M.types) :
    Function.Bijective (inclusion freshReference e C).reduct := by
  induction e with
  | id | note | replace | add => exact no_install_bijective _ _ _ rfl
  | install w p h =>
    apply (inclusion freshReference (.install w p h) C).bijective_of_unique
    intro M hm
    have same := types M hm
    exact primitives_unique C _ M hm ⟨same ▸ p.reference, ⟨same, rfl⟩, fun _ ⟨_, eq⟩ => eq.symm⟩
  | comp a b ia ib =>
    refine (ia C types).comp (ib (follow freshReference a C) ?_)
    intro N hn
    have hm := ((inclusion freshReference a C).reduct ⟨N, hn⟩).property
    exact a.types_eq.trans (types _ hm)

theorem disjoint_canExtend :
    Disjoint C.admitted (canExtend P e Q) ↔ Disjoint (follow P e C).admitted Q := by
  rw [Set.disjoint_iff_inter_eq_empty, ← canExtend_image, Set.image_eq_empty,
    Set.disjoint_iff_inter_eq_empty]

theorem all_expansions_iff (ps : Set (Sentence v.frag)) :
    (∀ N : (Signature.mk v (follow P e C)).Model, (∀ p ∈ ps, p.holds N.val) → N.val ∈ Q) ↔
      Disjoint C.admitted (canExtend P e ((Core.plain.room v.frag).modelsOf ps \ Q)) := by
  rw [disjoint_canExtend, Set.disjoint_left]
  exact ⟨fun h N hn bad => bad.2 (h ⟨N, hn⟩ bad.1),
    fun h N hp => Classical.byContradiction fun hn => h N.property ⟨hp, hn⟩⟩

theorem canExtend_append {t : Surface.Target} {fs gs : List Surface.File}
    {reg mid out : Elaboration.Registry} {z : World}
    (a : Elaboration.Files t reg u fs mid v) (b : Elaboration.Files t mid v gs out z)
    (R : Set (Interpretation z.frag)) :
    canExtend P (a.append b).extension R =
      canExtend P a.extension (canExtend P b.extension R) := by
  induction a with
  | nil => rfl
  | cons f rest ih => exact congrArg (canExtend P f.code.extension) (ih b)

end Silmaril.Logic.Lem.Development.Proofs
