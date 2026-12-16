module

public import Silmaril.SSA.AssertionIdeas.Language.Defs

/-! # Source typing, locality and relative completeness on bare heaps -/

public section
namespace Silmaril.Proofs.SSA.AssertionIdeas

open Silmaril.SSA.AssertionIdeas Silmaril.SSA.AssertionPowerset
open _root_.SSA _root_.SSA.SepAlg

universe u
variable {H : Type u} [SepAlg H] {S : Sig} {C : Spec H S}
  {Γ : Ctx S} {L : S.LTy} {K : S.CTy} {G : C.Schemas} {t s : LTm S Γ L K}
  {U : C.Refine Γ K} {Q : C.Refine Γ (.lab L)}

/-- The original hypotheses suffice for the port's framed operation rule. -/
theorem specs_valid (loc : ∀ f a, Local (C.impl.eop f a))
    (ok : ∀ f a e, (C.contract f a).pre e ⊆ raw (C.impl.eop f a) ((C.contract f a).post e)) :
    C.Valid := by
  intro f a e
  unfold Triple
  rw [← (local_iff _).mp (loc f a)]
  exact ok f a e

theorem typed_sound (v : C.Valid) (ht : C.Typed t U Q) :
    ∀ γ x, U γ x ⊆ raw (C.run t γ x) (Q γ) := by
  exact fun γ x => (Spec.typed_sound v ht γ x).trans (wp_subset_raw ..)

theorem need_eq_raw (v : C.Valid) (p : C.Precise) (t : LTm S Γ L K)
    (γ : C.Env Γ) (x : C.Arg K) (B : Post H (C.Exit L)) :
    C.need t γ x B = raw (C.run t γ x) B := by
  refine Set.Subset.antisymm ?_ (raw_subset_need p t γ x B)
  rw [need_eq_wp v p]
  exact wp_subset_raw ..

/-- Every term is local, even without a typing or a complete declared spec. -/
theorem run_local (loc : ∀ f a, Local (C.impl.eop f a))
    (t : LTm S Γ L K) (γ : C.Env Γ) (x : C.Arg K) : Local (C.run t γ x) := by
  let D := saturated C
  have v : D.Valid := fun _ _ _ => Set.Subset.rfl
  have p : D.Precise := by
    intro f a B h hh
    change h ∈ raw (C.impl.eop f a) B at hh
    erw [(local_iff _).mp (loc f a)] at hh
    refine ⟨B, {emp}, ⟨h, emp, hh, rfl, join_emp _⟩, ?_⟩
    rintro y b ⟨a, _, m, rfl, j⟩
    rwa [join_func j (join_emp a)]
  let δ := D.restore (C.forget γ)
  have same : C.run t γ x = D.run t δ x := by
    erw [Spec.run_eq_erased, Spec.run_eq_erased]
    unfold Spec.erased δ
    erw [Spec.forget_restore]
    cases K <;> rfl
  erw [same, local_iff]
  exact fun B => (need_eq_raw v p t δ x B).symm.trans (need_eq_wp v p t δ x B)

theorem typed_iff_raw (v : C.Valid) (p : C.Precise) :
    C.Typed t U Q ↔ ∀ γ x, U γ x ⊆ raw (C.run t γ x) (Q γ) := by
  simp only [Spec.Typed, Spec.der_iff, need_eq_raw v p]

/-- Full λ_lab, arbitrary exit records, all predicates and the Ext rule. -/
theorem targetD (v : C.Valid) (p : C.Precise) (g : C.Models G) :
    Derives C G t s U Q ↔ Relative C t s U Q := by
  constructor
  · rintro (d | ⟨ht, hs, test⟩) γ x
    · exact unframe (Spec.proves_sound v g d γ x)
    · refine equation_iff_tests.mpr ⟨typed_sound v ht γ x, typed_sound v hs γ x, fun h hh z => ?_⟩
      have hx := Set.ext_iff.mp (test γ x z) h
      simpa only [need_eq_raw v p, Set.mem_inter_iff, hh, true_and, raw,
        Set.mem_ofPred_eq, excluding, Prod.mk.eta] using hx
  · intro e
    refine .ext ((typed_iff_raw v p).mpr fun γ x => (e γ x).left)
      ((typed_iff_raw v p).mpr fun γ x => (e γ x).right) ?_
    intro γ x z
    rw [need_eq_raw v p, need_eq_raw v p]
    ext h
    by_cases m : h ∈ U γ x
    · simp only [Set.mem_inter_iff, m, true_and, raw, Set.mem_ofPred_eq, (e γ x).agrees m]
    · simp only [Set.mem_inter_iff, m, false_and]

/-- The four heap specifications discharge all primitive assumptions. -/
theorem heap_complete (D : HeapTheory.Data) [DecidableEq D.Loc] [Infinite D.Loc]
    {Δ : Ctx D.sig} {M : D.sig.LTy} {B : D.sig.CTy} {r r' : LTm D.sig Δ M B}
    {P : D.spec.Refine Δ B} {R : D.spec.Refine Δ (.lab M)} :
    Derives D.spec (HeapTheory.Law D) r r' P R ↔ Relative D.spec r r' P R := by
  exact targetD (HeapTheory.valid D) (HeapTheory.precise D) (HeapTheory.models D)

end Silmaril.Proofs.SSA.AssertionIdeas
