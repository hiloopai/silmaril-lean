module

public import Silmaril.Logic.Isabelle.HOL.Native.Optional.Thms
public import Silmaril.Logic.Lem.Library.Structural.Thms
import Silmaril.Proofs.Logic.Lem.ToIsabelle.Maybe

/-! # Native operations on the nominal Maybe.maybe carrier -/

@[expose] public section

namespace Silmaril.Logic.Lem.ToIsabelle.Maybe

open Library.Structural.Maybe (group Value pack unpack view)
open Library.Structural (descriptionScheme)
open Isabelle.HOL.Native
open HOLLight (Carrier Eval)

universe u

variable {D : Core.TypeModel} {old : List Core.TypeCtor} (h : (group old).Realizes D)
  (δ : Core.TyEnv 1) {A B : Carrier.{u}} (i : (δ 0).carrier ↪ A.val)

/-- Equality of two source options is preserved and reflected at each
assignment. The entire target predicate space need not be covered. -/
noncomputable def embed : Value D δ ↪ (A → Carrier.bool.{u}) :=
  ((view h δ).toEmbedding.trans i.optionMap).trans (Optional.embedding A)

theorem embed_pack (o : Option (δ 0).carrier) :
    embed h δ i (pack h δ o) = Optional.rep A (o.map i) :=
  congrArg (fun v => Optional.rep A (Option.map i v)) (Library.Structural.Maybe.unpack_pack h δ o)

theorem case_value {Y : Type} (j : Y → B) (d : Y) (f : (δ 0).carrier → Y)
    (g : A → B) (hf : ∀ x, g (i x) = j (f x)) (o : Value D δ) :
    Optional.cases A B (j d) g (embed h δ i o) = j ((unpack h δ o).elim d f) := by
  change Optional.cases A B _ _ (Optional.rep A ((unpack h δ o).map i)) = _
  rw [Optional.cases_rep]
  cases unpack h δ o with | none => rfl | some x => exact hf x

/-- A full equivalence discharges support by surjectivity. For proper
subsets the condition prevents extra witnesses from spoiling uniqueness. -/
theorem unique_value (p : (δ 0).carrier → Bool) (q : A → Carrier.bool.{u})
    (agree : ∀ x, p x = true ↔ Carrier.Truth (q (i x)))
    (support : ∀ y, Carrier.Truth (q y) → ∃ x, i x = y) :
    Optional.unique A q = embed h δ i (pack h δ (Library.Structural.Description.unique p)) :=
  (Proofs.unique_image i p q agree support).trans (embed_pack h δ i _).symm

variable {sig : HOLLight.Signature} {Γ : List HOLLight.Ty} {N : HOLLight.Model.{u} sig}
  {ρ : HOLLight.TypeValuation.{u}} {ν : HOLLight.FreeEnv N ρ} {η : HOLLight.BoundEnv N ρ Γ}
  {a b : HOLLight.Ty} (ha : a.WellFormed sig.tyOps) (hb : b.WellFormed sig.tyOps)
  (e : (δ 0).carrier ↪ (HOLLight.Value N ρ a).val)
  {s t r : HOLLight.Tm}

theorem nothing_eval :
    Eval N ρ ν η (Optional.noneQuote.{u} (Γ := Γ) ha).term (Optional.predTy a)
      (embed h δ e (pack h δ none)) := by
  rw [embed_pack]
  exact (Optional.noneQuote ha).eval N ρ ν η

theorem just_eval {x : (δ 0).carrier} (ht : Eval N ρ ν η t a (e x)) :
    Eval N ρ ν η (.app (Optional.justQuote.{u} (Γ := Γ) ha).term t) (Optional.predTy a)
      (embed h δ e (pack h δ (some x))) := by
  rw [embed_pack]
  exact ((Optional.justQuote ha).eval N ρ ν η).app ht

/-- The argument order of case_option is default, function, scrutinee. -/
theorem case_eval {Y : Type} (j : Y → HOLLight.Value N ρ b) {d : Y} {f : (δ 0).carrier → Y}
    {g : HOLLight.Value N ρ (.arr a b)} (hf : ∀ x, g (e x) = j (f x)) {o : Value D δ}
    (hs : Eval N ρ ν η s b (j d)) (ht : Eval N ρ ν η t (.arr a b) g)
    (hr : Eval N ρ ν η r (Optional.predTy a) (embed h δ e o)) :
    Eval N ρ ν η (.app (.app (.app (Optional.caseQuote.{u} (Γ := Γ) ha hb).term s) t) r)
      b (j ((unpack h δ o).elim d f)) :=
  case_value h δ e j d f g hf o ▸ ((((Optional.caseQuote ha hb).eval N ρ ν η).app hs).app ht).app hr

open Library.Structural.Description (Realized key)

/-- Resolve Function_extra.THE once. The same layout implements every
assignment. The compared operand may use arbitrary user constants. -/
theorem installed_eval {v : Elaboration.Frame} (ok : Realized v) (c : v.frag.Const descriptionScheme)
    (found : v.lookup key = some ⟨descriptionScheme, c⟩) :
    ∃ (old : List Core.TypeCtor) (layout : (group old).Realizes v.types),
      ∀ (δ : Core.TyEnv 1) (i : (δ 0).carrier ↪ (HOLLight.Value N ρ a).val)
        (p : (δ 0).carrier → Bool) (q : HOLLight.Value N ρ (Optional.predTy a)),
        (∀ x, p x = true ↔ Carrier.Truth (q (i x))) →
        (∀ y, Carrier.Truth (q y) → ∃ x, i x = y) →
        Eval N ρ ν η t (Optional.predTy a) q →
        Eval N ρ ν η (.app (Optional.uniqueQuote.{u} (Γ := Γ) ha).term t) (Optional.predTy a)
          (embed layout (fun _ => δ 0) i (v.runtime descriptionScheme c δ p)) := by
  obtain ⟨k, lay, law⟩ := Proofs.at_key ok c found
  refine ⟨k, lay, fun δ i p q agree support ht => ?_⟩; rw [law]
  exact unique_value lay (fun _ => δ 0) i p q agree support ▸ ((Optional.uniqueQuote ha).eval N ρ ν η).app ht

/-- Unit embeds into bool, where the constantly true predicate has two witnesses. -/
theorem extra_witness :
    ∃ (i : Unit ↪ Carrier.bool.{0}.val) (p : Unit → Bool) (q : Carrier.bool.{0} → Carrier.bool.{0}),
      (∀ x, p x = true ↔ Carrier.Truth (q (i x))) ∧
      Optional.unique Carrier.bool q ≠ Optional.rep Carrier.bool ((Library.Structural.Description.unique p).map i) :=
  Proofs.extra_witness

end Silmaril.Logic.Lem.ToIsabelle.Maybe
