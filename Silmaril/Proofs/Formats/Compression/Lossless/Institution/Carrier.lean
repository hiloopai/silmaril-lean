module

public import Silmaril.Formats.Compression.Lossless.Institution.Carrier.Defs
public import Silmaril.Formats.Compression.Lossless.Analysis.Aggregate.Thms

public section

namespace Silmaril.Proofs.Formats.Compression.Lossless.Institution.Carrier

open CategoryTheory
open Silmaril.Formats.Compression.Lossless
open Silmaril.Formats.Compression.Lossless.Analysis
open Silmaril.Formats.Compression.Lossless.CarrierInst

theorem psat_map_iff {A B : MSig} (f : A ⟶ B) (M : PModel B) (φ : Sen A) :
    PSat M (Sen.map f φ) ↔ PSat (M.reduct f) φ := by
  unfold PSat Sen.map PModel.reduct
  rw [below_map_iff]
  have : (fun x => B.size (f.map x)) = A.size := funext f.preserves
  rw [this]
  rfl

theorem Sen.map_id {A : MSig} (φ : Sen A) : Sen.map (𝟙 A) φ = φ := by
  obtain ⟨P, p, q⟩ := φ
  change (List.map (fun x : A.Carrier × Nat => (x.1, x.2)) P, p, q) = (P, p, q)
  simp

theorem Sen.map_comp {A B C : MSig} (f : A ⟶ B) (g : B ⟶ C) (φ : Sen A) :
    Sen.map (f ≫ g) φ = Sen.map g (Sen.map f φ) := by
  obtain ⟨P, p, q⟩ := φ
  simp [Sen.map, Law.map, List.map_map]
  intros
  rfl

theorem psat_compresses_iff {A : MSig} (M : PModel A) (P : Law A.Carrier) :
    PSat M (compresses P) ↔
      Covers M.enc P ∧ 0 < weightedSize A.size P ∧ weightedEncoded M.enc P < weightedSize A.size P := by
  simp [PSat, AggregateBelow]

theorem covers_domainLaw {A : MSig} (enc : A.Carrier → Option Bytes) (P : Law A.Carrier) :
    Covers enc (domainLaw enc P) := fun _ he _ => (List.mem_filter.mp he).2

theorem domainLaw_sums {A : MSig} (enc : A.Carrier → Option Bytes) :
    ∀ P : Law A.Carrier, Covers enc P →
      weightedEncoded enc (domainLaw enc P) = weightedEncoded enc P ∧
        weightedSize A.size (domainLaw enc P) = weightedSize A.size P
  | [], _ => ⟨rfl, rfl⟩
  | e :: P, cov => by
    have ih := domainLaw_sums enc P (fun e' he' pos => cov e' (List.mem_cons_of_mem _ he') pos)
    unfold domainLaw weightedEncoded weightedSize at ih ⊢
    by_cases h : (enc e.1).isSome = true
    · simp [h, ih.1, ih.2]
    · have zero : e.2 = 0 := by
        apply Classical.byContradiction
        intro ne
        exact h (cov e (List.mem_cons_self ..) (Nat.pos_of_ne_zero ne))
      simp [h, ih.1, ih.2, zero]

theorem psatOnDomain_iff_of_covers {A : MSig} (M : PModel A) {P : Law A.Carrier} (cov : Covers M.enc P)
    (p q : Nat) : PSatOnDomain M (P, p, q) ↔ PSat M (P, p, q) := by
  obtain ⟨he, hs⟩ := domainLaw_sums M.enc P cov
  unfold PSatOnDomain PSat AggregateBelow
  simp only [he, hs]
  exact ⟨fun h => ⟨cov, h.2⟩, fun h => ⟨covers_domainLaw _ _, h.2⟩⟩

theorem domainLaw_total {A : MSig} (enc : A.Carrier → Bytes) (P : Law A.Carrier) :
    domainLaw (fun x => some (enc x)) P = P := by
  simp [domainLaw]

theorem psatOnDomain_total_iff {A : MSig} (T : TModel A) (φ : Sen A) : PSatOnDomain T.toPModel φ ↔ TSat T φ := by
  unfold PSatOnDomain TSat PSat TModel.toPModel
  simp only [domainLaw_total]

end Silmaril.Proofs.Formats.Compression.Lossless.Institution.Carrier
