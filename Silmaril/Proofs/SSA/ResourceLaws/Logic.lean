module

public import Silmaril.SSA.ResourceLaws.Logic.Defs

/-! New proofs of Neel Krishnaswami's logical characterizations, theory §5.1.
See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.ResourceLaws.Proofs

open Nom SepAlg Ref Silmaril.SSA.FixIgnores
open Silmaril.SSA.AssertionPowerset (wand)
open scoped Pointwise

variable {𝔸 A W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 A] [NomSepAlg 𝔸 W]

private theorem singleton_supported (x : A) :
    Supports (↑(supp (𝔸 := 𝔸) x) : Set 𝔸) ({x} : Set A) := by
  intro π hf
  rw [Set.smul_set_singleton, supp_supports x π hf]

/-- Box is independent of the current resource. -/
theorem box_iff {H : Type} [SepAlg H] (P : Set H) (w : H) :
    w ∈ star Set.univ ({emp} ∩ wand Set.univ P) ↔ P = Set.univ := by
  constructor
  · rintro ⟨_, _, _, ⟨rfl, h⟩, _⟩
    exact Set.eq_univ_of_forall fun x => h x (Set.mem_univ x) x (join_comm (join_emp x))
  · rintro rfl
    exact ⟨w, emp, trivial, ⟨rfl, fun _ _ _ _ => trivial⟩, join_emp w⟩

/-- Finitely supported tests suffice to detect both the result and the remainder. -/
theorem determinate_iff (F : Fam 𝔸 A W) :
    F.Determinate ↔ ∀ (s t : Finset 𝔸) (R T : Set (A × W)),
      Supports (↑s : Set 𝔸) R → Supports (↑t : Set 𝔸) T →
      splitTest F R ∩ splitTest F T ⊆ splitTest F (R ∩ T) := by
  constructor
  · rintro h _ _ _ _ _ _ _ ⟨⟨x, p, g, hp, hg, j⟩, ⟨y, q, u, hq, hu, k⟩⟩
    obtain ⟨rfl, rfl⟩ := h j k hp hq
    exact ⟨x, p, g, hp, ⟨hg, hu⟩, j⟩
  · intro h w g p u q x y j k hp hq
    obtain ⟨_, _, _, _, ⟨a, b⟩, _⟩ := h _ _ _ _ (singleton_supported (x, g))
      (singleton_supported (y, u)) ⟨⟨x, p, g, hp, rfl, j⟩, ⟨y, q, u, hq, rfl, k⟩⟩
    exact Prod.mk.inj ((Set.mem_singleton_iff.mp a).symm.trans b)

/-- Strict exactness is separation by every finitely supported predicate. -/
theorem sexact_iff (P : Set A) :
    P.Subsingleton ↔ ∀ (s : Finset 𝔸) (R : Set A), Supports (↑s : Set 𝔸) R →
      P ⊆ R ∨ P ⊆ Rᶜ := by
  constructor
  · intro h s R _
    by_cases k : ∃ x ∈ P, x ∈ R
    · obtain ⟨x, hp, hr⟩ := k
      exact Or.inl (fun _ hy => h hp hy ▸ hr)
    · exact Or.inr (fun x hp hr => k ⟨x, hp, hr⟩)
  · intro h x hx y hy
    rcases h _ _ (singleton_supported x) with a | a
    · exact (Set.mem_singleton_iff.mp (a hy)).symm
    · exact (a hx rfl).elim

variable {S : Sig} {I : Model 𝔸 S W} {Γ : Ctx S} {B : S.Ty}

/-- The two independent obligations of determinate exhale. -/
theorem determinate_ex (P : Assn I (B :: Γ)) :
    (∀ γ, (P.fam γ).Determinate) ↔ Precise P.ex ∧ ∀ γ, (P.fam γ).Functional := by
  constructor
  · intro h
    refine ⟨?_, fun γ => (h γ).functional⟩
    rintro γ w g p t q _ _ j k ⟨x, hp⟩ ⟨y, hq⟩
    exact ⟨rfl, (h γ (a₁ := x) (a₂ := y) j k hp hq).2⟩
  · rintro ⟨d, f⟩ γ w g p t q x y j k hp hq
    exact ⟨f γ j k hp hq, (d γ (a₁ := .unit) (a₂ := .unit) j k ⟨x, hp⟩ ⟨y, hq⟩).2⟩

theorem precise_meet (P : Assn I Γ) :
    Precise P ↔ ∀ γ (s t : Finset 𝔸) (R T : Set W),
      Supports (↑s : Set 𝔸) R → Supports (↑t : Set 𝔸) T →
      star (P.sat γ) R ∩ star (P.sat γ) T ⊆ star (P.sat γ) (R ∩ T) := by
  constructor
  · rintro d γ _ _ _ _ _ _ _ ⟨⟨p, g, hp, hg, j⟩, ⟨q, u, hq, hu, k⟩⟩
    have e := (d γ (a₁ := .unit) (a₂ := .unit) (join_comm j) (join_comm k) hp hq).2
    exact ⟨p, g, hp, ⟨hg, e.symm ▸ hu⟩, j⟩
  · intro h γ w g p u q _ _ j k hp hq
    obtain ⟨_, _, _, ⟨a, b⟩, _⟩ := h γ _ _ _ _ (singleton_supported g)
      (singleton_supported u) ⟨⟨p, g, hp, rfl, join_comm j⟩, ⟨q, u, hq, rfl, join_comm k⟩⟩
    exact ⟨rfl, (Set.mem_singleton_iff.mp a).symm.trans b⟩

theorem available_iff (Q : Assn I (B :: Γ)) : Q.Avail ↔ Assn.Room .emp Q := by
  exact ⟨fun h γ _ _ g _ _ => h γ g, fun h γ g => h γ emp rfl g g (join_emp g)⟩

/-- The outer wand states that no frame can rule out all refills. -/
theorem room_wand (P : Assn I Γ) (Q : Assn I (B :: Γ)) :
    P.Room Q ↔ ∀ γ, P.sat γ ⊆ wand (wand (Q.ex.sat γ) ∅) ∅ := by
  constructor
  · intro h γ p hp g hg w j
    obtain ⟨x, q, hq, v, k⟩ := h γ p hp g w (join_comm j)
    exact hg q ⟨x, hq⟩ v k
  · intro h γ p hp g w j
    by_contra hf
    exact h γ hp g (by rintro q ⟨x, hq⟩ v k; exact hf ⟨x, q, hq, v, k⟩) w (join_comm j)

/-- The one-name fresh quantifier can use one fresh key or all fresh keys. -/
theorem fresh_exists (P : Assn I (B :: .base I.loc :: Γ)) :
    P.AvailNu ↔ ∀ (γ : I.env Γ) (w : W), ∃ a : 𝔸,
      a ∉ supp (𝔸 := 𝔸) γ ∧ a ∉ supp w ∧
      ∃ x p, p ∈ P.sat ((γ, I.ofName a), x) ∧ ∃ t, Join w p t := by
  constructor
  · intro h γ w
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) γ ∪ supp w)
    simp only [Finset.mem_union, not_or] at ha
    exact ⟨a, ha.1, ha.2, h γ w a ha.1 ha.2⟩
  · intro h γ w b hb hb'
    obtain ⟨a, ha, ha', x, p, hp, t, j⟩ := h γ w
    let π := FinPerm.swap a b
    have eg : π • γ = γ := smul_eq_of_fixes_supp fun _ h =>
      FinPerm.swap_apply_of_ne_of_ne (fun e => ha (e ▸ h)) (fun e => hb (e ▸ h))
    have ew : π • w = w := smul_eq_of_fixes_supp fun _ h =>
      FinPerm.swap_apply_of_ne_of_ne (fun e => ha' (e ▸ h)) (fun e => hb' (e ▸ h))
    have ex := P.smul_mem π _ _ hp
    change π • p ∈ P.sat ((π • γ, π • I.ofName a), π • x) at ex
    rw [eg, ← I.ofName_smul, FinPerm.swap_apply_left] at ex
    exact ⟨_, _, ex, _, ew ▸ NomSepAlg.join_smul π j⟩

omit [Infinite 𝔸] in
/-- Induction over finitely supported predicates detects well-foundedness of
a pure supported relation. Each resource is tested separately. -/
theorem wf_tests (ρ : A → A → Prop) (D : Finset 𝔸)
    (hs : ∀ (π : FinPerm 𝔸), (∀ i ∈ D, π i = i) → ∀ x y, ρ (π • x) (π • y) ↔ ρ x y) :
    WellFounded ρ ↔ ∀ (s : Finset 𝔸) (R : Set (A × W)), Supports (↑s : Set 𝔸) R →
      ∀ w, (∀ y, (∀ x, ρ x y → (x, w) ∈ R) → (y, w) ∈ R) → ∀ x, (x, w) ∈ R := by
  constructor
  · intro h _ _ _ _ step x
    exact h.induction x step
  · intro h
    let R : Set (A × W) := {p | Acc ρ p.1}
    have e : Supports (↑D : Set 𝔸) R := by
      apply supports_set
      rintro π hf ⟨x, w⟩ (hx : Acc ρ x)
      change Acc ρ (π • x)
      induction hx with
      | intro y _ ih =>
        refine Acc.intro _ fun z hz => ?_
        have hy := (hs π hf (π⁻¹ • z) y).mp (by rwa [smul_inv_smul])
        simpa only [smul_inv_smul] using ih _ hy
    exact ⟨h D R e emp (fun x hx => Acc.intro x hx)⟩

end SSA.ResourceLaws.Proofs
