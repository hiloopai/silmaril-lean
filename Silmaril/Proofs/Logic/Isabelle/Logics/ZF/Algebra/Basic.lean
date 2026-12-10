module

public import Silmaril.Logic.Isabelle.Logics.ZF.Algebra.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.ZF.Algebra

open Silmaril.Logic.Isabelle.Logics.ZF Silmaril.Logic

variable {M : Type*} [Membership M M] (h : SetTheory.ZF M (Fin 4))

theorem not_mem_empty (A : Algebra M) (x : M) : x ∉ A.empty := by
  let P : M → M → Prop := fun _ _ => False
  have hn (y : M) : y ∉ A.image A.empty P := by
    intro hy
    obtain ⟨_, _, hf⟩ := (A.mem_image A.empty P (fun _ _ _ _ h => h.elim) y).1 hy
    exact hf
  rcases A.regular (A.image A.empty P) with he | ⟨y, hy, _⟩
  · exact he ▸ hn x
  · exact (hn y hy).elim

include h

private theorem ext (a b : M) : (∀ x : M, x ∈ a ↔ x ∈ b) → a = b := by
  exact h.ext 0 1 2 (by decide) ![a,b,a,a]

private theorem sep (a : M) (P : M → Prop) : ∃ b : M, ∀ x, x ∈ b ↔ x ∈ a ∧ P x := by
  exact h.sep 0 1 2 (fun ρ => P (ρ 0)) (by decide) (fun _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) (fun _ => a)

private theorem power (a : M) : ∃ b : M, ∀ x : M, x ∈ b ↔ ∀ y : M, y ∈ x → y ∈ a := by
  have hb : ∃ b : M, ∀ x : M, (∀ y : M, y ∈ x → y ∈ a) → x ∈ b :=
    h.pow 0 1 2 3 (by decide) (fun _ => a)
  obtain ⟨b, hb⟩ := hb
  obtain ⟨c, hc⟩ := sep h b (fun x => ∀ y : M, y ∈ x → y ∈ a)
  exact ⟨c, fun x => (hc x).trans ⟨And.right, fun hx => ⟨hb x hx, hx⟩⟩⟩

private theorem bigUnion (a : M) : ∃ b : M, ∀ x : M, x ∈ b ↔ ∃ y : M, y ∈ a ∧ x ∈ y := by
  have hb : ∃ b : M, ∀ x : M, (∃ y : M, x ∈ y ∧ y ∈ a) → x ∈ b :=
    h.un 0 1 2 3 (by decide) (fun _ => a)
  obtain ⟨b, hb⟩ := hb
  obtain ⟨c, hc⟩ := sep h b (fun x => ∃ y : M, y ∈ a ∧ x ∈ y)
  refine ⟨c, fun x => (hc x).trans ⟨And.right, fun hx => ⟨hb x ?_, hx⟩⟩⟩
  exact ⟨hx.choose, hx.choose_spec.symm⟩

variable [Nonempty M]

private theorem image (a : M) (P : M → M → Prop) :
    ∃ b : M, (∀ x ∈ a, ∀ y z, P x y → P x z → y = z) →
      ∀ y, y ∈ b ↔ ∃ x ∈ a, P x y := by
  classical
  by_cases hf : ∀ x ∈ a, ∀ y z, P x y → P x z → y = z
  swap
  · exact ⟨a, fun h' => (hf h').elim⟩
  let R := fun x y => x ∈ a ∧ P x y
  have hr : (∀ x, ∃ y, ∀ z, (∀ _ : M, R x z) → z = y) →
      ∃ b : M, ∀ y, y ∈ b ↔ ∃ x ∈ a, ∀ _ : M, R x y :=
    h.rep 0 1 2 3 (fun ρ => R (ρ 3) (ρ 2)) (by decide) (fun _ => a)
  have hu : ∀ x, ∃ y, ∀ z, (∀ _ : M, R x z) → z = y := by
    intro x
    by_cases hx : ∃ y, R x y
    · exact ⟨hx.choose, fun z hz => hf x (hz a).1 _ _ (hz a).2 hx.choose_spec.2⟩
    · exact ⟨a, fun z hz => (hx ⟨z, hz a⟩).elim⟩
  obtain ⟨b, hb⟩ := hr hu
  exact ⟨b, fun _ y => by simpa [R] using hb y⟩

theorem algebra_nonempty : Nonempty (Algebra M) := by
  classical
  have hi : ∃ I : M, (∃ e ∈ I, ∀ z : M, z ∉ e) ∧
      ∀ y ∈ I, ∃ z ∈ I, ∀ w : M, w ∈ z ↔ w ∈ y ∨ w = y :=
    h.inf2 0 1 2 3 (by decide) (fun _ => Classical.arbitrary M)
  obtain ⟨I, ⟨e, he, he'⟩, hI⟩ := hi
  refine ⟨⟨e, I, fun a => (power h a).choose, fun a => (bigUnion h a).choose,
    fun a P => (image h a P).choose, ext h, fun a b => (power h b).choose_spec a,
    fun a c => (bigUnion h c).choose_spec a, fun a P => (image h a P).choose_spec, he, hI, ?_⟩⟩
  intro a
  by_cases ha : ∃ x : M, x ∈ a
  · exact Or.inr (h.reg 0 1 2 (by decide) (fun _ => a) ha)
  · exact Or.inl (ext h a e fun x => iff_of_false (fun hx => ha ⟨x, hx⟩) (he' x))

end Silmaril.Proofs.Logic.Isabelle.Logics.ZF.Algebra
