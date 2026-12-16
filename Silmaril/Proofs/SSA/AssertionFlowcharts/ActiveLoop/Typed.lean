module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.ActiveLoop.Select
public import Silmaril.Proofs.SSA.AssertionFlowcharts.ActiveLoop.Names

public section

namespace Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Proofs

open _root_.SSA

open Ref Nom SepAlg AssertionCompleteness

local notation "I" => ActiveLoop.model
local notation "p" => select ActiveLoop.model.M
variable {Γ : Ctx sig} {l k j j' : sig.LTy}

/-- A threshold allows space for existential ghost witnesses. -/
@[expose] def RegionSame (b : ℕ) (r s : RTm I Γ l .reg) (P : Assn I Γ) : Prop :=
  ∀ γ w, w ∈ P.sat γ → ∀ i, b ≤ i → Small i γ → Same p (r.den γ) (s.den γ) i

@[expose] def LabelSame (b : ℕ) (r s : RTm I Γ l (.lab k)) (M : LTyR I Γ k) : Prop :=
  ∀ γ a w, w ∈ M.at γ a → ∀ i, b ≤ i → Small i γ → Small i a → Same p (r.den γ a) (s.den γ a) i

variable {γ : model.env Γ} {i n : ℕ}

theorem reg_supp (r : RTm I Γ l .reg) (hg : Small i γ) :
    Supports (↑(Finset.range i) : Set ℕ) (r.den γ) :=
  fun π h => r.supports_den γ π (fun x hx => h x (hg hx))

theorem lab_supp (t : RTm I Γ l (.lab k)) {x : model.lab k} (hg : Small i γ) (hx : Small i x) :
    Supports (↑(Finset.range i) : Set ℕ) (t.den γ x) := by
  intro π h
  have eq := t.funSupports_den γ π (fun z hz => h z (hg hz)) x
  exact eq.trans (congrArg _ (smul_eq_of_fixes_supp (fun z hz => h z (hx hz))))

/-- Frame the owned bit to the selected physical bit. The private
names avoid the postcondition. Output names fit below the final clock. -/
theorem post {L : LTyR I Γ l} {P : Set Cell} {w : Cell} {x : model.lab l}
    {c : model.T (model.lab l)} (hg : Small i γ)
    (hs : Supports (↑(Finset.range i) : Set ℕ) c) (hc : model.M.Triple c P (L.post γ))
    (hw : w ∈ P) (q : Path p c i (some x) n) : (L.at γ x).Nonempty ∧ Small n x := by
  obtain ⟨g, hj⟩ := frame w (cell i)
  obtain ⟨B, hd, hb, h⟩ := exits hs q
  obtain ⟨u, _, hu⟩ := hc.exits (LTyR.supports_post _ γ) hw hj h
    (by rw [supp_cell, Finset.empty_union]; exact hd.mono_right hg)
  have hf : model.M.NoInvent := Machine.withGhost_noInvent noInvent w1
  have he := h.supp_subset_union hf hs
  rw [supp_prod, supp_cell, supp_cell, Finset.union_empty, Finset.union_empty] at he
  exact ⟨⟨u, hu⟩, he.trans (Finset.union_subset (Finset.range_mono (mono q)) hb)⟩

theorem small_inl {X Y : Type} [Nominal ℕ X] [Nominal ℕ Y] {x : X} :
    Small i (.inl x : X ⊕ Y) ↔ Small i x := by rw [Small, supp_inl]

theorem small_inr {X Y : Type} [Nominal ℕ X] [Nominal ℕ Y] {y : Y} :
    Small i (.inr y : X ⊕ Y) ↔ Small i y := by rw [Small, supp_inr]

theorem small_val {A} (v : Tm sig .pure Γ A) (hg : Small i γ) : Small i (model.val v γ) :=
  (supp_val v γ).trans hg

theorem small_action (f : sig.EOp) (v : model.ty (sig.etrg f)) : Small i v := by
  cases f
  · rw [Small, Std.supp_punit]; exact Finset.empty_subset _
  · rw [Small, Std.supp_choice]; exact Finset.empty_subset _

theorem ex_witness {A} {P : Assn I (A :: Γ)} {w : Cell} (h : w ∈ P.ex.sat γ)
    (hg : Small i γ) (hi : capacity Γ + width A ≤ i) :
    ∃ x, w ∈ P.sat (γ, x) ∧ Small i x := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨π, he, hp⟩ := fit (supp γ) x hg ((Nat.add_le_add (env_size γ) (size A x)).trans hi)
  have hw : w ∈ P.sat (π • γ, π • x) := P.smul_mem π (γ, x) w hx
  rw [smul_eq_of_fixes_supp he] at hw
  exact ⟨_, hw, hp⟩

/-- Rename the next variant while fixing the current variant, the
ambient environment and the label argument. Equivariance preserves
both the decrease relation and the label guard. -/
theorem variant_witness {O : sig.Ty} {M : LTyR I (O :: Γ) j} {x : model.lab j}
    (D : Finset ℕ) (hd : D ⊆ Finset.range i) (hcard : D.card ≤ width O)
    (hg : Small i γ) (hx : Small i x) (hi : capacity Γ + width j.erase + 2 * width O ≤ i)
    {w : Cell} {v : model.ty O} (hv : w ∈ M.at (γ, v) x) :
    ∃ π : FinPerm ℕ, (∀ z ∈ D, π z = z) ∧ Small i (π • v) ∧ w ∈ M.at (γ, π • v) x := by
  let s := supp (𝔸 := ℕ) γ ∪ supp x
  have bs := (Finset.card_union_le (supp γ) (supp x)).trans (Nat.add_le_add (env_size γ) (size j.erase x))
  have bound : (s ∪ D).card + (supp (𝔸 := ℕ) v).card ≤ i := by
    have := (Finset.card_union_le s D).trans (Nat.add_le_add bs hcard)
    have := size O v
    omega
  obtain ⟨π, he, hp⟩ := fit (s ∪ D) v (Finset.union_subset (Finset.union_subset hg hx) hd) bound
  have h₁ : π • γ = γ := smul_eq_of_fixes_supp (fun z hz =>
    he z (Finset.mem_union_left _ (Finset.mem_union_left _ hz)))
  have h₂ : π • x = x := smul_eq_of_fixes_supp (fun z hz =>
    he z (Finset.mem_union_left _ (Finset.mem_union_right _ hz)))
  have hv' : w ∈ M.at (π • γ, π • v) (π • x) := M.at_smul_mem π _ _ w hv
  rw [h₁, h₂] at hv'
  exact ⟨π, fun z hz => he z (Finset.mem_union_right _ hz), hp, hv'⟩

end Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Proofs
