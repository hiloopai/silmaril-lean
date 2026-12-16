module

public import Silmaril.SSA.ExpressionReflection.Inhabitation.Defs
import Mathlib.Order.Zorn

/-! A maximal consistent collection of assumptions determines inhabitation. -/

public section

namespace SSA.ExpressionReflection.Proofs

variable {S : Sig} {Γ Δ : Ctx S} {A B : S.Ty}

private theorem var_mem (x : Var Γ A) : A ∈ Γ := by
  induction x with
  | z => exact .head _
  | s _ ih => exact .tail _ ih

private theorem mem_var (h : A ∈ Γ) : Nonempty (Var Γ A) := by
  induction h with
  | head => exact ⟨.z⟩
  | tail _ _ ih => exact ih.map Var.s

private noncomputable def embed (h : Γ ⊆ Δ) : Ren Γ Δ :=
  fun _ x => Classical.choice (mem_var (h (var_mem x)))

private def Fits (H : Set S.Ty) (Γ : Ctx S) : Prop := ∀ A ∈ Γ, A ∈ H

private def Consistent (H : Set S.Ty) : Prop := ∀ Γ, Fits H Γ → Possible Γ

private theorem fits_append {H : Set S.Ty} (h : Fits H Γ) (k : Fits H Δ) :
    Fits H (Γ ++ Δ) :=
  fun A e => (List.mem_append.mp e).elim (h A) (k A)

private theorem exists_max (h : Possible Γ) :
    ∃ H : Set S.Ty, Fits H Γ ∧ Maximal Consistent H := by
  apply zorn_subset_nonempty {H | Consistent H} _ {A | A ∈ Γ}
  · rintro Δ k ⟨v⟩
    exact h ⟨v.ren (embed (fun {_} e => k _ e))⟩
  · intro c hc chain ne
    refine ⟨⋃₀ c, ?_, fun H hH => Set.subset_sUnion_of_mem hH⟩
    have aux : ∀ Δ, Fits (⋃₀ c) Δ → ∃ H ∈ c, Fits H Δ := by
      intro Δ k
      induction Δ with
      | nil =>
        obtain ⟨H, hH⟩ := ne
        exact ⟨H, hH, by simp [Fits]⟩
      | cons A Δ ih =>
        obtain ⟨H, hH, hA⟩ := k A (.head _)
        obtain ⟨G, hG, hΔ⟩ := ih fun B e => k B (.tail _ e)
        rcases chain.total hH hG with le | le
        · exact ⟨G, hG, by simpa [Fits] using And.intro (le hA) hΔ⟩
        · exact ⟨H, hH, by simpa [Fits] using And.intro hA (fun B e => le (hΔ B e))⟩
    intro Δ k
    obtain ⟨H, hH, k⟩ := aux Δ k
    exact hc hH Δ k

private theorem refute {H : Set S.Ty} (m : Maximal Consistent H) (h : A ∉ H) :
    ∃ Γ, Fits H Γ ∧ Nonempty (Tm S .pure (A :: Γ) .zero) := by
  classical
  have bad : ¬ Consistent (insert A H) :=
    fun k => h (m.2 k (Set.subset_insert A H) (Set.mem_insert A H))
  unfold Consistent Possible at bad
  push Not at bad
  obtain ⟨Γ, k, ⟨v⟩⟩ := bad
  let Δ := Γ.filter (· ∈ H)
  refine ⟨Δ, ?_, ⟨v.ren (embed ?_)⟩⟩
  · intro B e
    simpa using (List.mem_filter.mp e).2
  · intro B e
    rcases k B e with rfl | f
    · exact .head _
    · exact .tail _ (List.mem_filter.mpr ⟨e, by simp [f]⟩)

private theorem closed {H : Set S.Ty} (m : Maximal Consistent H)
    (k : Fits H Γ) (v : Tm S .pure Γ A) : A ∈ H := by
  by_contra h
  obtain ⟨Δ, d, ⟨w⟩⟩ := refute m h
  apply m.1 _ (fits_append k d)
  exact ⟨.let_ (v.ren (embed fun {_} e => List.mem_append_left _ e))
    (w.ren (embed fun {_} e => List.mem_append_right _ e).lift)⟩

private theorem prime {H : Set S.Ty} (m : Maximal Consistent H)
    (s : Ty.sum A B ∈ H) : A ∈ H ∨ B ∈ H := by
  by_contra h
  obtain ⟨Γ, k, ⟨v⟩⟩ := refute m (fun e => h (.inl e))
  obtain ⟨Δ, d, ⟨w⟩⟩ := refute m (fun e => h (.inr e))
  have t : Fits H (.sum A B :: (Γ ++ Δ)) := by simpa [Fits] using And.intro s (fits_append k d)
  exact m.1 _ t ⟨.case (.var .z)
    (v.ren (embed fun {_} e => List.Mem.tail _ (List.mem_append_left _ e)).lift)
    (w.ren (embed fun {_} e => List.Mem.tail _ (List.mem_append_right _ e)).lift)⟩

private theorem one {H : Set S.Ty} {A} (h : A ∈ H) : Fits H [A] := by simpa [Fits] using h

/-- Every possible context has an inhabitation assignment, even for an
infinite signature with pure instructions into empty or sum types. -/
theorem exists_support (h : Possible Γ) :
    ∃ H : Support S, ∀ ⦃A : S.Ty⦄ (_ : Var Γ A), H.has A := by
  obtain ⟨H, k, m⟩ := exists_max h
  let D : Support S := {
    has := (· ∈ H)
    unit := closed m k .unit
    zero := fun e => m.1 _ (one e) ⟨.var .z⟩
    prod := fun A B => ⟨fun e =>
      ⟨closed m (one e) (.letpair (.var .z) (.var (.s .z))),
       closed m (one e) (.letpair (.var .z) (.var .z))⟩,
      fun e => closed m (fits_append (one e.1) (one e.2)) (.pair (.var .z) (.var (.s .z)))⟩
    sum := fun A B => ⟨prime m, fun e => e.elim
      (fun l => closed m (one l) (.inl (.var .z))) (fun r => closed m (one r) (.inr (.var .z)))⟩
    pop := fun p e => closed m (one e) (.pop p (.var .z)) }
  exact ⟨D, fun A x => k A (var_mem x)⟩

theorem support_nonempty (H : Support S) (X : S.Base → Type) (A : S.Ty) :
    Nonempty (A.interp (H.base X)) ↔ H.has A := by
  induction A with
  | base b => exact ⟨fun ⟨x⟩ => x.1.down, fun e => ⟨⟨⟨e⟩, none⟩⟩⟩
  | unit => exact ⟨fun _ => H.unit, fun _ => ⟨()⟩⟩
  | zero => exact ⟨fun ⟨x⟩ => (nomatch x), fun e => (H.zero e).elim⟩
  | prod A B l r =>
    rw [H.prod, ← l, ← r]
    exact ⟨fun ⟨a,b⟩ => ⟨⟨a⟩, ⟨b⟩⟩, fun ⟨⟨a⟩, ⟨b⟩⟩ => ⟨a,b⟩⟩
  | sum A B l r =>
    rw [H.sum, ← l, ← r]
    exact ⟨fun ⟨v⟩ => v.elim (fun a => .inl ⟨a⟩) (fun b => .inr ⟨b⟩),
      fun e => e.elim (fun ⟨a⟩ => ⟨.inl a⟩) (fun ⟨b⟩ => ⟨.inr b⟩)⟩

end SSA.ExpressionReflection.Proofs
