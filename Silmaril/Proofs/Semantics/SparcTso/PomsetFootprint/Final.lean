module

public import Silmaril.Semantics.SparcTso.PomsetFootprint.Defs
public import Silmaril.Semantics.SparcTso.Footprint.Thms

/-!
# Proofs: the final global state of a footstep (Cor. 3.16)

For every footstep `(σ, τ)` of `⟦P⟧_Λ`, `τ(x)` is the last global write to `x`
in `Λ`: `τ↾Loc = β(Λ↾A_w)`. No hypothesis `Λ ∈ Γ(P)` is needed. Consequently the
condition `τ₁ ⇑ τ₂` of `Par` is redundant, and every event of `P` occurs in `Λ`.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint

open Silmaril.Semantics Silmaril.Semantics.SparcTso Pomset BState Footstep

universe u v w

variable {Loc : Type v} {Val : Type w}

theorem lastWrite_append [DecidableEq Loc] (L₁ L₂ : List (Loc × Val)) (x : Loc) :
    lastWrite (L₁ ++ L₂) x = (lastWrite L₂ x).or (lastWrite L₁ x) := by
  induction L₁ with
  | nil => simp [lastWrite]
  | cons p L ih =>
    obtain ⟨y, w⟩ := p
    simp only [List.cons_append, lastWrite, ih, Option.or_assoc]

theorem globalWrites_append {P : Pomset.{u} (Act Loc Val)} (Λ₁ Λ₂ : List (Slot P)) :
    globalWrites (Λ₁ ++ Λ₂) = globalWrites Λ₁ ++ globalWrites Λ₂ :=
  List.filterMap_append

theorem globalWrites_map_inr {P : Pomset.{u} (Act Loc Val)} (L : List (Loc × Val)) :
    globalWrites (L.map (Sum.inr : Loc × Val → Slot P)) = L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨y, w⟩ := p
    simp only [globalWrites, List.map_cons, List.filterMap_cons] at ih ⊢
    rw [ih]; rfl

theorem globalWrites_map_lift {P : Pomset.{u} (Act Loc Val)} (D : P.E → Prop)
    (Λ : List (Slot (P.induced D))) : globalWrites (Λ.map (Slot.lift D)) = globalWrites Λ := by
  simp only [globalWrites, List.filterMap_map]
  refine List.filterMap_congr fun x _ => ?_
  rcases x with a | w <;> rfl

theorem globalWrites_parProj {P : Pomset.{u} (Act Loc Val)} (D : P.E → Prop)
    (Λ : List (Slot P)) : globalWrites (Λ.filterMap (Slot.parProj D)) = globalWrites Λ := by
  simp only [globalWrites, List.filterMap_filterMap]
  refine List.filterMap_congr fun x _ => ?_
  rcases x with a | w
  · by_cases h : D a
    · simp only [Slot.parProj, h, dite_true, Option.bind_some]; rfl
    · simp only [Slot.parProj, h, dite_false]
      cases hl : P.label a <;> simp [Slot.globalWrite, Slot.label, hl]
  · rfl

/-- The writes of a single action. -/
def actWrites : Act Loc Val → List (Loc × Val)
  | .write y v => [(y, v)]
  | _ => []

theorem globalWrite_inl {P : Pomset.{u} (Act Loc Val)} (e : P.E) :
    ((Slot.globalWrite (.inl e : Slot P)).toList) = actWrites (P.label e) := by
  cases hl : P.label e <;> simp [Slot.globalWrite, Slot.label, hl, actWrites]

variable [DecidableEq Loc]

theorem act_final {a : Act Loc Val} {f : Footstep Loc Val} (hf : f ∈ a.footprint) (x : Loc) :
    f.2 (.glob x) = lastWrite (actWrites a) x := by
  cases a with
  | read y v => rcases hf with rfl | ⟨n, rfl⟩ <;> rfl
  | bufWrite y v => obtain ⟨_, _, rfl⟩ := hf; rfl
  | write y v =>
    obtain ⟨_, _, _, rfl⟩ := hf
    simp only [BState.union, gl, bf, actWrites, lastWrite]
    by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h]
  | skip => rcases hf with rfl; rfl

theorem fp_final {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} {s : Footstep Loc Val}
    (h : FP P Λ s) (x : Loc) : s.2 (.glob x) = lastWrite (globalWrites Λ) x := by
  induction h with
  | act P e he L₁ L₂ s hs =>
    obtain ⟨_, ⟨a, ha, f, hf, -, rfl⟩, b, hb, -, rfl⟩ := hs
    have hW : globalWrites (L₁.map Sum.inr ++ (Sum.inl e : Slot P) :: L₂.map Sum.inr) =
        L₁ ++ (actWrites (P.label e) ++ L₂) := by
      rw [globalWrites_append, globalWrites_map_inr, ← globalWrite_inl]
      simp only [globalWrites, List.filterMap_cons]
      have := globalWrites_map_inr (P := P) L₂
      simp only [globalWrites] at this
      cases Slot.globalWrite (Sum.inl e : Slot P) <;> simp [this]
    rw [hW, lastWrite_append, lastWrite_append, ← act_final hf x,
      ← ((mem_envFp_iff _ _).1 ha).2.2.2 x, ← ((mem_envFp_iff _ _).1 hb).2.2.2 x]
    simp [Footstep.seq, BState.upd_apply, Option.or_assoc]
  | seq P D _ Λ₁ Λ₂ s₁ s₂ _ _ _ ih₁ ih₂ =>
    rw [globalWrites_append, globalWrites_map_lift, globalWrites_map_lift, lastWrite_append,
      ← ih₁, ← ih₂]
    simp [Footstep.seq, BState.upd_apply]
  | par P D _ Λ s₁ s₂ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    rw [globalWrites_parProj] at ih₁ ih₂
    change (s₁.2 (.glob x)).or (s₂.2 (.glob x)) = _
    rw [ih₁, ih₂]
    cases lastWrite (globalWrites Λ) x <;> rfl

/-- Footsteps of two pomsets under environments with the same global writes and
empty final buffers have consistent final states. -/
theorem compat_final {P Q : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} {M : List (Slot Q)}
    {s t : Footstep Loc Val} (hs : FP P Λ s) (ht : FP Q M t)
    (hW : globalWrites Λ = globalWrites M) (zs : Zeta s.2) (zt : Zeta t.2) :
    Compat s.2 t.2 := by
  intro l a b ha hb
  cases l with
  | glob x =>
    rw [fp_final hs x, hW, ← fp_final ht x, hb] at ha
    exact (Option.some.inj ha).symm
  | buf x => rw [zs x a ha, zt x b hb]

/-- `Par` without its `τ₁ ⇑ τ₂` premise, which `compat_final` derives. -/
theorem fp_par_of_zeta (P : Pomset.{u} (Act Loc Val)) (D : P.E → Prop)
    (hD : ∀ a b, D a → ¬ D b → ¬ P.lt a b ∧ ¬ P.lt b a) (Λ : List (Slot P))
    (s₁ s₂ : Footstep Loc Val) (h₁ : FP (P.induced D) (Λ.filterMap (Slot.parProj D)) s₁)
    (h₂ : FP (P.induced fun e => ¬ D e) (Λ.filterMap (Slot.parProj _)) s₂)
    (z₁ : Zeta s₁.1) (z₁' : Zeta s₁.2) (z₂ : Zeta s₂.1) (z₂' : Zeta s₂.2)
    (c : Compat s₁.1 s₂.1) : FP P Λ (union s₁.1 s₂.1, union s₁.2 s₂.2) :=
  FP.par P D hD Λ s₁ s₂ h₁ h₂ z₁ z₁' z₂ z₂' c
    (compat_final h₁ h₂ (by rw [globalWrites_parProj, globalWrites_parProj]) z₁' z₂')

theorem fp_mem {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} {s : Footstep Loc Val}
    (h : FP P Λ s) (e : P.E) : .inl e ∈ Λ := by
  induction h with
  | act P a ha L₁ L₂ => rw [ha e]; simp
  | seq P D _ Λ₁ Λ₂ _ _ _ _ _ ih₁ ih₂ =>
    by_cases hD : D e
    · exact List.mem_append_left _ (List.mem_map_of_mem (f := Slot.lift D) (ih₁ ⟨e, hD⟩))
    · exact List.mem_append_right _
        (List.mem_map_of_mem (f := Slot.lift (fun e => ¬ D e)) (ih₂ ⟨e, hD⟩))
  | par P D _ Λ _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    have key : ∀ (S : P.E → Prop) (hS : S e), .inl ⟨e, hS⟩ ∈ Λ.filterMap (Slot.parProj S) →
        .inl e ∈ Λ := by
      intro S hS hm
      obtain ⟨y, hy, hp⟩ := List.mem_filterMap.1 hm
      rcases y with a | w
      · by_cases ha : S a
        · simp [Slot.parProj, ha] at hp
          have h' : (⟨a, ha⟩ : {x // S x}) = ⟨e, hS⟩ := Sum.inl.inj hp
          have hae : a = e := congrArg Subtype.val h'
          rw [← hae]
          exact hy
        · simp only [Slot.parProj, ha, dite_false] at hp
          split at hp <;> simp at hp
      · simp [Slot.parProj] at hp
    by_cases hD : D e
    · exact key D hD (ih₁ ⟨e, hD⟩)
    · exact key _ hD (ih₂ ⟨e, hD⟩)

end Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint
