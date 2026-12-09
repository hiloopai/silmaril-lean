module

public import Silmaril.SSA.Sail.Source.Defs

/-! # Proofs for source annotation resolution, typing and erasure -/

public section

namespace Silmaril.Proofs.SSA.Sail.Source

open Silmaril.Sail.Source

variable {k : Nat} {ρ : Valuation k} {Γ : List Sail.Source.Ty} {e : Expr k} {a : TyExpr k} {t : Sail.Source.Ty}

theorem resolve_sound (h : resolve ρ a = some t) : Resolves ρ a t := by
  induction a generalizing t with
  | bit => cases h; exact .bit
  | bool => cases h; exact .bool
  | atom n => cases h; exact .atom n
  | vector b n d a ih =>
    simp only [resolve] at h
    split at h
    · rename_i pos
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .vector b n d ⟨_, pos⟩ (by dsimp; omega) (ih hu)
    · contradiction

theorem resolve_complete (h : Resolves ρ a t) : resolve ρ a = some t := by
  induction h with
  | bit | bool | atom => rfl
  | vector b n d w hw _ ih => simp [resolve, hw, w.property, ih]

theorem infer_sound (h : infer ρ Γ e = some t) : HasType ρ Γ e t := by
  induction e generalizing t with
  | var i => exact .var h
  | bit b => cases h; exact .bit b
  | bool b => cases h; exact .bool b
  | int n => cases h; exact .int n
  | sizeof n => cases h; exact .sizeof n
  | singleton d x ih =>
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .singleton d (ih hu)
  | index v i iv ii =>
    simp only [infer] at h
    split at h <;> try contradiction
    rename_i s u a hv hi
    split at h <;> try contradiction
    cases h
    exact .index (iv hv) (ii hi) ‹_›
  | slice v i j iv ii ij =>
    simp only [infer] at h
    split at h <;> try contradiction
    rename_i s u a b hv hi hj
    split at h <;> try contradiction
    cases h
    exact .slice (iv hv) (ii hi) (ij hj) ‹_›
  | concat x y ix iy =>
    simp only [infer] at h
    split at h <;> try contradiction
    rename_i s u r v hx hy
    split at h <;> try contradiction
    rename_i ok
    obtain ⟨hd, rfl⟩ := ok
    cases h
    exact .concat (ix hx) (iy hy) hd
  | ascribe x a ix =>
    simp only [infer] at h
    split at h <;> try contradiction
    rename_i u hx
    split at h <;> try contradiction
    cases h
    exact .ascribe (ix hx) (resolve_sound ‹_›)

theorem infer_complete (h : HasType ρ Γ e t) : infer ρ Γ e = some t := by
  induction h with
  | var h => exact h
  | bit | bool | int | sizeof => rfl
  | singleton d _ ih => simp [infer, ih]
  | index _ _ ok iv ii => simp [infer, iv, ii, ok]
  | slice _ _ _ ok iv ii ij => simp [infer, iv, ii, ij, ok]
  | concat _ _ hd ix iy => simp [infer, ix, iy, hd]
  | ascribe _ ha ix => simp [infer, ix, resolve_complete ha]

theorem erase_hasType (x : Typed ρ Γ t) : HasType ρ Γ x.erase t := by
  induction x with
  | var i h => exact .var h
  | bit b => exact .bit b
  | bool b => exact .bool b
  | int n => exact .int n
  | sizeof n => exact .sizeof n
  | singleton d _ ih => exact .singleton d ih
  | index _ _ ok iv ii => exact .index iv ii ok
  | slice _ _ _ ok iv ii ij => exact .slice iv ii ij ok
  | concat _ _ hd ix iy => exact .concat ix iy hd
  | ascribe _ _ ha ix => exact .ascribe ix ha

theorem exists_typed (h : HasType ρ Γ e t) : ∃ x : Typed ρ Γ t, x.erase = e := by
  induction h with
  | var h => exact ⟨.var _ h, rfl⟩
  | bit b => exact ⟨.bit b, rfl⟩
  | bool b => exact ⟨.bool b, rfl⟩
  | int n => exact ⟨.int n, rfl⟩
  | sizeof n => exact ⟨.sizeof n, rfl⟩
  | singleton d _ ih =>
    obtain ⟨x, rfl⟩ := ih
    exact ⟨.singleton d x, rfl⟩
  | index _ _ ok iv ii =>
    obtain ⟨v, rfl⟩ := iv
    obtain ⟨i, rfl⟩ := ii
    exact ⟨.index v i ok, rfl⟩
  | slice _ _ _ ok iv ii ij =>
    obtain ⟨v, rfl⟩ := iv
    obtain ⟨i, rfl⟩ := ii
    obtain ⟨j, rfl⟩ := ij
    exact ⟨.slice v i j ok, rfl⟩
  | concat _ _ hd ix iy =>
    obtain ⟨x, rfl⟩ := ix
    obtain ⟨y, rfl⟩ := iy
    exact ⟨.concat x y hd, rfl⟩
  | ascribe _ ha ix =>
    obtain ⟨x, rfl⟩ := ix
    exact ⟨.ascribe x _ ha, rfl⟩

variable {Δ : List (TyExpr k)}

theorem ctx_sound (h : Δ.mapM (resolve ρ) = some Γ) : ResolvesCtx ρ Δ Γ := by
  induction Δ generalizing Γ with
  | nil => cases h; exact .nil
  | cons a Δ ih =>
    cases ht : resolve ρ a <;> cases hΓ : Δ.mapM (resolve ρ) <;>
      simp [List.mapM_cons, ht, hΓ] at h
    subst Γ
    exact .cons (resolve_sound ht) (ih hΓ)

theorem ctx_complete (h : ResolvesCtx ρ Δ Γ) : Δ.mapM (resolve ρ) = some Γ := by
  induction h with
  | nil => rfl
  | cons ha _ ih => simp [List.mapM_cons, resolve_complete ha, ih]

theorem check_iff : check ρ Δ e a = true ↔ ChecksAt ρ Δ e a := by
  constructor
  · intro h
    unfold check at h
    split at h <;> try contradiction
    rename_i Γ t hΓ ht
    exact ⟨Γ, t, ctx_sound hΓ, infer_sound (of_decide_eq_true h), resolve_sound ht⟩
  · rintro ⟨Γ, t, hΓ, he, ht⟩
    simp [check, ctx_complete hΓ, infer_complete he, resolve_complete ht]

theorem checkMembers_iff (values : List Int) (Δ : List (TyExpr 1)) (e : Expr 1) (a : TyExpr 1) :
    checkMembers values Δ e a = true ↔ HasTypeUnder [.member 0 values] Δ e a := by
  simp only [checkMembers, List.all_eq_true, HasTypeUnder, Entails, List.mem_singleton,
    forall_eq, Constraint.Holds]
  constructor
  · intro h ρ hm
    have hc := check_iff.mp (h (ρ 0) hm)
    have heq : (fun _ => ρ 0) = ρ := funext fun i => congrArg ρ (by omega)
    rwa [heq] at hc
  · intro h n hm
    exact check_iff.mpr (h (fun _ => n) hm)

theorem slice_contains_iff {s : Shape} {i j : Int} (h : s.SliceOK i j) (a : Int) :
    (s.slice i j).Contains a ↔ s.offset i ≤ s.offset a ∧ s.offset a ≤ s.offset j := by
  cases s with
  | mk b n d =>
    cases d <;> simp only [Shape.SliceOK, Shape.Contains, Shape.slice, Shape.offset] at * <;>
      omega

end Silmaril.Proofs.SSA.Sail.Source
