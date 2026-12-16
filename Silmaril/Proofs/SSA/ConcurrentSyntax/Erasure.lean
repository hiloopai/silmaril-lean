module

public import Silmaril.SSA.ConcurrentSyntax.Defs

/-!
# S1. Erasure, visibility and substitution

Extends Neel Krishnaswami's *ssa-v2*, `notes/concurrent/theorems.md` §6.1.
See `docs/projects/compilers/ssa-concurrent-syntax.md` for scope and attribution.
-/

public section

namespace SSA.ConcurrentSyntax.Proofs

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ Δ : Ctx S} {l k : S.LTy} {P : S.CTy}

variable {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T} {L : LTyR T.parts Γ l}

variable {Ξ : Ctx S}

private theorem lift_thenRen {A : S.Ty} (ρ : PRen Γ Δ) (τ : PRen Δ Ξ) :
    (thenRen ρ τ).lift (A := A) = thenRen ρ.lift τ.lift := by
  funext B x
  cases x with
  | z => rfl
  | s y =>
    simp only [PRen.lift, thenRen]
    cases ρ y <;> rfl

private theorem map_bind {α β γ : Type} (x : Option α) (f : α → Option β) (g : β → γ) :
    (x.bind f).map g = x.bind (fun a => (f a).map g) := by
  cases x <;> rfl

private theorem bind_map {α β γ : Type} (x : Option α) (f : α → β) (g : β → Option γ) :
    (x.map f).bind g = x.bind (fun a => g (f a)) := by
  cases x <;> rfl

private theorem bind_swap {α β γ : Type} (x : Option α) (y : Option β) (f : α → β → Option γ) :
    x.bind (fun a => y.bind (f a)) = y.bind (fun b => x.bind (fun a => f a b)) := by
  cases x <;> cases y <;> rfl

theorem value_pren_comp {A : S.Ty} {ε : Eff} (v : Tm S ε Γ A) (ρ : PRen Γ Δ) (τ : PRen Δ Ξ) :
    v.pren (thenRen ρ τ) = (v.pren ρ).bind (fun u => u.pren τ) := by
  induction v generalizing Δ Ξ <;>
    simp only [Tm.pren, lift_thenRen, *, map_bind, bind_map, Option.bind_assoc, Option.bind_some]
  case var => exact map_bind _ _ _
  all_goals
    apply congrArg (Option.bind _)
    funext a
    rw [bind_swap]
  case case =>
    apply congrArg (Option.bind _)
    funext b
    conv => lhs; arg 2; intro a; rw [bind_swap]
    rw [bind_swap]

theorem label_pren_comp {l : S.LTy} {P : S.CTy} (t : LTm S Γ l P) (ρ : PRen Γ Δ) (τ : PRen Δ Ξ) :
    t.pren (thenRen ρ τ) = (t.pren ρ).bind (fun u => u.pren τ) := by
  induction t generalizing Δ Ξ <;>
    simp only [LTm.pren, lift_thenRen, value_pren_comp, *, map_bind, bind_map, Option.bind_assoc,
      Option.bind_some]
  all_goals
    apply congrArg (Option.bind _)
    funext a
    rw [bind_swap]
  case case =>
    apply congrArg (Option.bind _)
    funext b
    conv => lhs; arg 2; intro a; rw [bind_swap]
    rw [bind_swap]

private theorem allVars {Λ : Ctx S} (t : LTm S Λ l P) :
    t.pren keep = some t := by
  simpa only [LTm.ren_id] using t.pren_ren (Ren.id _) keep (fun _ _ => rfl)

private theorem any_const {α : Type} (x : Option α) (a : Bool) :
    x.any (fun _ => a) = (x.isSome && a) := by cases x <;> rfl

private theorem any_and_left {α : Type} (x : Option α) (f : α → Bool) (a : Bool) :
    x.any (fun b => f b && a) = (x.any f && a) := by cases x <;> rfl

private theorem any_and_right {α : Type} (x : Option α) (f : α → Bool) (a : Bool) :
    x.any (fun b => a && f b) = (a && x.any f) := by cases x <;> simp

theorem visible_eq (t : CTm T Γ l P) (ρ : PRen Γ Δ) :
    visible t ρ = (t.erase.bind fun u => u.pren ρ).isSome := by
  induction t generalizing Δ <;>
    simp only [visible, CTm.erase, LTm.pren, Option.bind_none, Option.bind_some, Option.isSome_some,
      Option.isSome_none, Option.isSome_map, *, bind_map, Option.bind_assoc, ← label_pren_comp]
  all_goals
    simp only [Option.isSome_bind, Option.isSome_map, any_const, any_and_left, any_and_right,
      Bool.and_assoc]

theorem erasable_iff (t : CTm T Γ l P) : erasable t = true ↔ ∃ u, t.erase = some u := by
  rw [erasable, visible_eq]
  cases t.erase <;> simp [allVars]

theorem erase_subst {t : CTm T Γ l P} {v : LTm S Γ l P}
    (h : t.erase = some v) (σ : Subst Γ Δ) :
    (t.subst σ).erase = some (v.subst σ) := by
  induction t generalizing Δ <;>
    simp only [CTm.erase, Option.some.injEq, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      LTm.pren_str_eq_some_iff, reduceCtorEq] at h
  all_goals obtain ⟨a, ha, b, hb, rfl⟩ := h
  all_goals
    simp_all only [Option.some.injEq, forall_eq', CTm.subst, LTm.subst, CTm.erase, LTm.wk_subst_lift, LTm.pren_str_wk,
      Option.bind_some, Option.map_some]

theorem erase_ren {t : CTm T Γ l P} {v : LTm S Γ l P}
    (h : t.erase = some v) (ρ : Ren Γ Δ) :
    (t.ren ρ).erase = some (v.ren ρ) := by
  simpa only [CTm.subst_ofRen, LTm.subst_ofRen] using erase_subst h (Subst.ofRen ρ)

theorem erase_wk {t : CTm T Γ l P} {v : LTm S Γ l P} (h : t.erase = some v) (A : S.Ty) :
    (t.wk (A := A)).erase = some v.wk := erase_ren h Ren.wk

theorem erase_ssubst {t : CTm T Γ l P} {v : LTm S Γ l P}
    {s : CTm T Γ k (.lab l)} {w : Lbl S Γ k l}
    (h : t.erase = some v) (e : s.erase = some w) :
    (t.ssubst s).erase = some (v.ssubst w) := by
  induction t generalizing k <;>
    simp only [CTm.erase, Option.some.injEq, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      LTm.pren_str_eq_some_iff, reduceCtorEq] at h
  all_goals obtain ⟨a, ha, b, hb, rfl⟩ := h
  all_goals
    have h₁ := erase_wk e
    have h₂ := fun A B => erase_wk (erase_wk e A) B
    simp_all only [Option.some.injEq, CTm.ssubst, LTm.ssubst, CTm.erase,
      ← LTm.wk_ssubst, LTm.pren_str_wk, Option.bind_some, Option.map_some]

end SSA.ConcurrentSyntax.Proofs
