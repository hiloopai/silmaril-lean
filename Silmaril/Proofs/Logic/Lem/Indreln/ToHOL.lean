module

public import Silmaril.Logic.Lem.Indreln.ToHOL.Defs

public section

namespace Silmaril.Logic.Lem.Indreln.ToHOL.Proofs

open Core

variable {n d : Nat} {F : Fragment}

private theorem typed_universal {S : HOL.Signature} [HOL.SigTyping S]
    {Γ : HOL.BoundCtx S d} {A : HOL.Ty S} (h : HOL.Kinded A) :
    HOL.HasType Γ (universal A) (.arr (.arr A .boolTy) .boolTy) :=
  .lam _ (.arr h .boolTy)
    (.eq (.arr h .boolTy) (.bv (.arr h .boolTy) rfl) (.lam _ h (.bool true)))

private theorem typed_primitive {Γ : HOL.BoundCtx (sig F n) d} (r : Ref (Compile.language F) n) :
    HOL.HasType Γ (primitive r) (Core.ToHOL.ty _ r.type) := by
  rcases r with ⟨s, c | c | c, args⟩
  · exact .primTm rfl
  · exact .primTm rfl
  · cases c
    exact typed_universal (Core.ToHOL.kinded _ (args 0))

theorem typed {Γ : HOL.BoundCtx (sig F n) d} {A : HOL.Ty (sig F n)}
    (t : Linked (Compile.language F) n d) (ht : HOL.HasType Γ (Core.ToHOL.term t) A) :
    HOL.HasType Γ (term t) A := by
  induction t generalizing A with
  | var _ | bool _ => exact ht
  | global r =>
      cases ht with
      | primTm h => exact h.symm ▸ typed_primitive r
  | app _ _ hf hx =>
      cases ht with
      | app f x => exact .app (hf f) (hx x)
  | lam _ _ ih =>
      cases ht with
      | lam _ hA hb => exact .lam _ hA (ih hb)

open Classical in
private theorem eval_universal {S : HOL.Signature} [HOL.SigTyping S] [HOL.FamilyModel S]
    [HOL.TermModel S] {Γ : HOL.BoundCtx S d} (ν : HOL.FreeEnv S) (η : HOL.BoundEnv Γ)
    {A : HOL.Ty S} (h : HOL.Kinded A) :
    HOL.Eval Γ ν η (universal A) (.arr (.arr A .boolTy) .boolTy)
      (fun p => decide (∀ x, p x = true)) := by
  let P : HOL.Ty S := .arr A .boolTy
  have hP : HOL.Kinded P := .arr h .boolTy
  apply HOL.Eval.lam hP
  intro p
  let ρ := HOL.extendBoundEnv (A := P) p η
  have hp : HOL.Eval _ ν ρ (.bv 0) P p := .bv _ _ hP rfl
  have ht : HOL.Eval _ ν ρ (.lam A (.bool true)) P (fun _ => true) :=
    .lam h fun _ => .boolean true
  change HOL.Eval _ ν ρ _ .boolTy (decide (∀ x, p x = true))
  by_cases ha : ∀ x, p x = true
  · rw [decide_eq_true ha]
    exact .eqTrue hP hp ht (funext ha)
  · rw [decide_eq_false ha]
    exact .eqFalse hP hp ht (fun eq => ha (congrFun eq))

open Classical in
private theorem cast_all {A B : Type} (h : A = B)
    (k : ((A → Bool) → Bool) = ((B → Bool) → Bool)) :
    cast k (fun p => decide (∀ x, p x = true)) =
      (fun p => decide (∀ x, p x = true)) := by cases h; rfl

variable {T : TypeModel}

variable (M : Model F) (Q : Model ⟨Compile.Quantifier⟩) (δ : TyEnv n)
  (ν : @HOL.FreeEnv _ (Core.ToHOL.families (Compile.language F) δ))
  {Γ : HOL.BoundCtx (sig F n) d} (η : @HOL.BoundEnv _ (Core.ToHOL.families _ δ) _ Γ)

private theorem eval_primitive (r : Ref (Compile.language F) n) :
    @HOL.Eval _ _ (Core.ToHOL.families _ δ) (Core.ToHOL.primitives (model M Q) δ) _ Γ ν η
      (primitive r) (Core.ToHOL.ty _ r.type)
      (Core.ToHOL.encode _ δ r.type (r.eval (Compile.model M) δ)) := by
  let _ := Core.ToHOL.families (Compile.language F) δ
  let _ := Core.ToHOL.primitives (model M Q) δ
  rcases r with ⟨s, c | c | c, args⟩
  · exact .prim rfl _ _
  · exact .prim rfl _ _
  · cases c
    classical
    let A := Core.ToHOL.ty (Compile.language F) (args 0)
    have he := cast_all (Core.ToHOL.denoteTy_ty (Compile.language F) δ (args 0)).symm
      (Core.ToHOL.denoteTy_ty (Compile.language F) δ (.arr (.arr (args 0) .bool) .bool)).symm
    change HOL.Eval Γ ν η (universal A) (.arr (.arr A .boolTy) .boolTy)
      (cast _ (fun p : Val δ (args 0) → Bool => decide (∀ x, p x = true)))
    rw [he]
    exact eval_universal ν η (Core.ToHOL.kinded _ (args 0))

theorem eval (t : Linked (Compile.language F) n d) {A : HOL.Ty (sig F n)}
    {x : @HOL.DenoteTy _ (Core.ToHOL.families _ δ) A}
    (ht : @HOL.Eval _ _ (Core.ToHOL.families _ δ) (Core.ToHOL.primitives (Compile.model M) δ)
      _ Γ ν η (Core.ToHOL.term t) A x) :
    @HOL.Eval _ _ (Core.ToHOL.families _ δ) (Core.ToHOL.primitives (model M Q) δ)
      _ Γ ν η (term t) A x := by
  let _ := Core.ToHOL.families (Compile.language F) δ
  let _ := Core.ToHOL.primitives (model M Q) δ
  induction t generalizing A with
  | var i =>
      cases ht with
      | bv _ _ h eq => exact .bv ν η h eq
  | bool b => cases ht; exact .boolean b
  | global r =>
      cases ht with
      | prim hr _ _ =>
          change A = Core.ToHOL.ty _ r.type at hr
          subst A
          exact eval_primitive M Q δ ν η r
  | app _ _ hf hx =>
      cases ht with
      | app f x => exact .app (hf _ f) (hx _ x)
  | lam _ _ ih =>
      cases ht with
      | lam hA hb => exact .lam hA fun a => ih _ (hb a)

end Silmaril.Logic.Lem.Indreln.ToHOL.Proofs
