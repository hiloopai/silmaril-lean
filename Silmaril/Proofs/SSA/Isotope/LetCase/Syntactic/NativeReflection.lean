module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.PackingBinders
public import Silmaril.SSA.Isotope.LetCase.Syntactic.NativeReflection.Defs

/-! # Proofs: unpacking the canonical packing of closed syntax

For closed syntax (`Tm Empty`), the packing is the bound substitution of the
projection paths (`substAll_empty`). The assembly term
`boundAssembleTm n = pair (… pair () x_{n-1} …) x₀` rebuilds the nested bound
environment from the bound variables. At it, the projection path to index `i`
is `xᵢ` (`lookup_cancel`).
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic.NativeReflectionProofs

open Silmaril.Isotope.LetCase.LocallyNameless (HasType Tm Pure)
open AssociatorProofs (pair_subst)
open PackingBinderProofs (let_onNewest bsubst_fstPath bsubst_sndPath)

local notation "Eqv" => Silmaril.Isotope.LetCase.LocallyNameless.Equiv

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

/-- Over closed syntax, environment substitution is bound substitution. -/
theorem substAll_empty : {n m : Nat} → (ρ : Empty → Tm Empty Φ m) → (σ : Fin n → Tm Empty Φ m) →
    (t : Tm Empty Φ n) → substAll ρ σ t = Tm.bsubst σ t
  | _, _, _, _, .fv x => x.elim
  | _, _, _, _, .bv _ => rfl
  | _, _, ρ, σ, .op _ a => by simp only [substAll, Tm.bsubst_op, substAll_empty ρ σ a]
  | _, _, ρ, σ, .let₁ a b => by
      simp only [substAll, Tm.bsubst_let₁, substAll_empty ρ σ a, substAll_empty _ _ b]
  | _, _, _, _, .unit => rfl
  | _, _, ρ, σ, .pair a b => by
      simp only [substAll, Tm.bsubst_pair, substAll_empty ρ σ a, substAll_empty ρ σ b]
  | _, _, ρ, σ, .let₂ a c => by
      simp only [substAll, Tm.bsubst_let₂, substAll_empty ρ σ a, substAll_empty _ _ c]
  | _, _, ρ, σ, .inl a => by simp only [substAll, Tm.bsubst_inl, substAll_empty ρ σ a]
  | _, _, ρ, σ, .inr a => by simp only [substAll, Tm.bsubst_inr, substAll_empty ρ σ a]
  | _, _, ρ, σ, .case e l r => by
      simp only [substAll, Tm.bsubst_case, substAll_empty ρ σ e, substAll_empty _ _ l,
        substAll_empty _ _ r]
  | _, _, ρ, σ, .abort a => by simp only [substAll, Tm.bsubst_abort, substAll_empty ρ σ a]

/-- **Pointwise equivalent pure substitutions give equivalent results.** -/
theorem bsubst_congr_equiv {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m}
    {σ σ' : Fin n → Tm Empty Φ m} {t : Tm Empty Φ n} {A : τ} (ht : HasType Φ Γ₀ β t A)
    (h : ∀ i, Eqv pe Γ₀ δ (σ i) (σ' i) (β.get i)) :
    Eqv pe Γ₀ δ (Tm.bsubst σ t) (Tm.bsubst σ' t) A := by
  rw [← substAll_empty (fun x : Empty => x.elim) σ t, ← substAll_empty (fun x : Empty => x.elim) σ' t]
  exact PackingProofs.substAll_congr pe ht (fun {x} _ => x.elim) h

theorem boundAssembleTm_pure : (n : Nat) → Pure pe (boundAssembleTm (Φ := Φ) n)
  | 0 => .unit
  | n + 1 => .pair ((boundAssembleTm_pure n).lift) .bv

theorem bsubst_lift_one {n : Nat} (X : Tm Empty Φ n) (T : Tm Empty Φ 1) :
    Tm.bsubst (fun _ => Tm.lift X) T = Tm.lift (Tm.bsubst (fun _ => X) T) := by
  rw [Tm.lift, Tm.lift, Tm.rename_bsubst]

theorem boundLookupTm_pure : {n : Nat} → (i : Fin n) → Pure pe (boundLookupTm (Φ := Φ) i)
  | _ + 1, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact .let₂ .bv .bv
    · exact .let₁ (.let₂ .bv .bv) ((boundLookupTm_pure j).rename _)

theorem boundVarTm_pure {n : Nat} (i : Fin n) : Pure pe (boundVarTm (Φ := Φ) i) :=
  .let₁ (.let₂ .bv .bv) ((boundLookupTm_pure pe i).rename _)

theorem boundAssembleTm_hasType : {n : Nat} → (β : BoundCtx τ n) →
    HasType Φ Γ₀ β (boundAssembleTm n) (boundProd β)
  | 0, .nil => .unit
  | _ + 1, .snoc β _ => .pair (boundAssembleTm_hasType β).lift .bv

theorem boundLookupTm_hasType' : {n : Nat} → (β : BoundCtx τ n) → (i : Fin n) →
    HasType Φ Γ₀ (.snoc .nil (boundProd β)) (boundLookupTm (Φ := Φ) i) (β.get i)
  | _ + 1, .snoc β _, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact sndTm_hasType
    · exact .let₁ fstTm_hasType (HasType.underBinder (boundLookupTm_hasType' β j))

/-- **Projection cancellation for the bound environment.** -/
theorem lookup_cancel : {n : Nat} → (β : BoundCtx τ n) → (i : Fin n) →
    Eqv pe Γ₀ β (Tm.bsubst (fun _ => boundAssembleTm n) (boundLookupTm (Φ := Φ) i)) (.bv i) (β.get i)
  | n + 1, .snoc β A, i => by
    have hB := boundAssembleTm_hasType (Φ := Φ) β
    have hpB := boundAssembleTm_pure (Φ := Φ) pe n
    refine Fin.cases ?_ (fun j => ?_) i
    · exact pair_subst pe (A := boundProd β) (B := A) hB.lift .bv .bv hpB.lift .bv
    · show Eqv pe Γ₀ (β.snoc A) (Tm.bsubst (fun _ => boundAssembleTm _)
        (.let₁ fstTm (Tm.underBinder (boundLookupTm j)))) (.bv j.succ) (β.get j)
      rw [bsubst_fstPath]
      have hL := boundLookupTm_hasType' (Φ := Φ) β j
      have k1 : Eqv pe Γ₀ (β.snoc A) (.let₂ (boundAssembleTm (Φ := Φ) (n + 1)) (.bv 1))
          (Tm.lift (boundAssembleTm n)) (boundProd β) :=
        pair_subst pe (A := boundProd β) (B := A) hB.lift .bv (.bv (ι := 1)) hpB.lift .bv
      have k2 := LocallyNameless.Equiv.let₁ k1 (.refl (onNewest_hasType (β := β.snoc A) hL))
      have k3 := let_onNewest pe (HasType.lift (B := A) hB) hpB.lift hL
      rw [bsubst_lift_one] at k3
      exact k2.trans (k3.trans (LocallyNameless.Equiv.lift (lookup_cancel β j)))

/-- **Projection cancellation for the whole packed environment.** -/
theorem boundVar_cancel {n : Nat} (β : BoundCtx τ n) (i : Fin n) :
    Eqv pe Γ₀ β (Tm.bsubst (fun _ => envAssembleTm n) (boundVarTm (Φ := Φ) i)) (.bv i) (β.get i) := by
  show Eqv pe Γ₀ β (Tm.bsubst (fun _ => envAssembleTm n)
    (.let₁ sndTm (Tm.underBinder (boundLookupTm i)))) (.bv i) (β.get i)
  rw [bsubst_sndPath]
  have hB := boundAssembleTm_hasType (Φ := Φ) β
  have hpB := boundAssembleTm_pure (Φ := Φ) pe n
  have hL := boundLookupTm_hasType' (Φ := Φ) β i
  have k1 : Eqv pe Γ₀ β (.let₂ (envAssembleTm (Φ := Φ) n) (.bv 0))
      (Tm.instantiate (Tm.lift (boundAssembleTm n)) .unit) (boundProd β) :=
    pair_subst pe (A := unit) .unit hB .bv .unit hpB
  rw [InitialProofs.instantiate_lift] at k1
  have k2 := LocallyNameless.Equiv.let₁ k1 (.refl (onNewest_hasType (β := β) hL))
  exact k2.trans ((let_onNewest pe hB hpB hL).trans (lookup_cancel pe β i))

/-- **The unpacking round trip**: substituting the assembled environment into
the packing of a closed term gives back the term. -/
theorem unpack_bsubst {n : Nat} {β : BoundCtx τ n} {t : Tm Empty Φ n} {A : τ}
    (ht : HasType Φ Γ₀ β t A) :
    Eqv pe Γ₀ β (Tm.bsubst (fun _ => envAssembleTm n) (Tm.bsubst boundVarTm t)) t A := by
  rw [Tm.bsubst_comp]
  have e := bsubst_congr_equiv pe (δ := β) ht (fun i => boundVar_cancel pe β i)
  rwa [Tm.bsubst_id] at e

end Silmaril.Isotope.LetCase.Syntactic.NativeReflectionProofs
