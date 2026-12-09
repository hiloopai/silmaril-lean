module

public import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Typed

/-! # Proofs: checking injections against declared types survives versioning and elaboration -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase (Body)

universe w

variable {V K : Type w} {α Φ : Type} [HasTy Φ (Ty α)] [DecidableEq α] [DecidableEq V]

local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))

omit [DecidableEq V] in
/-- **Checked operands elaborate to derivations of the checked type.** An
injection is typed by the expected sum, not synthesized. -/
theorem opCheck_typed {n : Nat} {names : Names V n} {γ : BoundCtx (Ty α) n} {Γ : TyCtx V α}
    (h : Agree names γ Γ) (o : Op V Φ) (e : Option (Ty α)) (A : Ty α) {t : LetCase.LocallyNameless.Tm Empty Φ n}
    (ho : opCheck Γ e o = some A) (ht : operand names o = some t) : Nonempty (LDer γ t A) := by
  cases o with
  | inl v =>
    simp only [opCheck] at ho
    split at ho
    · split at ho
      · rename_i hv
        simp only [Option.some.injEq] at ho
        subst ho
        simp only [operand, Option.map_eq_some_iff] at ht
        obtain ⟨tv, htv, rfl⟩ := ht
        obtain ⟨d⟩ := value_typed h v _ hv htv
        exact ⟨.inl d⟩
      · cases ho
    · cases ho
  | inr v =>
    simp only [opCheck] at ho
    split at ho
    · split at ho
      · rename_i hv
        simp only [Option.some.injEq] at ho
        subst ho
        simp only [operand, Option.map_eq_some_iff] at ht
        obtain ⟨tv, htv, rfl⟩ := ht
        obtain ⟨d⟩ := value_typed h v _ hv htv
        exact ⟨.inr d⟩
      · cases ho
    · cases ho
  | val v => exact operand_typed h (.val v) A ho ht
  | app f a => exact operand_typed h (.app f a) A ho ht
  | abort a => exact operand_typed h (.abort a) A ho ht

variable {labels : Nat} (index : K → Option (Fin labels)) (L : Fin labels → Ty α) (lty : K → Option (Ty α))
  (hL : ∀ ℓ A i, lty ℓ = some A → index ℓ = some i → L i = A)

include hL in
/-- **Elaboration preserves checked typing**, for any declarations. -/
theorem body_typedD (decl : V → Option (Ty α)) : ∀ {n : Nat} (names : Names V n) (γ : BoundCtx (Ty α) n)
    (Γ : TyCtx V α) (β : CFG.Body V K Φ) {f : LambdaSSA.Flat Φ labels n}, Agree names γ Γ →
      bodyTypedD decl (labelJump lty) Γ β = true → body index names β = some f → Nonempty (Body Φ L γ f)
  | _, names, γ, Γ, .term τ, f, h, hβ, hf => term_typed index L lty hL names γ Γ τ h hβ hf
  | _, names, γ, Γ, .let1 x o β, f, h, hβ, hf => by
    simp only [bodyTypedD] at hβ
    split at hβ
    · rename_i A hA
      simp only [body, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hf
      obtain ⟨a, ha, k, hk, rfl⟩ := hf
      obtain ⟨da⟩ := opCheck_typed h o _ A hA ha
      obtain ⟨bk⟩ := body_typedD decl (bindName names x) (γ.snoc A) (Γ.set x A) β (agree_bind h x A) hβ hk
      exact ⟨.let₁ ⟨a, da⟩ bk⟩
    · cases hβ
  | _, names, γ, Γ, .let2 x y o β, f, h, hβ, hf => by
    simp only [bodyTypedD] at hβ
    split at hβ
    · rename_i A B hAB
      simp only [body, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hf
      obtain ⟨a, ha, k, hk, rfl⟩ := hf
      obtain ⟨da⟩ := operand_typed h o _ hAB ha
      obtain ⟨bk⟩ := body_typedD decl (bindName (bindName names x) y) ((γ.snoc A).snoc B) ((Γ.set x A).set y B) β
        (agree_bind (agree_bind h x A) y B) hβ hk
      exact ⟨.let₂ ⟨a, da⟩ bk⟩
    · cases hβ

omit [DecidableEq V] in
theorem opCheck_rnOp {cur : V → Nat} {Γ : TyCtx V α} {Γ' : TyCtx (V × Nat) α} (h : VAgree cur Γ Γ')
    (o : Op V Φ) (e : Option (Ty α)) (A : Ty α) (ho : opCheck Γ e o = some A) :
    opCheck Γ' e (Version.rnOp cur o) = some A := by
  cases o with
  | inl v =>
    simp only [opCheck] at ho
    split at ho
    · split at ho
      · rename_i hv
        simp [Version.rnOp, opCheck, valTy_rn h v _ hv, ho]
      · cases ho
    · cases ho
  | inr v =>
    simp only [opCheck] at ho
    split at ho
    · split at ho
      · rename_i hv
        simp [Version.rnOp, opCheck, valTy_rn h v _ hv, ho]
      · cases ho
    · cases ho
  | val v => exact opTy_rnOp (Φ := Φ) h (.val v) A ho
  | app f a => exact opTy_rnOp (Φ := Φ) h (.app f a) A ho
  | abort a => exact opTy_rnOp (Φ := Φ) h (.abort a) A ho

variable [DecidableEq K] (lenv : K → Option (List V))

/-- **Versioning preserves checked typing.** Versioned binders inherit the
declaration of their register (`(x, n) ↦ decl x`). -/
theorem body_version_typedD (decl : V → Option (Ty α)) : ∀ (β : CFG.Body V K Φ) (live : List V) (cur : V → Nat)
    (d : Nat) (Γ : TyCtx V α) (Γ' : TyCtx (V × Nat) α) {b' : CFG.Body (V × Nat) K Φ}, VAgree cur Γ Γ' →
      bodyTypedD decl (packJump lenv lty) Γ β = true →
      CFG.Body.ofRegion? (Version.version lenv live cur d β.toRegion) = some b' →
      bodyTypedD (fun p => decl p.1) (labelJump lty) Γ' b' = true
  | .let1 x o β, live, cur, d, Γ, Γ', b', h, hβ, hb => by
    simp only [bodyTypedD] at hβ
    split at hβ
    · rename_i A hA
      simp only [CFG.Body.toRegion, Version.version, CFG.Body.ofRegion?, Option.map_eq_some_iff] at hb
      obtain ⟨β', hβ', rfl⟩ := hb
      have := body_version_typedD decl β live _ (d + 1) _ _ (vagree_set h x (d + 1) A) hβ hβ'
      simp [bodyTypedD, opCheck_rnOp h o _ A hA, this]
    · cases hβ
  | .let2 x y o β, live, cur, d, Γ, Γ', b', h, hβ, hb => by
    simp only [bodyTypedD] at hβ
    split at hβ
    · rename_i A B hAB
      simp only [CFG.Body.toRegion, Version.version, CFG.Body.ofRegion?, Option.map_eq_some_iff] at hb
      obtain ⟨β', hβ', rfl⟩ := hb
      have := body_version_typedD decl β live _ (d + 2) _ _
        (vagree_set (vagree_set h x (d + 1) A) y (d + 2) B) hβ hβ'
      simp [bodyTypedD, opTy_rnOp h o _ hAB, this]
    · cases hβ
  | .term τ, live, cur, d, Γ, Γ', b', h, hβ, hb => by
    rw [ofRegion_version_term] at hb
    simp only [Option.map_eq_some_iff] at hb
    obtain ⟨t', ht', rfl⟩ := hb
    exact term_version_typed lenv lty τ live cur d Γ Γ' h hβ ht'

end Silmaril.Isotope.Bridge.NamedFlat
