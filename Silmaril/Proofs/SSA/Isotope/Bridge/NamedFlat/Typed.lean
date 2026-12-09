module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Typed.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Defs
public import Silmaril.SSA.LambdaRTL.CFG.Version.Flat.Defs

/-! # Proofs: typing survives versioning and name-resolution elaboration -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase (Body)

universe w

variable {V K : Type w} {α Φ : Type} [HasTy Φ (Ty α)] [DecidableEq α] [DecidableEq V]

local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))

section Elaborate

omit [DecidableEq α] in
/-- **Binders shadow**: the newest binding is slot `0`, older slots shift. -/
theorem agree_bind {n : Nat} {names : Names V n} {γ : BoundCtx (Ty α) n} {Γ : TyCtx V α}
    (h : Agree names γ Γ) (x : V) (A : Ty α) : Agree (bindName names x) (γ.snoc A) (Γ.set x A) := by
  intro k B hk
  by_cases hkx : k = x
  · subst hkx
    simp only [TyCtx.set, ↓reduceIte, Option.some.injEq] at hk
    subst hk
    exact ⟨0, by simp [bindName], rfl⟩
  · simp only [TyCtx.set, hkx, ↓reduceIte] at hk
    obtain ⟨i, hi, hγ⟩ := h k B hk
    exact ⟨i.succ, by simp [bindName, hkx, hi], hγ⟩

omit [DecidableEq α] [DecidableEq V] in
theorem value_typed {n : Nat} {names : Names V n} {γ : BoundCtx (Ty α) n} {Γ : TyCtx V α}
    (h : Agree names γ Γ) : ∀ (v : Val V) (A : Ty α) {t : LetCase.LocallyNameless.Tm Empty Φ n},
      valTy Γ v = some A → value names v = some t → Nonempty (LDer γ t A)
  | .var x, A, t, hv, ht => by
    obtain ⟨i, hi, hγ⟩ := h x A hv
    simp only [value, hi, Option.map_some, Option.some.injEq] at ht
    subst ht hγ
    exact ⟨.bv⟩
  | .unit, A, t, hv, ht => by
    simp only [valTy, Option.some.injEq] at hv
    simp only [value, Option.some.injEq] at ht
    subst hv ht
    exact ⟨.unit⟩
  | .pair a b, A, t, hv, ht => by
    simp only [valTy, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv
    obtain ⟨A₁, h₁, A₂, h₂, rfl⟩ := hv
    simp only [value, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
    obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := ht
    obtain ⟨d₁⟩ := value_typed h a A₁ h₁ ht₁
    obtain ⟨d₂⟩ := value_typed h b A₂ h₂ ht₂
    exact ⟨.pair d₁ d₂⟩

omit [DecidableEq V] in
theorem operand_typed {n : Nat} {names : Names V n} {γ : BoundCtx (Ty α) n} {Γ : TyCtx V α}
    (h : Agree names γ Γ) (o : Op V Φ) (A : Ty α) {t : LetCase.LocallyNameless.Tm Empty Φ n}
    (ho : opTy Γ o = some A) (ht : operand names o = some t) : Nonempty (LDer γ t A) := by
  cases o with
  | val v => exact value_typed h v A ho ht
  | app f a =>
    simp only [opTy] at ho
    split at ho
    · rename_i ha
      simp only [Option.some.injEq] at ho
      subst ho
      simp only [operand, Option.map_eq_some_iff] at ht
      obtain ⟨ta, hta, rfl⟩ := ht
      obtain ⟨da⟩ := value_typed h a _ ha hta
      exact ⟨.op da⟩
    · cases ho
  | inl | inr | abort => simp [opTy] at ho

variable {labels : Nat} (index : K → Option (Fin labels)) (L : Fin labels → Ty α) (lty : K → Option (Ty α))
  (hL : ∀ ℓ A i, lty ℓ = some A → index ℓ = some i → L i = A)

include hL in
theorem term_typed : ∀ {n : Nat} (names : Names V n) (γ : BoundCtx (Ty α) n) (Γ : TyCtx V α) (τ : CFG.Term V K Φ)
    {f : LambdaSSA.Flat Φ labels n}, Agree names γ Γ → termTyped (labelJump lty) Γ τ = true →
      term index names τ = some f → Nonempty (Body Φ L γ f)
  | _, names, γ, Γ, .br ℓ a, f, h, hτ, hf => by
    simp only [termTyped] at hτ
    split at hτ
    · rename_i A hA
      simp only [labelJump, decide_eq_true_eq] at hτ
      simp only [term, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hf
      obtain ⟨i, hi, t, ht, rfl⟩ := hf
      obtain ⟨d⟩ := value_typed h a A hA ht
      exact ⟨.br i ⟨t, (hL ℓ A i hτ hi) ▸ d⟩⟩
    · cases hτ
  | _, names, γ, Γ, .case o x t y u, f, h, hτ, hf => by
    simp only [termTyped] at hτ
    split at hτ
    · rename_i A B hAB
      simp only [Bool.and_eq_true] at hτ
      simp only [term, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hf
      obtain ⟨e, he, l, hl, r, hr, rfl⟩ := hf
      obtain ⟨de⟩ := operand_typed h o _ hAB he
      obtain ⟨bl⟩ := term_typed (bindName names x) (γ.snoc A) (Γ.set x A) t (agree_bind h x A) hτ.1 hl
      obtain ⟨br⟩ := term_typed (bindName names y) (γ.snoc B) (Γ.set y B) u (agree_bind h y B) hτ.2 hr
      exact ⟨.case ⟨e, de⟩ bl br⟩
    · cases hτ

include hL in
/-- **Elaboration preserves inferable typing.** -/
theorem body_typed : ∀ {n : Nat} (names : Names V n) (γ : BoundCtx (Ty α) n) (Γ : TyCtx V α) (β : CFG.Body V K Φ)
    {f : LambdaSSA.Flat Φ labels n}, Agree names γ Γ → bodyTyped (labelJump lty) Γ β = true →
      body index names β = some f → Nonempty (Body Φ L γ f)
  | _, names, γ, Γ, .term τ, f, h, hβ, hf => term_typed index L lty hL names γ Γ τ h hβ hf
  | _, names, γ, Γ, .let1 x o β, f, h, hβ, hf => by
    simp only [bodyTyped] at hβ
    split at hβ
    · rename_i A hA
      simp only [body, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hf
      obtain ⟨a, ha, k, hk, rfl⟩ := hf
      obtain ⟨da⟩ := operand_typed h o A hA ha
      obtain ⟨bk⟩ := body_typed (bindName names x) (γ.snoc A) (Γ.set x A) β (agree_bind h x A) hβ hk
      exact ⟨.let₁ ⟨a, da⟩ bk⟩
    · cases hβ
  | _, names, γ, Γ, .let2 x y o β, f, h, hβ, hf => by
    simp only [bodyTyped] at hβ
    split at hβ
    · rename_i A B hAB
      simp only [body, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hf
      obtain ⟨a, ha, k, hk, rfl⟩ := hf
      obtain ⟨da⟩ := operand_typed h o _ hAB ha
      obtain ⟨bk⟩ := body_typed (bindName (bindName names x) y) ((γ.snoc A).snoc B) ((Γ.set x A).set y B) β
        (agree_bind (agree_bind h x A) y B) hβ hk
      exact ⟨.let₂ ⟨a, da⟩ bk⟩
    · cases hβ

end Elaborate

section Version

omit [DecidableEq α] in
/-- **A version update** binds the new version and keeps the others current. -/
theorem vagree_set {cur : V → Nat} {Γ : TyCtx V α} {Γ' : TyCtx (V × Nat) α} (h : VAgree cur Γ Γ')
    (x : V) (n : Nat) (A : Ty α) : VAgree (Version.setv cur x n) (Γ.set x A) (Γ'.set (x, n) A) := by
  intro k B hk
  by_cases hkx : k = x
  · subst hkx
    simp only [TyCtx.set, ↓reduceIte] at hk
    simp [TyCtx.set, Version.setv, hk]
  · simp only [TyCtx.set, hkx, ↓reduceIte] at hk
    have hne : (k, cur k) ≠ (x, n) := fun e => hkx (congrArg Prod.fst e)
    simp [TyCtx.set, Version.setv, hkx, hne, h k B hk]

omit [DecidableEq α] [DecidableEq V] in
theorem valTy_rn {cur : V → Nat} {Γ : TyCtx V α} {Γ' : TyCtx (V × Nat) α} (h : VAgree cur Γ Γ') :
    ∀ (a : Val V) (A : Ty α), valTy Γ a = some A → valTy Γ' (Version.rn cur a) = some A
  | .var x, A, ha => h x A ha
  | .unit, A, ha => ha
  | .pair a b, A, ha => by
    simp only [valTy, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ha
    obtain ⟨A₁, h₁, A₂, h₂, rfl⟩ := ha
    simp [Version.rn, valTy, valTy_rn h a A₁ h₁, valTy_rn h b A₂ h₂]

omit [DecidableEq V] in
theorem opTy_rnOp {cur : V → Nat} {Γ : TyCtx V α} {Γ' : TyCtx (V × Nat) α} (h : VAgree cur Γ Γ')
    (o : Op V Φ) (A : Ty α) (ho : opTy Γ o = some A) : opTy Γ' (Version.rnOp cur o) = some A := by
  cases o with
  | val a => exact valTy_rn h a A ho
  | app f a =>
    simp only [opTy] at ho ⊢
    split at ho
    · rename_i ha
      simp [Version.rnOp, valTy_rn h a _ ha, ho]
    · cases ho
  | inl | inr | abort => simp [opTy] at ho

omit [DecidableEq α] [DecidableEq V] in
/-- **Packed arguments**: the packet of definitely initialized registers has
their packet type. -/
theorem packTyOf_pack {cur : V → Nat} {Γ : TyCtx V α} {Γ' : TyCtx (V × Nat) α} (h : VAgree cur Γ Γ') :
    ∀ (ys : List V) (P : Ty α), packTyOf Γ ys = some P → valTy Γ' (Version.pack cur ys) = some P
  | [], P, hp => hp
  | y :: ys, P, hp => by
    simp only [packTyOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hp
    obtain ⟨A, hA, Q, hQ, rfl⟩ := hp
    simp [Version.pack, valTy, h y A hA, packTyOf_pack h ys Q hQ]

variable [DecidableEq K] (lenv : K → Option (List V)) (lty : K → Option (Ty α))

theorem term_version_typed : ∀ (τ : CFG.Term V K Φ) (live : List V) (cur : V → Nat) (d : Nat)
    (Γ : TyCtx V α) (Γ' : TyCtx (V × Nat) α) {t' : CFG.Term (V × Nat) K Φ}, VAgree cur Γ Γ' →
      termTyped (packJump lenv lty) Γ τ = true →
      CFG.Term.ofRegion? (Version.version lenv live cur d τ.toRegion) = some t' →
      termTyped (labelJump lty) Γ' t' = true
  | .br ℓ a, live, cur, d, Γ, Γ', t', h, hτ, ht => by
    simp only [termTyped] at hτ
    split at hτ
    · rename_i A hA
      simp only [packJump] at hτ
      simp only [CFG.Term.toRegion, Version.version] at ht
      split at ht
      · rename_i hl
        simp only [hl] at hτ
        simp only [CFG.Term.ofRegion?, Option.some.injEq] at ht
        subst ht
        simp [termTyped, valTy_rn h a A hA, labelJump, hτ]
      · rename_i ys hl
        simp only [hl] at hτ
        split at hτ
        · rename_i P hP
          simp only [CFG.Term.ofRegion?, Option.some.injEq] at ht
          subst ht
          simp [termTyped, valTy, valTy_rn h a A hA, packTyOf_pack h ys P hP, labelJump, hτ]
        · cases hτ
    · cases hτ
  | .case o x t y u, live, cur, d, Γ, Γ', t', h, hτ, ht => by
    simp only [termTyped] at hτ
    split at hτ
    · rename_i A B hAB
      simp only [Bool.and_eq_true] at hτ
      simp only [CFG.Term.toRegion, Version.version, CFG.Term.ofRegion?, Option.bind_eq_some_iff,
        Option.map_eq_some_iff] at ht
      obtain ⟨l, hl, r, hr, rfl⟩ := ht
      have hl' := term_version_typed t live _ (d + 1) _ _ (vagree_set h x (d + 1) A) hτ.1 hl
      have hr' := term_version_typed u live _ (d + 1) _ _ (vagree_set h y (d + 1) B) hτ.2 hr
      simp [termTyped, opTy_rnOp h o _ hAB, hl', hr']
    · cases hτ

omit [DecidableEq α] in
theorem ofRegion_version_term (τ : CFG.Term V K Φ) (live : List V) (cur : V → Nat) (d : Nat) :
    CFG.Body.ofRegion? (Version.version lenv live cur d (CFG.Body.term τ).toRegion) =
      (CFG.Term.ofRegion? (Version.version lenv live cur d τ.toRegion)).map .term := by
  cases τ with
  | br ℓ a =>
    simp only [CFG.Body.toRegion, CFG.Term.toRegion, Version.version]
    split <;> rfl
  | case o x t y u => rfl

/-- **Versioning preserves inferable typing.** A source body typed with packet
jumps versions to a body typed with label jumps, under any versioned context
holding each register at its current version. -/
theorem body_version_typed : ∀ (β : CFG.Body V K Φ) (live : List V) (cur : V → Nat) (d : Nat)
    (Γ : TyCtx V α) (Γ' : TyCtx (V × Nat) α) {b' : CFG.Body (V × Nat) K Φ}, VAgree cur Γ Γ' →
      bodyTyped (packJump lenv lty) Γ β = true →
      CFG.Body.ofRegion? (Version.version lenv live cur d β.toRegion) = some b' →
      bodyTyped (labelJump lty) Γ' b' = true
  | .let1 x o β, live, cur, d, Γ, Γ', b', h, hβ, hb => by
    simp only [bodyTyped] at hβ
    split at hβ
    · rename_i A hA
      simp only [CFG.Body.toRegion, Version.version, CFG.Body.ofRegion?, Option.map_eq_some_iff] at hb
      obtain ⟨β', hβ', rfl⟩ := hb
      have := body_version_typed β live _ (d + 1) _ _ (vagree_set h x (d + 1) A) hβ hβ'
      simp [bodyTyped, opTy_rnOp h o A hA, this]
    · cases hβ
  | .let2 x y o β, live, cur, d, Γ, Γ', b', h, hβ, hb => by
    simp only [bodyTyped] at hβ
    split at hβ
    · rename_i A B hAB
      simp only [CFG.Body.toRegion, Version.version, CFG.Body.ofRegion?, Option.map_eq_some_iff] at hb
      obtain ⟨β', hβ', rfl⟩ := hb
      have := body_version_typed β live _ (d + 2) _ _
        (vagree_set (vagree_set h x (d + 1) A) y (d + 2) B) hβ hβ'
      simp [bodyTyped, opTy_rnOp h o _ hAB, this]
    · cases hβ
  | .term τ, live, cur, d, Γ, Γ', b', h, hβ, hb => by
    rw [ofRegion_version_term] at hb
    simp only [Option.map_eq_some_iff] at hb
    obtain ⟨t', ht', rfl⟩ := hb
    exact term_version_typed lenv lty τ live cur d Γ Γ' h hβ ht'

end Version

end Silmaril.Isotope.Bridge.NamedFlat
