module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.Packing
public import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.Values
public import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.Associator
public import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.Distributor
public import Silmaril.SSA.Isotope.LetCase.Syntactic.Distributor.Defs

/-! # Proofs: projection paths at an extended environment

`extTm X V = pair (fst X) (pair (snd X) V)` extends a packed environment
`X : ctx × bound` by one newest value `V`. At `extTm X V`:

- a free path is the same path at `X` (`ext_free`);
- the newest bound path is `V` (`ext_bound_zero`);
- bound path `j + 1` is bound path `j` at `X` (`ext_bound_succ`).

All rewriting is by pure `letBeta`, `pairBeta` and `bindLet`.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic.PackingBinderProofs

open Silmaril.Isotope.LetCase.LocallyNameless (HasType Tm Pure)
open AssociatorProofs (pair_subst)

local notation "Eqv" => Silmaril.Isotope.LetCase.LocallyNameless.Equiv

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

/-! ## One-variable substitution -/

/-- Instantiating a one-variable term run on the newest variable. -/
theorem instantiate_onNewest {n : Nat} (T : Tm Empty Φ 1) (P : Tm Empty Φ n) :
    Tm.instantiate (onNewest T) P = Tm.bsubst (fun _ => P) T := by
  rw [Tm.instantiate, Tm.bsubst_rename]
  exact Tm.bsubst_congr (fun i => Fin.cases rfl (fun j => j.elim0) i) T

theorem bsubst_upSub_underBinder {n : Nat} (θ : Fin 1 → Tm Empty Φ n) (T : Tm Empty Φ 1) :
    Tm.bsubst (Tm.upSub θ) (Tm.underBinder T) = onNewest T := by
  rw [Tm.underBinder, Tm.bsubst_rename]
  show _ = Tm.rename (fun _ => 0) T
  rw [← Tm.bsubst_bv_eq_rename]
  exact Tm.bsubst_congr (fun i => Fin.cases rfl (fun j => j.elim0) i) T

theorem bsubst_bv_one (T : Tm Empty Φ 1) : Tm.bsubst (fun _ => (.bv 1 : Tm Empty Φ 2)) T = Tm.lift T := by
  rw [Tm.lift, ← Tm.bsubst_bv_eq_rename]
  exact Tm.bsubst_congr (fun i => Fin.cases rfl (fun j => j.elim0) i) T

/-- `T` applied to a pure term is `T` with that term substituted. -/
theorem let_onNewest {n : Nat} {β : BoundCtx τ n} {P : Tm Empty Φ n} {T : Tm Empty Φ 1} {A B : τ}
    (hP : HasType Φ Γ₀ β P A) (hpP : Pure pe P) (hT : HasType Φ Γ₀ (.snoc .nil A) T B) :
    Eqv pe Γ₀ β (.let₁ P (onNewest T)) (Tm.bsubst (fun _ => P) T) B := by
  have e := LocallyNameless.Equiv.ax (pureEff := pe) (.structural (.letBeta hpP))
    (.let₁ hP (onNewest_hasType hT)) (HasType.instantiate (onNewest_hasType hT) hP)
  rwa [instantiate_onNewest] at e

/-- Equivalent pure arguments give equivalent substitutions. -/
theorem bsubst_one_congr {n : Nat} {β : BoundCtx τ n} {P P' : Tm Empty Φ n} {T : Tm Empty Φ 1}
    {A B : τ} (hP : HasType Φ Γ₀ β P A) (hP' : HasType Φ Γ₀ β P' A) (hpP : Pure pe P)
    (hpP' : Pure pe P') (h : Eqv pe Γ₀ β P P' A) (hT : HasType Φ Γ₀ (.snoc .nil A) T B) :
    Eqv pe Γ₀ β (Tm.bsubst (fun _ => P) T) (Tm.bsubst (fun _ => P') T) B :=
  (let_onNewest pe hP hpP hT).symm.trans
    ((LocallyNameless.Equiv.let₁ h (.refl (onNewest_hasType hT))).trans (let_onNewest pe hP' hpP' hT))

/-! ## The extension of a packed environment -/

/-- `pair (fst X) (pair (snd X) V)`. -/
abbrev extTm {n : Nat} (X V : Tm Empty Φ n) : Tm Empty Φ n :=
  .pair (.let₂ X (.bv 1)) (.pair (.let₂ X (.bv 0)) V)

theorem extTm_hasType {n : Nat} {β : BoundCtx τ n} {X V : Tm Empty Φ n} {C D A : τ}
    (hX : HasType Φ Γ₀ β X (product C D)) (hV : HasType Φ Γ₀ β V A) :
    HasType Φ Γ₀ β (extTm X V) (product C (product D A)) :=
  .pair (.let₂ hX (.bv (ι := 1))) (.pair (.let₂ hX (.bv (ι := 0))) hV)

theorem extTm_pure {n : Nat} {X V : Tm Empty Φ n} (hX : Pure pe X) (hV : Pure pe V) :
    Pure pe (extTm X V) :=
  .pair (.let₂ hX .bv) (.pair (.let₂ hX (.bv (ι := 0))) hV)

theorem fst_extTm {n : Nat} {β : BoundCtx τ n} {X V : Tm Empty Φ n} {C D A : τ}
    (hX : HasType Φ Γ₀ β X (product C D)) (hV : HasType Φ Γ₀ β V A) (hpX : Pure pe X)
    (hpV : Pure pe V) :
    Eqv pe Γ₀ β (.let₂ (extTm X V) (.bv 1)) (.let₂ X (.bv 1)) C :=
  pair_subst pe (A := C) (B := product D A) (C := C)
    (.let₂ hX (.bv (ι := 1))) (.pair (.let₂ hX (.bv (ι := 0))) hV) (.bv (ι := 1))
    (.let₂ hpX .bv) (.pair (.let₂ hpX .bv) hpV)

theorem snd_extTm {n : Nat} {β : BoundCtx τ n} {X V : Tm Empty Φ n} {C D A : τ}
    (hX : HasType Φ Γ₀ β X (product C D)) (hV : HasType Φ Γ₀ β V A) (hpX : Pure pe X)
    (hpV : Pure pe V) :
    Eqv pe Γ₀ β (.let₂ (extTm X V) (.bv 0)) (.pair (.let₂ X (.bv 0)) V) (product D A) := by
  have e : Eqv pe Γ₀ β (.let₂ (extTm X V) (.bv 0))
      (Tm.instantiate (Tm.lift (.pair (.let₂ X (.bv 0)) V)) (.let₂ X (.bv 1))) (product D A) :=
    pair_subst pe (A := C) (B := product D A) (C := product D A)
      (.let₂ hX (.bv (ι := 1))) (.pair (.let₂ hX (.bv (ι := 0))) hV) (.bv (ι := 0))
      (.let₂ hpX .bv) (.pair (.let₂ hpX .bv) hpV)
  rwa [InitialProofs.instantiate_lift] at e

theorem bsubst_fstPath {n : Nat} (P : Tm Empty Φ n) (T : Tm Empty Φ 1) :
    Tm.bsubst (fun _ => P) (.let₁ fstTm (Tm.underBinder T)) = .let₁ (.let₂ P (.bv 1)) (onNewest T) :=
  congrArg₂ Tm.let₁ rfl (bsubst_upSub_underBinder _ T)

theorem bsubst_sndPath {n : Nat} (P : Tm Empty Φ n) (T : Tm Empty Φ 1) :
    Tm.bsubst (fun _ => P) (.let₁ sndTm (Tm.underBinder T)) = .let₁ (.let₂ P (.bv 0)) (onNewest T) :=
  congrArg₂ Tm.let₁ rfl (bsubst_upSub_underBinder _ T)

/-- **A free path at the extended environment** is the path at the old one. -/
theorem ext_free {n : Nat} {β : BoundCtx τ n} {X V : Tm Empty Φ n} {C D A B : τ}
    {T : Tm Empty Φ 1} (hX : HasType Φ Γ₀ β X (product C D)) (hV : HasType Φ Γ₀ β V A)
    (hpX : Pure pe X) (hpV : Pure pe V) (hT : HasType Φ Γ₀ (.snoc .nil C) T B) :
    Eqv pe Γ₀ β (Tm.bsubst (fun _ => extTm X V) (.let₁ fstTm (Tm.underBinder T)))
      (Tm.bsubst (fun _ => X) (.let₁ fstTm (Tm.underBinder T))) B := by
  rw [bsubst_fstPath, bsubst_fstPath]
  exact .let₁ (fst_extTm pe hX hV hpX hpV) (.refl (onNewest_hasType hT))

/-- **The newest bound path at the extended environment** is the new value. -/
theorem ext_bound_zero {n : Nat} {β : BoundCtx τ n} {X V : Tm Empty Φ n} {C D A : τ}
    (hX : HasType Φ Γ₀ β X (product C D)) (hV : HasType Φ Γ₀ β V A)
    (hpX : Pure pe X) (hpV : Pure pe V) :
    Eqv pe Γ₀ β (Tm.bsubst (fun _ => extTm X V) (.let₁ sndTm (Tm.underBinder sndTm))) V A := by
  rw [bsubst_sndPath]
  have hP : HasType Φ Γ₀ β (.pair (.let₂ X (.bv 0)) V) (product D A) := .pair (.let₂ hX (.bv (ι := 0))) hV
  have e1 := LocallyNameless.Equiv.let₁ (snd_extTm pe hX hV hpX hpV)
    (.refl (onNewest_hasType (β := β) (sndTm_hasType (X := D) (Y := A))))
  have e2 := let_onNewest pe hP (.pair (.let₂ hpX .bv) hpV) (sndTm_hasType (X := D) (Y := A))
  have e3 : Eqv pe Γ₀ β (.let₂ (.pair (.let₂ X (.bv 0)) V) (.bv 0)) V A := by
    have e : Eqv pe Γ₀ β (.let₂ (.pair (.let₂ X (.bv 0)) V) (.bv 0))
        (Tm.instantiate (Tm.lift V) (.let₂ X (.bv 0))) A :=
      pair_subst pe (A := D) (B := A) (C := A) (.let₂ hX (.bv (ι := 0))) hV (.bv (ι := 0))
        (.let₂ hpX .bv) hpV
    rwa [InitialProofs.instantiate_lift] at e
  exact e1.trans (e2.trans e3)

/-- **Bound path `j + 1` at the extended environment** is bound path `j` at the
old one. -/
theorem ext_bound_succ {n : Nat} {β : BoundCtx τ n} {X V : Tm Empty Φ n} {C D A B : τ}
    {T : Tm Empty Φ 1} (hX : HasType Φ Γ₀ β X (product C D)) (hV : HasType Φ Γ₀ β V A)
    (hpX : Pure pe X) (hpV : Pure pe V) (hT : HasType Φ Γ₀ (.snoc .nil D) T B) :
    Eqv pe Γ₀ β
      (Tm.bsubst (fun _ => extTm X V) (.let₁ sndTm (Tm.underBinder (.let₁ fstTm (Tm.underBinder T)))))
      (Tm.bsubst (fun _ => X) (.let₁ sndTm (Tm.underBinder T))) B := by
  rw [bsubst_sndPath, bsubst_sndPath, WhiskerProofs.onNewest_comp]
  have hP : HasType Φ Γ₀ β (.pair (.let₂ X (.bv 0)) V) (product D A) := .pair (.let₂ hX (.bv (ι := 0))) hV
  have hE := extTm_hasType hX hV
  have hF : HasType Φ Γ₀ (.snoc β (product D A)) (onNewest (fstTm (Φ := Φ))) D :=
    onNewest_hasType fstTm_hasType
  -- reassociate the two projections
  have e1 : Eqv pe Γ₀ β (.let₁ (.let₂ (extTm X V) (.bv 0)) (.let₁ (onNewest fstTm) (onNewest T)))
      (.let₁ (.let₁ (.let₂ (extTm X V) (.bv 0)) (onNewest fstTm)) (onNewest T)) B := by
    have e := LocallyNameless.Equiv.ax (pureEff := pe) (.sequencing (.bindLet _ _ _))
      (.let₁ (.let₁ (.let₂ hE (.bv (ι := 0))) hF) (onNewest_hasType hT))
      (.let₁ (.let₂ hE (.bv (ι := 0))) (.let₁ hF (HasType.underBinder (onNewest_hasType hT))))
    rw [WhiskerProofs.underBinder_onNewest] at e
    exact e.symm
  -- the first projection of the second projection is the old second projection
  have h1 := LocallyNameless.Equiv.let₁ (snd_extTm pe hX hV hpX hpV) (.refl hF)
  have h2 := let_onNewest pe hP (.pair (.let₂ hpX .bv) hpV) (fstTm_hasType (X := D) (Y := A))
  have h3 : Eqv pe Γ₀ β (.let₂ (.pair (.let₂ X (.bv 0)) V) (.bv 1)) (.let₂ X (.bv 0)) D :=
    pair_subst pe (A := D) (B := A) (C := D) (.let₂ hX (.bv (ι := 0))) hV (.bv (ι := 1))
      (.let₂ hpX .bv) hpV
  have head : Eqv pe Γ₀ β (.let₁ (.let₂ (extTm X V) (.bv 0)) (onNewest fstTm)) (.let₂ X (.bv 0)) D :=
    h1.trans (h2.trans h3)
  exact e1.trans (.let₁ head (.refl (onNewest_hasType hT)))

/-! ## The `let₁` repacking -/

/-- `assoc (pair x₁ x₀)`, the environment given to a `let₁` body. -/
abbrev repackTm : Tm Empty Φ 2 :=
  .let₂ (.pair (.bv 1) (.bv 0)) (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2))))

theorem instantiate_underBinder_underBinder (X : Tm Empty Φ 1) (P : Tm Empty Φ 2) :
    Tm.instantiate (Tm.underBinder (Tm.underBinder X)) P = Tm.bsubst (fun _ => P) X := by
  rw [Tm.underBinder, Tm.underBinder, Tm.rename_comp, Tm.instantiate, Tm.bsubst_rename]
  exact Tm.bsubst_congr (fun i => Fin.cases rfl (fun j => j.elim0) i) X

/-- Surjective pairing for the second-newest variable. -/
theorem surjective_pairing_one {C D A : τ} :
    Eqv pe Γ₀ ((BoundCtx.nil.snoc (product C D)).snoc A) (.bv 1 : Tm Empty Φ 2)
      (.pair (.let₂ (.bv 1) (.bv 1)) (.let₂ (.bv 1) (.bv 0))) (product C D) := by
  let β₂ := (BoundCtx.nil.snoc (product C D)).snoc A
  have s0 := ValueProofs.surjective_pairing pe (Φ := Φ) (β := β₂) (X := C) (Y := D)
  have hx : HasType Φ Γ₀ β₂ (.bv 1) (product C D) := .bv (ι := 1)
  have s1 := LocallyNameless.Equiv.let₁ (.refl hx) s0
  have s2 : Eqv pe Γ₀ β₂ (.let₁ (.bv 1) (.bv 0) : Tm Empty Φ 2) (.bv 1) (product C D) :=
    .ax (.structural (.letBeta .bv)) (.let₁ hx .bv) hx
  have hp : HasType Φ Γ₀ (β₂.snoc (product C D))
      (.pair (.let₂ (.bv 0) (.bv 1)) (.let₂ (.bv 0) (.bv 0))) (product C D) :=
    .pair (.let₂ .bv (.bv (ι := 1))) (.let₂ .bv .bv)
  have s3 : Eqv pe Γ₀ β₂ (.let₁ (.bv 1) (.pair (.let₂ (.bv 0) (.bv 1)) (.let₂ (.bv 0) (.bv 0))) : Tm Empty Φ 2)
      (.pair (.let₂ (.bv 1) (.bv 1)) (.let₂ (.bv 1) (.bv 0))) (product C D) :=
    .ax (.structural (.letBeta .bv)) (.let₁ hx hp) (.pair (.let₂ hx (.bv (ι := 1))) (.let₂ hx .bv))
  exact s2.symm.trans (s1.trans s3)

/-- **The reassociated pair is the explicit extension.** -/
theorem repack_ext {C D A : τ} :
    Eqv pe Γ₀ ((BoundCtx.nil.snoc (product C D)).snoc A) (repackTm (Φ := Φ))
      (extTm (.bv 1) (.bv 0)) (product C (product D A)) := by
  let β₂ := (BoundCtx.nil.snoc (product C D)).snoc A
  have hx : HasType Φ Γ₀ β₂ (.bv 1) (product C D) := .bv (ι := 1)
  have hv : HasType Φ Γ₀ β₂ (.bv 0) A := .bv
  have hc : HasType Φ Γ₀ ((β₂.snoc C).snoc D) (.pair (.bv 1) (.pair (.bv 0) (.bv 2)))
      (product C (product D A)) := .pair (.bv (ι := 1)) (.pair .bv (.bv (ι := 2)))
  have q1 : Eqv pe Γ₀ β₂ (repackTm (Φ := Φ)) (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2))))
      (product C (product D A)) :=
    pair_subst pe (A := product C D) (B := A) hx hv
      (.let₂ (.bv (ι := 1)) (.pair (.bv (ι := 1)) (.pair (.bv (ι := 0)) (.bv (ι := 2))))) .bv .bv
  have q2 := LocallyNameless.Equiv.let₂ (surjective_pairing_one pe (Φ := Φ) (C := C) (D := D) (A := A))
    (.refl hc)
  have hf : HasType Φ Γ₀ β₂ (.let₂ (.bv 1) (.bv 1)) C := .let₂ hx (.bv (ι := 1))
  have hs : HasType Φ Γ₀ β₂ (.let₂ (.bv 1) (.bv 0)) D := .let₂ hx .bv
  have q3 : Eqv pe Γ₀ β₂ (.let₂ (.pair (.let₂ (.bv 1) (.bv 1)) (.let₂ (.bv 1) (.bv 0)))
      (.pair (.bv 1) (.pair (.bv 0) (.bv 2))) : Tm Empty Φ 2)
      (extTm (.bv 1) (.bv 0)) (product C (product D A)) :=
    pair_subst pe hf hs hc (.let₂ .bv .bv) (.let₂ .bv .bv)
  exact q1.trans (q2.trans q3)

/-- **The `let₁` repacking**: the body runs on `assoc (pair x v)`. -/
theorem let₁_repack {C D A B : τ} {pb : Tm Empty Φ 1}
    (hpb : HasType Φ Γ₀ (.snoc .nil (product C (product D A))) pb B) :
    Eqv pe Γ₀ ((BoundCtx.nil.snoc (product C D)).snoc A)
      (.let₁ (.pair (.bv 1) (.bv 0))
        (Tm.underBinder (Tm.underBinder (.let₁ assocTm (Tm.underBinder pb)))))
      (Tm.bsubst (fun _ => repackTm) pb) B := by
  let β₂ := (BoundCtx.nil.snoc (product C D)).snoc A
  have hP : HasType Φ Γ₀ β₂ (.pair (.bv 1) (.bv 0)) (product (product C D) A) :=
    .pair (.bv (ι := 1)) .bv
  have hX : HasType Φ Γ₀ (.snoc .nil (product (product C D) A))
      (.let₁ assocTm (Tm.underBinder pb)) B :=
    .let₁ assocTm_hasType (HasType.underBinder hpb)
  have k1 := LocallyNameless.Equiv.ax (pureEff := pe) (.structural (.letBeta (.pair .bv .bv)))
    (.let₁ hP (HasType.underBinder (HasType.underBinder hX)))
    (HasType.instantiate (HasType.underBinder (HasType.underBinder hX)) hP)
  rw [instantiate_underBinder_underBinder, Tm.bsubst_let₁, bsubst_upSub_underBinder] at k1
  have hQ : HasType Φ Γ₀ β₂ (repackTm (Φ := Φ)) (product C (product D A)) :=
    .let₂ hP (.let₂ (.bv (ι := 1)) (.pair (.bv (ι := 1)) (.pair .bv (.bv (ι := 2)))))
  exact k1.trans (let_onNewest pe hQ (.let₂ (.pair .bv .bv) (.let₂ .bv (.pair .bv (.pair .bv .bv))))
    hpb)

/-! ## Any variable: surjective pairing and the repacking -/

/-- Surjective pairing for any variable of product type. -/
theorem surjective_pairing_bv {n : Nat} {β : BoundCtx τ n} (k : Fin n) {C D : τ}
    (hk : β.get k = product C D) :
    Eqv pe Γ₀ β (.bv k : Tm Empty Φ n) (.pair (.let₂ (.bv k) (.bv 1)) (.let₂ (.bv k) (.bv 0)))
      (product C D) := by
  have s0 := ValueProofs.surjective_pairing pe (Φ := Φ) (β := β) (X := C) (Y := D)
  have hx : HasType Φ Γ₀ β (.bv k) (product C D) := hk ▸ .bv
  have s1 := LocallyNameless.Equiv.let₁ (.refl hx) s0
  have s2 : Eqv pe Γ₀ β (.let₁ (.bv k) (.bv 0) : Tm Empty Φ n) (.bv k) (product C D) :=
    .ax (.structural (.letBeta .bv)) (.let₁ hx .bv) hx
  have hp : HasType Φ Γ₀ (β.snoc (product C D))
      (.pair (.let₂ (.bv 0) (.bv 1)) (.let₂ (.bv 0) (.bv 0))) (product C D) :=
    .pair (.let₂ .bv (.bv (ι := 1))) (.let₂ .bv .bv)
  have s3 : Eqv pe Γ₀ β (.let₁ (.bv k) (.pair (.let₂ (.bv 0) (.bv 1)) (.let₂ (.bv 0) (.bv 0))) :
      Tm Empty Φ n) (.pair (.let₂ (.bv k) (.bv 1)) (.let₂ (.bv k) (.bv 0))) (product C D) :=
    .ax (.structural (.letBeta .bv)) (.let₁ hx hp) (.pair (.let₂ hx (.bv (ι := 1))) (.let₂ hx .bv))
  exact s2.symm.trans (s1.trans s3)

/-- `assoc (pair xₖ x₀)`. -/
abbrev repackBvTm {n : Nat} (k : Fin (n + 1)) : Tm Empty Φ (n + 1) :=
  .let₂ (.pair (.bv k) (.bv 0)) (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2))))

/-- **The reassociated pair at any variable is the explicit extension.** -/
theorem repackBv_ext {n : Nat} {β : BoundCtx τ (n + 1)} (k : Fin (n + 1)) {C D A : τ}
    (hk : β.get k = product C D) (h0 : β.get 0 = A) :
    Eqv pe Γ₀ β (repackBvTm (Φ := Φ) k) (extTm (.bv k) (.bv 0)) (product C (product D A)) := by
  have hx : HasType Φ Γ₀ β (.bv k) (product C D) := hk ▸ .bv
  have hv : HasType Φ Γ₀ β (.bv 0) A := h0 ▸ .bv
  have hc : HasType Φ Γ₀ ((β.snoc C).snoc D) (.pair (.bv 1) (.pair (.bv 0) (.bv (Fin.succ (Fin.succ 0)))))
      (product C (product D A)) := .pair (.bv (ι := 1)) (.pair .bv (h0 ▸ .bv))
  have q1 : Eqv pe Γ₀ β (repackBvTm (Φ := Φ) k)
      (.let₂ (.bv k) (.pair (.bv 1) (.pair (.bv 0) (.bv (Fin.succ (Fin.succ 0))))))
      (product C (product D A)) :=
    pair_subst pe (A := product C D) (B := A) hx hv
      (.let₂ (.bv (ι := 1)) (.pair (.bv (ι := 1)) (.pair (.bv (ι := 0)) (.bv (ι := 2))))) .bv .bv
  have q2 := LocallyNameless.Equiv.let₂ (surjective_pairing_bv pe (Φ := Φ) k hk) (.refl hc)
  have hf : HasType Φ Γ₀ β (.let₂ (.bv k) (.bv 1)) C := .let₂ hx (.bv (ι := 1))
  have hs : HasType Φ Γ₀ β (.let₂ (.bv k) (.bv 0)) D := .let₂ hx .bv
  have q3 : Eqv pe Γ₀ β (.let₂ (.pair (.let₂ (.bv k) (.bv 1)) (.let₂ (.bv k) (.bv 0)))
      (.pair (.bv 1) (.pair (.bv 0) (.bv (Fin.succ (Fin.succ 0))))) : Tm Empty Φ (n + 1))
      (extTm (.bv k) (.bv 0)) (product C (product D A)) :=
    pair_subst pe hf hs hc (.let₂ .bv .bv) (.let₂ .bv .bv)
  exact q1.trans (q2.trans q3)

/-! ## The `case` repacking -/

theorem bsubst_bv_two (T : Tm Empty Φ 1) :
    Tm.bsubst (fun _ => (.bv 2 : Tm Empty Φ 3)) T =
      Tm.rename (Fin.cases 0 (fun i => i.succ.succ)) (Tm.lift T) := by
  rw [Tm.lift, Tm.rename_comp, ← Tm.bsubst_bv_eq_rename]
  exact Tm.bsubst_congr (fun i => Fin.cases rfl (fun j => j.elim0) i) T

/-- **The `case` repacking**: after distributing the kept environment into the
selected branch, each branch body runs on `assoc (pair x v)`, under the
scrutinee binder. -/
theorem case_repack {C D A B T : τ} {pl pr : Tm Empty Φ 1}
    (hpl : HasType Φ Γ₀ (.snoc .nil (product C (product D A))) pl T)
    (hpr : HasType Φ Γ₀ (.snoc .nil (product C (product D B))) pr T) :
    Eqv pe Γ₀ ((BoundCtx.nil.snoc (product C D)).snoc (coprod A B))
      (.let₁ (.pair (.bv 1) (.bv 0)) (Tm.underBinder (Tm.underBinder (.let₁ distInvTm (Tm.underBinder
        (descTm (.let₁ assocTm (Tm.underBinder pl)) (.let₁ assocTm (Tm.underBinder pr))))))))
      (.case (.bv 0) (Tm.bsubst (fun _ => repackBvTm 2) pl) (Tm.bsubst (fun _ => repackBvTm 2) pr))
      T := by
  let E := product C D
  let β₂ := (BoundCtx.nil.snoc E).snoc (coprod A B)
  have hP : HasType Φ Γ₀ β₂ (.pair (.bv 1) (.bv 0)) (product E (coprod A B)) :=
    .pair (.bv (ι := 1)) .bv
  have hXl : HasType Φ Γ₀ (.snoc .nil (product E A)) (.let₁ assocTm (Tm.underBinder pl)) T :=
    .let₁ assocTm_hasType (HasType.underBinder hpl)
  have hXr : HasType Φ Γ₀ (.snoc .nil (product E B)) (.let₁ assocTm (Tm.underBinder pr)) T :=
    .let₁ assocTm_hasType (HasType.underBinder hpr)
  have hDesc := descTm_hasType hXl hXr
  have hX : HasType Φ Γ₀ (.snoc .nil (product E (coprod A B)))
      (.let₁ distInvTm (Tm.underBinder (descTm (.let₁ assocTm (Tm.underBinder pl))
        (.let₁ assocTm (Tm.underBinder pr))))) T :=
    .let₁ distInvTm_hasType (HasType.underBinder hDesc)
  have k1 := LocallyNameless.Equiv.ax (pureEff := pe) (.structural (.letBeta (.pair .bv .bv)))
    (.let₁ hP (HasType.underBinder (HasType.underBinder hX)))
    (HasType.instantiate (HasType.underBinder (HasType.underBinder hX)) hP)
  rw [instantiate_underBinder_underBinder, Tm.bsubst_let₁, bsubst_upSub_underBinder] at k1
  have hc := DistributorProofs.distInvBody_hasType (Φ := Φ) (β := β₂) (X := E) (Y := A) (Z := B)
  have k2 : Eqv pe Γ₀ β₂ (Tm.bsubst (fun _ => (.pair (.bv 1) (.bv 0) : Tm Empty Φ 2)) distInvTm)
      (.case (.bv 0) (.inl (.pair (.bv 2) (.bv 0))) (.inr (.pair (.bv 2) (.bv 0))))
      (coprod (product E A) (product E B)) :=
    pair_subst pe (.bv (ι := 1)) .bv hc .bv .bv
  have k3 := LocallyNameless.Equiv.let₁ k2 (.refl (onNewest_hasType (β := β₂) hDesc))
  have hl : HasType Φ Γ₀ (β₂.snoc A) (.inl (.pair (.bv 2) (.bv 0)))
      (coprod (product E A) (product E B)) := .inl (.pair (.bv (ι := 2)) .bv)
  have hr : HasType Φ Γ₀ (β₂.snoc B) (.inr (.pair (.bv 2) (.bv 0)))
      (coprod (product E A) (product E B)) := .inr (.pair (.bv (ι := 2)) .bv)
  have k4 : Eqv pe Γ₀ β₂
      (.let₁ (.case (.bv 0) (.inl (.pair (.bv 2) (.bv 0))) (.inr (.pair (.bv 2) (.bv 0))))
        (onNewest (descTm (.let₁ assocTm (Tm.underBinder pl)) (.let₁ assocTm (Tm.underBinder pr)))))
      (.case (.bv 0)
        (.let₁ (.inl (.pair (.bv 2) (.bv 0)))
          (onNewest (descTm (.let₁ assocTm (Tm.underBinder pl)) (.let₁ assocTm (Tm.underBinder pr)))))
        (.let₁ (.inr (.pair (.bv 2) (.bv 0)))
          (onNewest (descTm (.let₁ assocTm (Tm.underBinder pl)) (.let₁ assocTm (Tm.underBinder pr))))))
      T := by
    have e := LocallyNameless.Equiv.ax (pureEff := pe) (.sequencing (.bindLetCase _ _ _ _))
      (.let₁ (.case (.bv (ι := 0)) hl hr) (onNewest_hasType hDesc))
      (.case (.bv (ι := 0)) (.let₁ hl (HasType.underBinder (onNewest_hasType hDesc)))
        (.let₁ hr (HasType.underBinder (onNewest_hasType hDesc))))
    rwa [WhiskerProofs.underBinder_onNewest] at e
  -- the selected branch
  have branch : ∀ {Y : τ} {inj : Tm Empty Φ 3} {X : Tm Empty Φ 1}
      (hinj : HasType Φ Γ₀ (β₂.snoc Y) inj (coprod (product E A) (product E B)))
      (hpinj : Pure pe inj)
      (hsel : Eqv pe Γ₀ (β₂.snoc Y)
        (.case inj (onNewest (.let₁ assocTm (Tm.underBinder pl)))
          (onNewest (.let₁ assocTm (Tm.underBinder pr))))
        (.let₁ (.pair (.bv 2) (.bv 0)) (onNewest X)) T)
      (hX' : HasType Φ Γ₀ (.snoc .nil (product E Y)) X T),
      Eqv pe Γ₀ (β₂.snoc Y)
        (.let₁ inj (onNewest (descTm (.let₁ assocTm (Tm.underBinder pl))
          (.let₁ assocTm (Tm.underBinder pr)))))
        (Tm.bsubst (fun _ => (.pair (.bv 2) (.bv 0) : Tm Empty Φ 3)) X) T := by
    intro Y inj X hinj hpinj hsel hX'
    have b1 := let_onNewest pe hinj hpinj hDesc
    rw [Tm.bsubst_case, bsubst_upSub_underBinder, bsubst_upSub_underBinder] at b1
    exact b1.trans (hsel.trans (let_onNewest pe (.pair (.bv (ι := 2)) .bv) (.pair .bv .bv) hX'))
  have bl := branch (Y := A) (X := .let₁ assocTm (Tm.underBinder pl)) hl (.inl (.pair .bv .bv))
    (.ax (.structural (.caseBetaL _ _ _))
      (.case hl (onNewest_hasType hXl) (onNewest_hasType hXr))
      (.let₁ (.pair (.bv (ι := 2)) .bv) (onNewest_hasType hXl))) hXl
  have br := branch (Y := B) (X := .let₁ assocTm (Tm.underBinder pr)) hr (.inr (.pair .bv .bv))
    (.ax (.structural (.caseBetaR _ _ _))
      (.case hr (onNewest_hasType hXl) (onNewest_hasType hXr))
      (.let₁ (.pair (.bv (ι := 2)) .bv) (onNewest_hasType hXr))) hXr
  rw [Tm.bsubst_let₁, bsubst_upSub_underBinder] at bl br
  have hQ : ∀ {Y : τ}, HasType Φ Γ₀ (β₂.snoc Y) (repackBvTm (Φ := Φ) (n := 2) 2)
      (product C (product D Y)) := fun {_} =>
    .let₂ (.pair (.bv (ι := 2)) .bv) (.let₂ (.bv (ι := 1)) (.pair (.bv (ι := 1)) (.pair .bv (.bv (ι := 2)))))
  have hpQ : Pure pe (repackBvTm (Φ := Φ) (n := 2) 2) :=
    .let₂ (.pair .bv .bv) (.let₂ .bv (.pair .bv (.pair .bv .bv)))
  have bl' := bl.trans (let_onNewest pe hQ hpQ hpl)
  have br' := br.trans (let_onNewest pe hQ hpQ hpr)
  exact k1.trans (k3.trans (k4.trans (LocallyNameless.Equiv.case (.refl .bv) bl' br')))

/-! ## The `let₂` repacking -/

/-- The repacked environment of a `let₂` body: `pair (fst x) (pair (pair (snd x) (fst p)) (snd p))`. -/
abbrev let₂EnvTm : Tm Empty Φ 2 :=
  .pair (.let₂ (.bv 1) (.bv 1))
    (.pair (.pair (.let₂ (.bv 1) (.bv 0)) (.let₂ (.bv 0) (.bv 1))) (.let₂ (.bv 0) (.bv 0)))

/-- It is the twice-iterated extension `ext (ext x (fst p)) (snd p)`. -/
theorem let₂Env_ext {C D A B : τ} :
    Eqv pe Γ₀ ((BoundCtx.nil.snoc (product C D)).snoc (product A B))
      (extTm (extTm (.bv 1) (.let₂ (.bv 0) (.bv 1))) (.let₂ (.bv 0) (.bv 0)))
      (let₂EnvTm (Φ := Φ)) (product C (product (product D A) B)) := by
  let β₂ := (BoundCtx.nil.snoc (product C D)).snoc (product A B)
  have hx : HasType Φ Γ₀ β₂ (.bv 1) (product C D) := .bv (ι := 1)
  have hf : HasType Φ Γ₀ β₂ (.let₂ (.bv 0) (.bv 1)) A := .let₂ .bv (.bv (ι := 1))
  have hs : HasType Φ Γ₀ β₂ (.let₂ (.bv 0) (.bv 0)) B := .let₂ .bv .bv
  have h₁ := fst_extTm pe hx hf .bv (.let₂ .bv .bv)
  have h₂ := snd_extTm pe hx hf .bv (.let₂ .bv .bv)
  exact .pair h₁ (.pair h₂ (.refl hs))

/-- **The `let₂` repacking**: the body runs on `let₂EnvTm`. -/
theorem let₂_repack {C D A B T : τ} {pc : Tm Empty Φ 1}
    (hpc : HasType Φ Γ₀ (.snoc .nil (product C (product (product D A) B))) pc T) :
    Eqv pe Γ₀ ((BoundCtx.nil.snoc (product C D)).snoc (product A B))
      (.let₁ (.pair (.bv 1) (.bv 0)) (Tm.underBinder (Tm.underBinder
        (.let₁ (.let₁ assocTm (Tm.underBinder (leftTm assocInvTm))) (Tm.underBinder pc)))))
      (Tm.bsubst (fun _ => let₂EnvTm) pc) T := by
  let E := product C D
  let β₂ := (BoundCtx.nil.snoc E).snoc (product A B)
  have hP : HasType Φ Γ₀ β₂ (.pair (.bv 1) (.bv 0)) (product E (product A B)) :=
    .pair (.bv (ι := 1)) .bv
  have hR : HasType Φ Γ₀ (.snoc .nil (product E (product A B)))
      (.let₁ assocTm (Tm.underBinder (leftTm assocInvTm))) (product C (product (product D A) B)) :=
    .let₁ assocTm_hasType (HasType.underBinder (leftTm_hasType assocInvTm_hasType))
  have hX := HasType.let₁ hR (HasType.underBinder hpc)
  have k1 := LocallyNameless.Equiv.ax (pureEff := pe) (.structural (.letBeta (.pair .bv .bv)))
    (.let₁ hP (HasType.underBinder (HasType.underBinder hX)))
    (HasType.instantiate (HasType.underBinder (HasType.underBinder hX)) hP)
  rw [instantiate_underBinder_underBinder, Tm.bsubst_let₁, bsubst_upSub_underBinder,
    Tm.bsubst_let₁, bsubst_upSub_underBinder] at k1
  -- the repacking term is the pure pair `let₂EnvTm`
  have hx : HasType Φ Γ₀ β₂ (.bv 1) E := .bv (ι := 1)
  have hp : HasType Φ Γ₀ β₂ (.bv 0) (product A B) := .bv
  have hext := extTm_hasType hx hp
  have r1 := LocallyNameless.Equiv.let₁ (repackBv_ext pe (Φ := Φ) (β := β₂) 1 (C := C) (D := D)
    (A := product A B) rfl rfl) (.refl (onNewest_hasType (β := β₂) (leftTm_hasType (Z := C)
      (assocInvTm_hasType (X := D) (Y := A) (Z := B)))))
  have r2 := let_onNewest pe hext (extTm_pure pe .bv .bv)
    (leftTm_hasType (Z := C) (assocInvTm_hasType (Φ := Φ) (X := D) (Y := A) (Z := B)))
  rw [WhiskerProofs.bsubst_leftTm] at r2
  have hsx : HasType Φ Γ₀ β₂ (.let₂ (.bv 1) (.bv 0)) D := .let₂ hx .bv
  have hb : HasType Φ Γ₀ β₂ (.pair (.let₂ (.bv 1) (.bv 0)) (.bv 0)) (product D (product A B)) :=
    .pair hsx hp
  have r3 := WhiskerProofs.left_on_pair pe (Z := C) (assocInvTm_hasType (Φ := Φ) (X := D) (Y := A) (Z := B))
    (.let₂ hx (.bv (ι := 1))) hb (.let₂ .bv .bv) (.pair (.let₂ .bv .bv) .bv)
  -- the inverse associator on `pair (snd x) p`
  have hc4 : HasType Φ Γ₀ ((β₂.snoc D).snoc (product A B))
      (.let₂ (.bv 0) (.pair (.pair (.bv 3) (.bv 1)) (.bv 0))) (product (product D A) B) :=
    .let₂ .bv (.pair (.pair (.bv (ι := 3)) (.bv (ι := 1))) .bv)
  have r4 : Eqv pe Γ₀ β₂ (Tm.bsubst (fun _ => (.pair (.let₂ (.bv 1) (.bv 0)) (.bv 0) : Tm Empty Φ 2))
        assocInvTm)
      (.let₂ (.bv 0) (.pair (.pair (.let₂ (.bv 3) (.bv 0)) (.bv 1)) (.bv 0)))
      (product (product D A) B) :=
    pair_subst pe hsx hp hc4 (.let₂ .bv .bv) .bv
  have hS : HasType Φ Γ₀ ((β₂.snoc A).snoc B)
      (.pair (.pair (.let₂ (.bv 3) (.bv 0)) (.bv 1)) (.bv 0)) (product (product D A) B) :=
    .pair (.pair (.let₂ (.bv (ι := 3)) .bv) (.bv (ι := 1))) .bv
  have r5 := LocallyNameless.Equiv.let₂ (surjective_pairing_bv pe (Φ := Φ) (β := β₂) 0 (C := A) (D := B) rfl)
    (.refl hS)
  have hf : HasType Φ Γ₀ β₂ (.let₂ (.bv 0) (.bv 1)) A := .let₂ hp (.bv (ι := 1))
  have hs : HasType Φ Γ₀ β₂ (.let₂ (.bv 0) (.bv 0)) B := .let₂ hp .bv
  have r6 : Eqv pe Γ₀ β₂ (.let₂ (.pair (.let₂ (.bv 0) (.bv 1)) (.let₂ (.bv 0) (.bv 0)))
        (.pair (.pair (.let₂ (.bv 3) (.bv 0)) (.bv 1)) (.bv 0)) : Tm Empty Φ 2)
      (.pair (.pair (.let₂ (.bv 1) (.bv 0)) (.let₂ (.bv 0) (.bv 1))) (.let₂ (.bv 0) (.bv 0)))
      (product (product D A) B) :=
    pair_subst pe hf hs hS (.let₂ .bv .bv) (.let₂ .bv .bv)
  have hW3 : HasType Φ Γ₀ (β₂.snoc (product (product D A) B)) (.pair (.let₂ (.bv 2) (.bv 1)) (.bv 0))
      (product C (product (product D A) B)) := .pair (.let₂ (.bv (ι := 2)) (.bv (ι := 1))) .bv
  have hIn : HasType Φ Γ₀ β₂
      (.pair (.pair (.let₂ (.bv 1) (.bv 0)) (.let₂ (.bv 0) (.bv 1))) (.let₂ (.bv 0) (.bv 0)))
      (product (product D A) B) := .pair (.pair hsx hf) hs
  have r7 : Eqv pe Γ₀ β₂
      (.let₁ (.pair (.pair (.let₂ (.bv 1) (.bv 0)) (.let₂ (.bv 0) (.bv 1))) (.let₂ (.bv 0) (.bv 0)))
        (.pair (.let₂ (.bv 2) (.bv 1)) (.bv 0)) : Tm Empty Φ 2)
      (let₂EnvTm (Φ := Φ)) (product C (product (product D A) B)) :=
    .ax (.structural (.letBeta (.pair (.pair (.let₂ .bv .bv) (.let₂ .bv .bv)) (.let₂ .bv .bv))))
      (.let₁ hIn hW3) (.pair (.let₂ hx (.bv (ι := 1))) hIn)
  have head := (LocallyNameless.Equiv.let₁ (r4.trans (r5.trans r6)) (.refl hW3)).trans r7
  have hRp : Eqv pe Γ₀ β₂
      (.let₁ (repackBvTm (Φ := Φ) (n := 1) 1) (onNewest (leftTm assocInvTm)))
      (let₂EnvTm (Φ := Φ)) (product C (product (product D A) B)) :=
    r1.trans (r2.trans (r3.trans head))
  have hW : HasType Φ Γ₀ β₂ (let₂EnvTm (Φ := Φ)) (product C (product (product D A) B)) :=
    .pair (.let₂ hx (.bv (ι := 1))) hIn
  exact k1.trans ((LocallyNameless.Equiv.let₁ hRp (.refl (onNewest_hasType hpc))).trans
    (let_onNewest pe hW (.pair (.let₂ .bv .bv) (.pair (.pair (.let₂ .bv .bv) (.let₂ .bv .bv))
      (.let₂ .bv .bv))) hpc))

/-- Destructuring the newest pair variable is the double instantiation with its
projections. -/
theorem let₂_unpack {C D A B T : τ} {Z : Tm Empty Φ 4}
    (hZ : HasType Φ Γ₀ ((((BoundCtx.nil.snoc (product C D)).snoc (product A B)).snoc A).snoc B) Z T) :
    Eqv pe Γ₀ ((BoundCtx.nil.snoc (product C D)).snoc (product A B)) (.let₂ (.bv 0) Z)
      (Tm.instantiate (Tm.instantiate Z (Tm.lift (.let₂ (.bv 0) (.bv 0)))) (.let₂ (.bv 0) (.bv 1))) T :=
  (LocallyNameless.Equiv.let₂ (surjective_pairing_bv pe (Φ := Φ) 0 (C := A) (D := B) rfl) (.refl hZ)).trans
    (pair_subst pe (.let₂ .bv (.bv (ι := 1))) (.let₂ .bv .bv) hZ (.let₂ .bv .bv) (.let₂ .bv .bv))

/-- The old paths after the `let₂` unpacking are their lifts. -/
theorem unpack_lift_lift (T : Tm Empty Φ 1) :
    Tm.instantiate (Tm.instantiate (Tm.underTwoBinders (Tm.lift (Tm.lift T)))
        (Tm.lift (.let₂ (.bv 0) (.bv 0)))) (.let₂ (.bv 0) (.bv 1)) = Tm.lift T := by
  rw [Tm.instantiate, Tm.instantiate, Tm.underTwoBinders, Tm.lift, Tm.lift, Tm.lift,
    Tm.rename_comp, Tm.rename_comp, Tm.bsubst_rename, Tm.bsubst_comp]
  exact (Tm.bsubst_congr (fun i => Fin.cases rfl (fun j => j.elim0) i) T).trans
    (Tm.bsubst_bv_eq_rename Fin.succ T)

theorem inst_inst_underTwoBinders_substAll {ν : Type} {n : Nat} (ρ : ν → Tm Empty Φ 3)
    (σ : Fin n → Tm Empty Φ 3) (t : Tm ν Φ n) (X : Tm Empty Φ 3) (Y : Tm Empty Φ 2) :
    Tm.instantiate (Tm.instantiate (Tm.underTwoBinders (substAll ρ σ t)) X) Y =
      substAll (fun x => Tm.instantiate (Tm.instantiate (Tm.underTwoBinders (ρ x)) X) Y)
        (fun i => Tm.instantiate (Tm.instantiate (Tm.underTwoBinders (σ i)) X) Y) t := by
  rw [Tm.underTwoBinders, PackingProofs.rename_substAll]
  simp only [Tm.instantiate]
  rw [PackingProofs.bsubst_substAll, PackingProofs.bsubst_substAll]
  rfl

end Silmaril.Isotope.LetCase.Syntactic.PackingBinderProofs
