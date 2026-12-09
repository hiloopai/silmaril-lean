module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.Values.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.Braiding.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.Premonoidal
public import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.Associator

/-! # Proofs: native structure maps against the projections

Whiskering, the associator and the swap, composed with the pure projections
`let₂ x x₁` and `let₂ x x₀`. Discarding the whiskered component needs the
whiskered arrow to be pure; keeping it does not.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic.ValueFreydProofs

open Silmaril.Isotope.LetCase.LocallyNameless (HasType Tm Pure)
open AssociatorProofs (pair_subst)
open WhiskerProofs (after_destructuring underBinder_eq_onNewest underBinder_onNewest)

local notation "Eqv" => Silmaril.Isotope.LetCase.LocallyNameless.Equiv

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

/-- Type a concrete structural term by its constructors. -/
local macro "tc" : tactic => `(tactic| repeat (first | exact HasType.bv | exact HasType.unit | apply HasType.pair | apply HasType.let₁ | apply HasType.let₂))

theorem instantiate_onNewest_bv {n : Nat} (f : Tm Empty Φ 1) (k : Fin (n + 1)) :
    Tm.instantiate (onNewest (n := n + 1) f) (.bv k) = Tm.rename (fun _ => k) f := by
  refine PremonoidalProofs.bsubst_rename_const _ _ _ ?_ f
  rfl

/-! ## Whiskering against the projections -/

/-- `f ▷ Z ≫ fst = fst ≫ f`, for any `f`. -/
theorem rightTm_fst {X X' Z : τ} {f : Tm Empty Φ 1} (hf : HasType Φ Γ₀ (.snoc .nil X) f X') :
    Eqv pe Γ₀ (.snoc .nil (product X Z)) (.let₁ (rightTm f) (Tm.underBinder fstTm))
      (.let₁ fstTm (Tm.underBinder f)) X' := by
  rw [underBinder_eq_onNewest fstTm, underBinder_eq_onNewest f]
  let Γ1 := BoundCtx.nil.snoc (product X Z)
  let Γ3 := (Γ1.snoc X).snoc Z
  have l1 := after_destructuring pe (HasType.bv (β := Γ1) (ι := 0)) (rightBody_hasType (Z := Z) hf)
    (fstTm_hasType (Y := Z))
  have l2 : Eqv pe Γ₀ Γ3 (.let₁ (rightBody f) (onNewest fstTm))
      (.let₁ (onSecond f) (.let₁ (.pair (.bv 0) (.bv 1)) (onNewest fstTm))) X' := by
    have e := LocallyNameless.Equiv.ax (pureEff := pe) (.sequencing (.bindLet _ _ _))
      (.let₁ (rightBody_hasType (Z := Z) hf) (onNewest_hasType (β := Γ3) (fstTm_hasType (Y := Z))))
      (.let₁ (onSecond_hasType hf) (.let₁ (.pair .bv (.bv (ι := 1)))
        (HasType.underBinder (onNewest_hasType fstTm_hasType))))
    rwa [underBinder_onNewest] at e
  have l3 : Eqv pe Γ₀ (Γ3.snoc X') (.let₁ (.pair (.bv 0) (.bv 1)) (onNewest (fstTm (Φ := Φ))))
      (.let₂ (.pair (.bv 0) (.bv 1)) (.bv 1)) X' :=
    .ax (.structural (.letBeta (.pair .bv .bv))) (.let₁ (by tc) (onNewest_hasType fstTm_hasType))
      (by tc)
  have l4 : Eqv pe Γ₀ (Γ3.snoc X') (.let₂ (.pair (.bv 0) (.bv 1)) (.bv 1) : Tm Empty Φ 4) (.bv 0) X' :=
    pair_subst pe (A := X') (B := Z) (by tc) (by tc) (by tc) .bv .bv
  have l5 : Eqv pe Γ₀ Γ3 (.let₁ (onSecond f) (.bv 0)) (onSecond f) X' :=
    .ax (.structural (.letEta _)) (.let₁ (onSecond_hasType hf) .bv) (onSecond_hasType hf)
  have lhs := l1.trans (LocallyNameless.Equiv.let₂ (.refl .bv) (l2.trans
    ((LocallyNameless.Equiv.let₁ (.refl (onSecond_hasType hf)) (l3.trans l4)).trans l5)))
  have r1 := after_destructuring pe (HasType.bv (β := Γ1) (ι := 0))
    (HasType.bv (β := Γ3) (ι := 1)) hf
  have r2 : Eqv pe Γ₀ Γ3 (.let₁ (.bv 1) (onNewest f)) (onSecond f) X' := by
    have e := LocallyNameless.Equiv.ax (pureEff := pe) (.structural (.letBeta .bv))
      (.let₁ (.bv (β := Γ3) (ι := 1)) (onNewest_hasType hf))
      (HasType.instantiate (onNewest_hasType hf) (.bv (β := Γ3) (ι := 1)))
    rwa [instantiate_onNewest_bv] at e
  exact lhs.trans (r1.trans (LocallyNameless.Equiv.let₂ (.refl .bv) r2)).symm

/-- `f ▷ Z ≫ snd = snd`, for pure `f`. -/
theorem rightTm_snd {X X' Z : τ} {f : Tm Empty Φ 1} (hf : HasType Φ Γ₀ (.snoc .nil X) f X')
    (hpf : Pure pe f) :
    Eqv pe Γ₀ (.snoc .nil (product X Z)) (.let₁ (rightTm f) (Tm.underBinder sndTm)) sndTm Z := by
  rw [underBinder_eq_onNewest sndTm]
  let Γ1 := BoundCtx.nil.snoc (product X Z)
  let Γ3 := (Γ1.snoc X).snoc Z
  have l1 := after_destructuring pe (HasType.bv (β := Γ1) (ι := 0)) (rightBody_hasType (Z := Z) hf)
    (sndTm_hasType (X := X'))
  have l2 : Eqv pe Γ₀ Γ3 (.let₁ (rightBody f) (onNewest sndTm))
      (.let₁ (onSecond f) (.let₁ (.pair (.bv 0) (.bv 1)) (onNewest sndTm))) Z := by
    have e := LocallyNameless.Equiv.ax (pureEff := pe) (.sequencing (.bindLet _ _ _))
      (.let₁ (rightBody_hasType (Z := Z) hf) (onNewest_hasType (β := Γ3) (sndTm_hasType (X := X'))))
      (.let₁ (onSecond_hasType hf) (.let₁ (.pair .bv (.bv (ι := 1)))
        (HasType.underBinder (onNewest_hasType sndTm_hasType))))
    rwa [underBinder_onNewest] at e
  have l3 : Eqv pe Γ₀ (Γ3.snoc X') (.let₁ (.pair (.bv 0) (.bv 1)) (onNewest (sndTm (Φ := Φ))))
      (.let₂ (.pair (.bv 0) (.bv 1)) (.bv 0)) Z :=
    .ax (.structural (.letBeta (.pair .bv .bv))) (.let₁ (by tc) (onNewest_hasType sndTm_hasType))
      (by tc)
  have l4 : Eqv pe Γ₀ (Γ3.snoc X') (.let₂ (.pair (.bv 0) (.bv 1)) (.bv 0) : Tm Empty Φ 4) (.bv 1) Z :=
    pair_subst pe (A := X') (B := Z) (by tc) (by tc) (by tc) .bv .bv
  have l5 : Eqv pe Γ₀ Γ3 (.let₁ (onSecond f) (.bv 1)) (.bv 0) Z :=
    .ax (.structural (.letBeta (hpf.rename _))) (.let₁ (onSecond_hasType hf) (.bv (ι := 1))) .bv
  exact l1.trans (LocallyNameless.Equiv.let₂ (.refl .bv) (l2.trans
    ((LocallyNameless.Equiv.let₁ (.refl (onSecond_hasType hf)) (l3.trans l4)).trans l5)))

/-- `Z ◁ f ≫ fst = fst`, for pure `f`. -/
theorem leftTm_fst {X X' Z : τ} {f : Tm Empty Φ 1} (hf : HasType Φ Γ₀ (.snoc .nil X) f X')
    (hpf : Pure pe f) :
    Eqv pe Γ₀ (.snoc .nil (product Z X)) (.let₁ (leftTm f) (Tm.underBinder fstTm)) fstTm Z := by
  rw [underBinder_eq_onNewest fstTm]
  let Γ1 := BoundCtx.nil.snoc (product Z X)
  let Γ3 := (Γ1.snoc Z).snoc X
  have l1 := after_destructuring pe (HasType.bv (β := Γ1) (ι := 0)) (leftBody_hasType (Z := Z) hf)
    (fstTm_hasType (Y := X'))
  have l2 : Eqv pe Γ₀ Γ3 (.let₁ (leftBody f) (onNewest fstTm))
      (.let₁ (onNewest f) (.let₁ (.pair (.bv 2) (.bv 0)) (onNewest fstTm))) Z := by
    have e := LocallyNameless.Equiv.ax (pureEff := pe) (.sequencing (.bindLet _ _ _))
      (.let₁ (leftBody_hasType (Z := Z) hf) (onNewest_hasType (β := Γ3) (fstTm_hasType (Y := X'))))
      (.let₁ (onNewest_hasType hf) (.let₁ (.pair (.bv (ι := 2)) .bv)
        (HasType.underBinder (onNewest_hasType fstTm_hasType))))
    rwa [underBinder_onNewest] at e
  have l3 : Eqv pe Γ₀ (Γ3.snoc X') (.let₁ (.pair (.bv 2) (.bv 0)) (onNewest (fstTm (Φ := Φ))))
      (.let₂ (.pair (.bv 2) (.bv 0)) (.bv 1)) Z :=
    .ax (.structural (.letBeta (.pair .bv .bv))) (.let₁ (by tc) (onNewest_hasType fstTm_hasType))
      (by tc)
  have l4 : Eqv pe Γ₀ (Γ3.snoc X') (.let₂ (.pair (.bv 2) (.bv 0)) (.bv 1) : Tm Empty Φ 4) (.bv 2) Z :=
    pair_subst pe (A := Z) (B := X') (by tc) (by tc) (by tc) .bv .bv
  have l5 : Eqv pe Γ₀ Γ3 (.let₁ (onNewest f) (.bv 2)) (.bv 1) Z :=
    .ax (.structural (.letBeta (hpf.rename _))) (.let₁ (onNewest_hasType hf) (.bv (ι := 2)))
      (.bv (ι := 1))
  exact l1.trans (LocallyNameless.Equiv.let₂ (.refl .bv) (l2.trans
    ((LocallyNameless.Equiv.let₁ (.refl (onNewest_hasType hf)) (l3.trans l4)).trans l5)))

/-- `Z ◁ f ≫ snd = snd ≫ f`, for any `f`. -/
theorem leftTm_snd {X X' Z : τ} {f : Tm Empty Φ 1} (hf : HasType Φ Γ₀ (.snoc .nil X) f X') :
    Eqv pe Γ₀ (.snoc .nil (product Z X)) (.let₁ (leftTm f) (Tm.underBinder sndTm))
      (.let₁ sndTm (Tm.underBinder f)) X' := by
  rw [underBinder_eq_onNewest sndTm, underBinder_eq_onNewest f]
  let Γ1 := BoundCtx.nil.snoc (product Z X)
  let Γ3 := (Γ1.snoc Z).snoc X
  have l1 := after_destructuring pe (HasType.bv (β := Γ1) (ι := 0)) (leftBody_hasType (Z := Z) hf)
    (sndTm_hasType (X := Z))
  have l2 : Eqv pe Γ₀ Γ3 (.let₁ (leftBody f) (onNewest sndTm))
      (.let₁ (onNewest f) (.let₁ (.pair (.bv 2) (.bv 0)) (onNewest sndTm))) X' := by
    have e := LocallyNameless.Equiv.ax (pureEff := pe) (.sequencing (.bindLet _ _ _))
      (.let₁ (leftBody_hasType (Z := Z) hf) (onNewest_hasType (β := Γ3) (sndTm_hasType (X := Z))))
      (.let₁ (onNewest_hasType hf) (.let₁ (.pair (.bv (ι := 2)) .bv)
        (HasType.underBinder (onNewest_hasType sndTm_hasType))))
    rwa [underBinder_onNewest] at e
  have l3 : Eqv pe Γ₀ (Γ3.snoc X') (.let₁ (.pair (.bv 2) (.bv 0)) (onNewest (sndTm (Φ := Φ))))
      (.let₂ (.pair (.bv 2) (.bv 0)) (.bv 0)) X' :=
    .ax (.structural (.letBeta (.pair .bv .bv))) (.let₁ (by tc) (onNewest_hasType sndTm_hasType))
      (by tc)
  have l4 : Eqv pe Γ₀ (Γ3.snoc X') (.let₂ (.pair (.bv 2) (.bv 0)) (.bv 0) : Tm Empty Φ 4) (.bv 0) X' :=
    pair_subst pe (A := Z) (B := X') (by tc) (by tc) (by tc) .bv .bv
  have l5 : Eqv pe Γ₀ Γ3 (.let₁ (onNewest f) (.bv 0)) (onNewest f) X' :=
    .ax (.structural (.letEta _)) (.let₁ (onNewest_hasType hf) .bv) (onNewest_hasType hf)
  have lhs := l1.trans (LocallyNameless.Equiv.let₂ (.refl .bv) (l2.trans
    ((LocallyNameless.Equiv.let₁ (.refl (onNewest_hasType hf)) (l3.trans l4)).trans l5)))
  have r1 := after_destructuring pe (HasType.bv (β := Γ1) (ι := 0))
    (HasType.bv (β := Γ3) (ι := 0)) hf
  have r2 : Eqv pe Γ₀ Γ3 (.let₁ (.bv 0) (onNewest f)) (onNewest f) X' := by
    have e := LocallyNameless.Equiv.ax (pureEff := pe) (.structural (.letBeta .bv))
      (.let₁ (.bv (β := Γ3) (ι := 0)) (onNewest_hasType hf))
      (HasType.instantiate (onNewest_hasType hf) (.bv (β := Γ3) (ι := 0)))
    rwa [instantiate_onNewest_bv] at e
  exact lhs.trans (r1.trans (LocallyNameless.Equiv.let₂ (.refl .bv) r2)).symm

/-! ## The associator against the projections -/

theorem assoc_fst {X Y Z : τ} :
    Eqv pe Γ₀ (.snoc .nil (product (product X Y) Z))
      (.let₁ (assocTm (Φ := Φ)) (Tm.underBinder fstTm)) (.let₁ fstTm (Tm.underBinder fstTm)) X := by
  rw [underBinder_eq_onNewest fstTm]
  let Γ1 := BoundCtx.nil.snoc (product (product X Y) Z)
  let Γ3 := (Γ1.snoc (product X Y)).snoc Z
  let Γ5 := (Γ3.snoc X).snoc Y
  have a1 : Eqv pe Γ₀ Γ1 (.let₁ (assocTm (Φ := Φ)) (onNewest fstTm))
      (.let₂ (.bv 0) (.let₁ (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2)))) (onNewest fstTm))) X :=
    after_destructuring pe .bv (by tc) (fstTm_hasType (Y := product Y Z))
  have a2 : Eqv pe Γ₀ Γ3
      (.let₁ (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2)))) (onNewest (fstTm (Φ := Φ))))
      (.let₂ (.bv 1) (.let₁ (.pair (.bv 1) (.pair (.bv 0) (.bv 2))) (onNewest fstTm))) X :=
    after_destructuring pe (.bv (ι := 1)) (by tc) (fstTm_hasType (Y := product Y Z))
  have a3 : Eqv pe Γ₀ Γ5 (.let₁ (.pair (.bv 1) (.pair (.bv 0) (.bv 2))) (onNewest (fstTm (Φ := Φ))))
      (.let₂ (.pair (.bv 1) (.pair (.bv 0) (.bv 2))) (.bv 1)) X :=
    .ax (.structural (.letBeta (.pair .bv (.pair .bv .bv))))
      (.let₁ (by tc) (onNewest_hasType fstTm_hasType)) (by tc)
  have a4 : Eqv pe Γ₀ Γ5 (.let₂ (.pair (.bv 1) (.pair (.bv 0) (.bv 2))) (.bv 1) : Tm Empty Φ 5)
      (.bv 1) X :=
    pair_subst pe (A := X) (B := product Y Z) (by tc) (by tc) (by tc) .bv (.pair .bv .bv)
  have r1 : Eqv pe Γ₀ Γ1 (.let₁ (fstTm (Φ := Φ)) (onNewest fstTm))
      (.let₂ (.bv 0) (.let₁ (.bv 1) (onNewest fstTm))) X :=
    after_destructuring pe .bv (.bv (β := Γ3) (ι := 1)) (fstTm_hasType (Y := Y))
  have r2 : Eqv pe Γ₀ Γ3 (.let₁ (.bv 1) (onNewest (fstTm (Φ := Φ)))) (.let₂ (.bv 1) (.bv 1)) X :=
    .ax (.structural (.letBeta .bv)) (.let₁ (.bv (ι := 1)) (onNewest_hasType fstTm_hasType)) (by tc)
  exact (a1.trans (LocallyNameless.Equiv.let₂ (.refl .bv) (a2.trans
    (LocallyNameless.Equiv.let₂ (.refl (.bv (ι := 1))) (a3.trans a4))))).trans
    (r1.trans (LocallyNameless.Equiv.let₂ (.refl .bv) r2)).symm

/-- `α ≫ snd` in normal form. -/
theorem assoc_snd {X Y Z : τ} :
    Eqv pe Γ₀ (.snoc .nil (product (product X Y) Z))
      (.let₁ (assocTm (Φ := Φ)) (Tm.underBinder sndTm))
      (.let₂ (.bv 0) (.let₂ (.bv 1) (.pair (.bv 0) (.bv 2)))) (product Y Z) := by
  rw [underBinder_eq_onNewest sndTm]
  let Γ1 := BoundCtx.nil.snoc (product (product X Y) Z)
  let Γ3 := (Γ1.snoc (product X Y)).snoc Z
  let Γ5 := (Γ3.snoc X).snoc Y
  have a1 : Eqv pe Γ₀ Γ1 (.let₁ (assocTm (Φ := Φ)) (onNewest sndTm))
      (.let₂ (.bv 0) (.let₁ (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2)))) (onNewest sndTm)))
      (product Y Z) :=
    after_destructuring pe .bv (by tc) (sndTm_hasType (X := X))
  have a2 : Eqv pe Γ₀ Γ3
      (.let₁ (.let₂ (.bv 1) (.pair (.bv 1) (.pair (.bv 0) (.bv 2)))) (onNewest (sndTm (Φ := Φ))))
      (.let₂ (.bv 1) (.let₁ (.pair (.bv 1) (.pair (.bv 0) (.bv 2))) (onNewest sndTm))) (product Y Z) :=
    after_destructuring pe (.bv (ι := 1)) (by tc) (sndTm_hasType (X := X))
  have a3 : Eqv pe Γ₀ Γ5 (.let₁ (.pair (.bv 1) (.pair (.bv 0) (.bv 2))) (onNewest (sndTm (Φ := Φ))))
      (.let₂ (.pair (.bv 1) (.pair (.bv 0) (.bv 2))) (.bv 0)) (product Y Z) :=
    .ax (.structural (.letBeta (.pair .bv (.pair .bv .bv))))
      (.let₁ (by tc) (onNewest_hasType sndTm_hasType)) (by tc)
  have a4 : Eqv pe Γ₀ Γ5 (.let₂ (.pair (.bv 1) (.pair (.bv 0) (.bv 2))) (.bv 0) : Tm Empty Φ 5)
      (.pair (.bv 0) (.bv 2)) (product Y Z) :=
    pair_subst pe (A := X) (B := product Y Z) (by tc) (by tc) (by tc) .bv (.pair .bv .bv)
  exact a1.trans (LocallyNameless.Equiv.let₂ (.refl .bv) (a2.trans
    (LocallyNameless.Equiv.let₂ (.refl (.bv (ι := 1))) (a3.trans a4))))

theorem assoc_snd_fst {X Y Z : τ} :
    Eqv pe Γ₀ (.snoc .nil (product (product X Y) Z))
      (.let₁ (.let₁ (assocTm (Φ := Φ)) (Tm.underBinder sndTm)) (Tm.underBinder fstTm))
      (.let₁ fstTm (Tm.underBinder sndTm)) Y := by
  have i := assoc_snd pe (X := X) (Y := Y) (Z := Z) (Φ := Φ)
  rw [underBinder_eq_onNewest fstTm, underBinder_eq_onNewest sndTm]
  rw [underBinder_eq_onNewest sndTm] at i
  let Γ1 := BoundCtx.nil.snoc (product (product X Y) Z)
  let Γ3 := (Γ1.snoc (product X Y)).snoc Z
  let Γ5 := (Γ3.snoc X).snoc Y
  have c0 := LocallyNameless.Equiv.let₁ i (.refl (onNewest_hasType (β := Γ1) (fstTm_hasType (Y := Z))))
  have a1 : Eqv pe Γ₀ Γ1 (.let₁ (.let₂ (.bv 0) (.let₂ (.bv 1) (.pair (.bv 0) (.bv 2)))) (onNewest fstTm))
      (.let₂ (.bv 0) (.let₁ (.let₂ (.bv 1) (.pair (.bv 0) (.bv 2))) (onNewest (fstTm (Φ := Φ))))) Y :=
    after_destructuring pe .bv (by tc) (fstTm_hasType (Y := Z))
  have a2 : Eqv pe Γ₀ Γ3 (.let₁ (.let₂ (.bv 1) (.pair (.bv 0) (.bv 2))) (onNewest (fstTm (Φ := Φ))))
      (.let₂ (.bv 1) (.let₁ (.pair (.bv 0) (.bv 2)) (onNewest fstTm))) Y :=
    after_destructuring pe (.bv (ι := 1)) (by tc) (fstTm_hasType (Y := Z))
  have a3 : Eqv pe Γ₀ Γ5 (.let₁ (.pair (.bv 0) (.bv 2)) (onNewest (fstTm (Φ := Φ))))
      (.let₂ (.pair (.bv 0) (.bv 2)) (.bv 1)) Y :=
    .ax (.structural (.letBeta (.pair .bv .bv))) (.let₁ (by tc) (onNewest_hasType fstTm_hasType))
      (by tc)
  have a4 : Eqv pe Γ₀ Γ5 (.let₂ (.pair (.bv 0) (.bv 2)) (.bv 1) : Tm Empty Φ 5) (.bv 0) Y :=
    pair_subst pe (A := Y) (B := Z) (by tc) (by tc) (by tc) .bv .bv
  have r1 : Eqv pe Γ₀ Γ1 (.let₁ (fstTm (Φ := Φ)) (onNewest sndTm))
      (.let₂ (.bv 0) (.let₁ (.bv 1) (onNewest sndTm))) Y :=
    after_destructuring pe .bv (.bv (β := Γ3) (ι := 1)) (sndTm_hasType (X := X))
  have r2 : Eqv pe Γ₀ Γ3 (.let₁ (.bv 1) (onNewest (sndTm (Φ := Φ)))) (.let₂ (.bv 1) (.bv 0)) Y :=
    .ax (.structural (.letBeta .bv)) (.let₁ (.bv (ι := 1)) (onNewest_hasType sndTm_hasType)) (by tc)
  exact (c0.trans (a1.trans (LocallyNameless.Equiv.let₂ (.refl .bv) (a2.trans
    (LocallyNameless.Equiv.let₂ (.refl (.bv (ι := 1))) (a3.trans a4)))))).trans
    (r1.trans (LocallyNameless.Equiv.let₂ (.refl .bv) r2)).symm

theorem assoc_snd_snd {X Y Z : τ} :
    Eqv pe Γ₀ (.snoc .nil (product (product X Y) Z))
      (.let₁ (.let₁ (assocTm (Φ := Φ)) (Tm.underBinder sndTm)) (Tm.underBinder sndTm)) sndTm Z := by
  have i := assoc_snd pe (X := X) (Y := Y) (Z := Z) (Φ := Φ)
  rw [underBinder_eq_onNewest sndTm]
  rw [underBinder_eq_onNewest sndTm] at i
  let Γ1 := BoundCtx.nil.snoc (product (product X Y) Z)
  let Γ3 := (Γ1.snoc (product X Y)).snoc Z
  let Γ5 := (Γ3.snoc X).snoc Y
  have c0 := LocallyNameless.Equiv.let₁ i (.refl (onNewest_hasType (β := Γ1) (sndTm_hasType (X := Y))))
  have a1 : Eqv pe Γ₀ Γ1 (.let₁ (.let₂ (.bv 0) (.let₂ (.bv 1) (.pair (.bv 0) (.bv 2)))) (onNewest sndTm))
      (.let₂ (.bv 0) (.let₁ (.let₂ (.bv 1) (.pair (.bv 0) (.bv 2))) (onNewest (sndTm (Φ := Φ))))) Z :=
    after_destructuring pe .bv (by tc) (sndTm_hasType (X := Y))
  have a2 : Eqv pe Γ₀ Γ3 (.let₁ (.let₂ (.bv 1) (.pair (.bv 0) (.bv 2))) (onNewest (sndTm (Φ := Φ))))
      (.let₂ (.bv 1) (.let₁ (.pair (.bv 0) (.bv 2)) (onNewest sndTm))) Z :=
    after_destructuring pe (.bv (ι := 1)) (by tc) (sndTm_hasType (X := Y))
  have a3 : Eqv pe Γ₀ Γ5 (.let₁ (.pair (.bv 0) (.bv 2)) (onNewest (sndTm (Φ := Φ))))
      (.let₂ (.pair (.bv 0) (.bv 2)) (.bv 0)) Z :=
    .ax (.structural (.letBeta (.pair .bv .bv))) (.let₁ (by tc) (onNewest_hasType sndTm_hasType))
      (by tc)
  have a4 : Eqv pe Γ₀ Γ5 (.let₂ (.pair (.bv 0) (.bv 2)) (.bv 0) : Tm Empty Φ 5) (.bv 2) Z :=
    pair_subst pe (A := Y) (B := Z) (by tc) (by tc) (by tc) .bv .bv
  -- an unused destructuring is dropped
  have d1 : Eqv pe Γ₀ Γ3 (.let₁ (.bv 1) (.bv 1) : Tm Empty Φ 3) (.bv 0) Z :=
    .ax (.structural (.letBeta .bv)) (.let₁ (.bv (ι := 1)) (.bv (ι := 1))) .bv
  have d2 : Eqv pe Γ₀ Γ3 (.let₁ (.let₂ (.bv 1) (.pair (.bv 1) (.bv 0))) (.bv 1) : Tm Empty Φ 3)
      (.let₁ (.bv 1) (.bv 1)) Z :=
    .let₁ (.ax (.structural (.pairEta _)) (by tc) (.bv (ι := 1))) (.refl (.bv (ι := 1)))
  have d3 : Eqv pe Γ₀ Γ3 (.let₁ (.let₂ (.bv 1) (.pair (.bv 1) (.bv 0))) (.bv 1) : Tm Empty Φ 3)
      (.let₂ (.bv 1) (.let₁ (.pair (.bv 1) (.bv 0)) (.bv 3))) Z :=
    .ax (.sequencing (.bindLetPair _ _ _)) (by tc) (by tc)
  have d4 : Eqv pe Γ₀ Γ5 (.let₁ (.pair (.bv 1) (.bv 0)) (.bv 3) : Tm Empty Φ 5) (.bv 2) Z :=
    .ax (.structural (.letBeta (.pair .bv .bv))) (by tc) .bv
  have drop : Eqv pe Γ₀ Γ3 (.let₂ (.bv 1) (.bv 2) : Tm Empty Φ 3) (.bv 0) Z :=
    (LocallyNameless.Equiv.let₂ (.refl (.bv (ι := 1))) d4).symm.trans (d3.symm.trans (d2.trans d1))
  exact c0.trans (a1.trans (LocallyNameless.Equiv.let₂ (.refl .bv) (a2.trans
    ((LocallyNameless.Equiv.let₂ (.refl (.bv (ι := 1))) (a3.trans a4)).trans drop))))

/-! ## The swap against the projections -/

theorem swap_fst {X Y : τ} :
    Eqv pe Γ₀ (.snoc .nil (product X Y)) (.let₁ (swapTm (Φ := Φ)) (Tm.underBinder fstTm)) sndTm Y := by
  rw [underBinder_eq_onNewest fstTm]
  let Γ3 := ((BoundCtx.nil.snoc (product X Y)).snoc X).snoc Y
  have s1 : Eqv pe Γ₀ (.snoc .nil (product X Y)) (.let₁ (swapTm (Φ := Φ)) (onNewest fstTm))
      (.let₂ (.bv 0) (.let₁ (.pair (.bv 0) (.bv 1)) (onNewest fstTm))) Y :=
    after_destructuring pe .bv (by tc) (fstTm_hasType (Y := X))
  have s2 : Eqv pe Γ₀ Γ3 (.let₁ (.pair (.bv 0) (.bv 1)) (onNewest (fstTm (Φ := Φ))))
      (.let₂ (.pair (.bv 0) (.bv 1)) (.bv 1)) Y :=
    .ax (.structural (.letBeta (.pair .bv .bv))) (.let₁ (by tc) (onNewest_hasType fstTm_hasType))
      (by tc)
  have s3 : Eqv pe Γ₀ Γ3 (.let₂ (.pair (.bv 0) (.bv 1)) (.bv 1) : Tm Empty Φ 3) (.bv 0) Y :=
    pair_subst pe (A := Y) (B := X) (by tc) (by tc) (by tc) .bv .bv
  exact s1.trans (LocallyNameless.Equiv.let₂ (.refl .bv) (s2.trans s3))

theorem swap_snd {X Y : τ} :
    Eqv pe Γ₀ (.snoc .nil (product X Y)) (.let₁ (swapTm (Φ := Φ)) (Tm.underBinder sndTm)) fstTm X := by
  rw [underBinder_eq_onNewest sndTm]
  let Γ3 := ((BoundCtx.nil.snoc (product X Y)).snoc X).snoc Y
  have s1 : Eqv pe Γ₀ (.snoc .nil (product X Y)) (.let₁ (swapTm (Φ := Φ)) (onNewest sndTm))
      (.let₂ (.bv 0) (.let₁ (.pair (.bv 0) (.bv 1)) (onNewest sndTm))) X :=
    after_destructuring pe .bv (by tc) (sndTm_hasType (X := Y))
  have s2 : Eqv pe Γ₀ Γ3 (.let₁ (.pair (.bv 0) (.bv 1)) (onNewest (sndTm (Φ := Φ))))
      (.let₂ (.pair (.bv 0) (.bv 1)) (.bv 0)) X :=
    .ax (.structural (.letBeta (.pair .bv .bv))) (.let₁ (by tc) (onNewest_hasType sndTm_hasType))
      (by tc)
  have s3 : Eqv pe Γ₀ Γ3 (.let₂ (.pair (.bv 0) (.bv 1)) (.bv 0) : Tm Empty Φ 3) (.bv 1) X :=
    pair_subst pe (A := Y) (B := X) (by tc) (by tc) (by tc) .bv .bv
  exact s1.trans (LocallyNameless.Equiv.let₂ (.refl .bv) (s2.trans s3))

end Silmaril.Isotope.LetCase.Syntactic.ValueFreydProofs
