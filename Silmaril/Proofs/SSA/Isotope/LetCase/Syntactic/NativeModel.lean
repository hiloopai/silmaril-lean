module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.Unitors
public import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.ValueFreyd

/-! # Proofs: the native Freyd combinators on representatives

`extend` (duplicate, then left-whisker) evaluates a computation while keeping
its input: `let₁ (pair x x) (x₁ ◁ a)` is `let₁ a (pair x₁ x₀)`.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic.NativeModelProofs

open Silmaril.Isotope.LetCase.LocallyNameless (HasType Tm Pure)

local notation "Eqv" => Silmaril.Isotope.LetCase.LocallyNameless.Equiv

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

theorem extend_term {R A : τ} {a : Tm Empty Φ 1} (ha : HasType Φ Γ₀ (.snoc .nil R) a A) :
    Eqv pe Γ₀ (.snoc .nil R) (.let₁ (.pair (.bv 0) (.bv 0)) (Tm.underBinder (leftTm a)))
      (.let₁ a (.pair (.bv 1) (.bv 0))) (product R A) := by
  rw [WhiskerProofs.underBinder_eq_onNewest]
  have e := WhiskerProofs.let_left_pair pe (Z := R) ha (HasType.bv (β := .snoc .nil R) (ι := 0))
    (.bv (ι := 0)) .bv .bv
  rwa [UnitorProofs.bsubst_bv_zero_one] at e

theorem bind_term {R A B : τ} {a : Tm Empty Φ 1} {g : Tm Empty Φ 1}
    (ha : HasType Φ Γ₀ (.snoc .nil R) a A) (hg : HasType Φ Γ₀ (.snoc .nil (product R A)) g B) :
    Eqv pe Γ₀ (.snoc .nil R) (.let₁ (.let₁ a (.pair (.bv 1) (.bv 0))) (Tm.underBinder g))
      (.let₁ a (.let₁ (.pair (.bv 1) (.bv 0)) (Tm.underBinder (Tm.underBinder g)))) B :=
  .ax (.sequencing (.bindLet _ _ _)) (.let₁ (.let₁ ha (.pair (.bv (ι := 1)) .bv)) (HasType.underBinder hg))
    (.let₁ ha (.let₁ (.pair (.bv (ι := 1)) .bv) (HasType.underBinder (HasType.underBinder hg))))

/-! ## Sequential pairing -/

open AssociatorProofs (pair_subst)

/-- `x : R × A ⊢ let₁ (b (fst x)) (pair (snd x) x₀)`, at any depth. -/
abbrev pairInner {n : Nat} (b : Tm Empty Φ 1) : Tm Empty Φ (n + 1) :=
  .let₁ (.let₁ (.let₂ (.bv 0) (.bv 1)) (onNewest b)) (.pair (.let₂ (.bv 1) (.bv 0)) (.bv 0))

theorem underBinder_underBinder_pairInner (b : Tm Empty Φ 1) :
    Tm.underBinder (Tm.underBinder (pairInner (n := 0) b)) = pairInner (n := 2) b := by
  simp only [pairInner, onNewest, Tm.underBinder, Tm.rename_let₁, Tm.rename_comp]
  exact congrArg₂ Tm.let₁ (congrArg₂ Tm.let₁ rfl
    (Tm.rename_congr (fun i => Fin.cases rfl (fun j => j.elim0) i) b)) rfl

theorem instantiate_pairInner (b : Tm Empty Φ 1) :
    Tm.instantiate (pairInner (n := 2) b) (.pair (.bv 1) (.bv 0)) =
      .let₁ (.let₁ (.let₂ (.pair (.bv 1) (.bv 0)) (.bv 1)) (onNewest b))
        (.pair (.let₂ (.pair (.bv 2) (.bv 1)) (.bv 0)) (.bv 0)) := by
  simp only [pairInner, Tm.instantiate, Tm.bsubst_let₁]
  refine congrArg₂ Tm.let₁ (congrArg₂ Tm.let₁ rfl ?_) rfl
  refine PremonoidalProofs.bsubst_rename_const _ _ 0 ?_ b
  rfl

theorem lift_eq_onSecond (b : Tm Empty Φ 1) : Tm.lift b = onSecond (n := 0) b :=
  Tm.rename_congr (fun i => Fin.cases rfl (fun j => j.elim0) i) b

/-- **Sequential pairing on representatives.** Running `a`, keeping the input,
then running `b` on the kept input and repacking, is `pair a b`. -/
theorem pair_term {R A B : τ} {a b : Tm Empty Φ 1}
    (ha : HasType Φ Γ₀ (.snoc .nil R) a A) (hb : HasType Φ Γ₀ (.snoc .nil R) b B) :
    Eqv pe Γ₀ (.snoc .nil R)
      (.let₁ (.let₁ a (.pair (.bv 1) (.bv 0))) (Tm.underBinder
        (.let₁ (.let₁ (.let₁ fstTm (Tm.underBinder b)) (.pair (.bv 1) (.bv 0)))
          (Tm.underBinder (.pair (.let₁ fstTm (Tm.underBinder sndTm)) sndTm)))))
      (.pair a b) (product A B) := by
  rw [WhiskerProofs.underBinder_eq_onNewest b]
  let ΓP := BoundCtx.nil.snoc (product R A)
  let Γ2 := (BoundCtx.nil.snoc R).snoc A
  have hF : HasType Φ Γ₀ (.snoc .nil (product R A)) (.let₁ fstTm (onNewest b)) B :=
    .let₁ fstTm_hasType (onNewest_hasType hb)
  have hLt : HasType Φ Γ₀ (.snoc .nil (product (product R A) B))
      (.pair (.let₁ fstTm (Tm.underBinder sndTm)) sndTm) (product A B) :=
    .pair (.let₁ fstTm_hasType (HasType.underBinder sndTm_hasType)) sndTm_hasType
  have hInner : HasType Φ Γ₀ (.snoc .nil (product R A)) (pairInner (n := 0) b) (product A B) :=
    .let₁ hF (.pair (.let₂ (A := R) (B := A) (.bv (ι := 1)) (.bv (ι := 0))) (.bv (ι := 0)))
  -- the inner extension, repacked
  have e1 : Eqv pe Γ₀ ΓP
      (.let₁ (.let₁ (.let₁ fstTm (onNewest b)) (.pair (.bv 1) (.bv 0)))
        (Tm.underBinder (.pair (.let₁ fstTm (Tm.underBinder sndTm)) sndTm)))
      (.let₁ (.let₁ fstTm (onNewest b)) (.let₁ (.pair (.bv 1) (.bv 0))
        (Tm.underBinder (Tm.underBinder (.pair (.let₁ fstTm (Tm.underBinder sndTm)) sndTm)))))
      (product A B) :=
    .ax (.sequencing (.bindLet _ _ _)) (.let₁ (.let₁ hF (.pair (.bv (ι := 1)) .bv))
      (HasType.underBinder hLt))
      (.let₁ hF (.let₁ (.pair (.bv (ι := 1)) .bv) (HasType.underBinder (HasType.underBinder hLt))))
  let ΓPB := ΓP.snoc B
  have e2a : Eqv pe Γ₀ ΓPB
      (.let₁ (.pair (.bv 1) (.bv 0))
        (Tm.underBinder (Tm.underBinder (.pair (.let₁ fstTm (Tm.underBinder sndTm)) sndTm))))
      (.pair (.let₁ (.let₂ (.pair (.bv 1) (.bv 0)) (.bv 1)) (.let₂ (.bv 0) (.bv 0)))
        (.let₂ (.pair (.bv 1) (.bv 0)) (.bv 0))) (product A B) :=
    .ax (.structural (.letBeta (.pair .bv .bv)))
      (.let₁ (.pair (.bv (ι := 1)) .bv) (HasType.underBinder (HasType.underBinder hLt)))
      (.pair (.let₁ (.let₂ (.pair (.bv (ι := 1)) .bv) (.bv (ι := 1))) (.let₂ .bv .bv))
        (.let₂ (.pair (.bv (ι := 1)) .bv) .bv))
  have e2b : Eqv pe Γ₀ ΓPB (.let₂ (.pair (.bv 1) (.bv 0)) (.bv 1) : Tm Empty Φ 2) (.bv 1)
      (product R A) :=
    pair_subst pe (A := product R A) (B := B) .bv .bv (.bv (ι := 1)) .bv .bv
  have e2c : Eqv pe Γ₀ ΓPB (.let₂ (.pair (.bv 1) (.bv 0)) (.bv 0) : Tm Empty Φ 2) (.bv 0) B :=
    pair_subst pe (A := product R A) (B := B) (.bv (ι := 1)) .bv .bv .bv .bv
  have e2d : Eqv pe Γ₀ ΓPB (.let₁ (.bv 1) (.let₂ (.bv 0) (.bv 0)) : Tm Empty Φ 2)
      (.let₂ (.bv 1) (.bv 0)) A :=
    .ax (.structural (.letBeta .bv)) (.let₁ (.bv (ι := 1)) (.let₂ .bv .bv)) (.let₂ (.bv (ι := 1)) .bv)
  have e2 := e2a.trans (LocallyNameless.Equiv.pair
    ((LocallyNameless.Equiv.let₁ e2b (.refl (.let₂ (A := R) (B := A) (.bv (ι := 0)) (.bv (ι := 0))))).trans
      e2d) e2c)
  have i1 := e1.trans (LocallyNameless.Equiv.let₁ (.refl hF) e2)
  -- the outer extension
  have hEa : HasType Φ Γ₀ (.snoc .nil R) (.let₁ a (.pair (.bv 1) (.bv 0))) (product R A) :=
    .let₁ ha (.pair (.bv (ι := 1)) .bv)
  have hEb : HasType Φ Γ₀ (.snoc .nil (product R A))
      (.let₁ (.let₁ fstTm (onNewest b)) (.pair (.bv 1) (.bv 0))) (product (product R A) B) :=
    .let₁ hF (.pair (.bv (ι := 1)) .bv)
  have o0 := LocallyNameless.Equiv.let₁ (.refl hEa) (LocallyNameless.Equiv.underBinder (X := R) i1)
  have o1 : Eqv pe Γ₀ (.snoc .nil R) (.let₁ (.let₁ a (.pair (.bv 1) (.bv 0)))
        (Tm.underBinder (pairInner (n := 0) b)))
      (.let₁ a (.let₁ (.pair (.bv 1) (.bv 0))
        (Tm.underBinder (Tm.underBinder (pairInner (n := 0) b))))) (product A B) :=
    .ax (.sequencing (.bindLet _ _ _)) (.let₁ hEa (HasType.underBinder hInner))
      (.let₁ ha (.let₁ (.pair (.bv (ι := 1)) .bv) (HasType.underBinder (HasType.underBinder hInner))))
  rw [underBinder_underBinder_pairInner] at o1
  have hInner3 : HasType Φ Γ₀ (Γ2.snoc (product R A)) (pairInner (n := 2) b) (product A B) := by
    have h := HasType.underBinder (X := A) (HasType.underBinder (X := R) hInner)
    rwa [underBinder_underBinder_pairInner] at h
  have hP : HasType Φ Γ₀ Γ2 (.pair (.bv 1) (.bv 0)) (product R A) := .pair (.bv (ι := 1)) .bv
  have o2 : Eqv pe Γ₀ Γ2 (.let₁ (.pair (.bv 1) (.bv 0)) (pairInner (n := 2) b))
      (Tm.instantiate (pairInner (n := 2) b) (.pair (.bv 1) (.bv 0))) (product A B) :=
    .ax (.structural (.letBeta (.pair .bv .bv))) (.let₁ hP hInner3) (HasType.instantiate hInner3 hP)
  rw [instantiate_pairInner] at o2
  have o3 : Eqv pe Γ₀ Γ2 (.let₂ (.pair (.bv 1) (.bv 0)) (.bv 1) : Tm Empty Φ 2) (.bv 1) R :=
    pair_subst pe (A := R) (B := A) .bv .bv (.bv (ι := 1)) .bv .bv
  have o4 : Eqv pe Γ₀ Γ2 (.let₁ (.bv 1) (onNewest b)) (onSecond b) B := by
    have e := LocallyNameless.Equiv.ax (pureEff := pe) (.structural (.letBeta .bv))
      (.let₁ (.bv (β := Γ2) (ι := 1)) (onNewest_hasType hb))
      (HasType.instantiate (onNewest_hasType hb) (.bv (β := Γ2) (ι := 1)))
    rwa [ValueFreydProofs.instantiate_onNewest_bv] at e
  have o5 : Eqv pe Γ₀ (Γ2.snoc B) (.let₂ (.pair (.bv 2) (.bv 1)) (.bv 0) : Tm Empty Φ 3) (.bv 1) A :=
    pair_subst pe (A := R) (B := A) (.bv (ι := 2)) (.bv (ι := 1)) .bv .bv .bv
  have o6 := LocallyNameless.Equiv.let₁
    ((LocallyNameless.Equiv.let₁ o3 (.refl (onNewest_hasType hb))).trans o4)
    (LocallyNameless.Equiv.pair o5 (.refl (.bv (ι := 0))))
  have lhs := o0.trans (o1.trans (LocallyNameless.Equiv.let₁ (.refl ha) (o2.trans o6)))
  -- the pair, sequenced
  have p1 : Eqv pe Γ₀ (.snoc .nil R) (.pair a b) (.let₂ (.pair a b) (.pair (.bv 1) (.bv 0)))
      (product A B) :=
    (LocallyNameless.Equiv.ax (.structural (.pairEta _)) (.let₂ (.pair ha hb)
      (.pair (.bv (ι := 1)) .bv)) (.pair ha hb)).symm
  have p2 : Eqv pe Γ₀ (.snoc .nil R) (.let₂ (.pair a b) (.pair (.bv 1) (.bv 0)))
      (.let₁ a (.let₁ (Tm.lift b) (.pair (.bv 1) (.bv 0)))) (product A B) :=
    .ax (.structural (.pairBeta _ _ _)) (.let₂ (.pair ha hb) (.pair (.bv (ι := 1)) .bv))
      (.let₁ ha (.let₁ (HasType.lift hb) (.pair (.bv (ι := 1)) .bv)))
  rw [lift_eq_onSecond] at p2
  exact lhs.trans (p1.trans p2).symm

end Silmaril.Isotope.LetCase.Syntactic.NativeModelProofs
