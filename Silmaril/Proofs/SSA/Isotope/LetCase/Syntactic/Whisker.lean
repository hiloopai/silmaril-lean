module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.Whisker.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic
public import Silmaril.Raw.SSA.Isotope.LetCase.LocallyNameless.Purity

/-! # Proofs: native LetCase whiskering -/

public section

namespace Silmaril.Isotope.LetCase.Syntactic.WhiskerProofs

open Silmaril.Isotope.LetCase.LocallyNameless (HasType Tm Pure Refinement AbortEquiv TypedRelation
  PureTypedSubst)

local notation "Eqv" => Silmaril.Isotope.LetCase.LocallyNameless.Equiv

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

/-! ## Congruence -/

theorem left_congr {Q : TypedRelation Empty Φ τ} (hQ : SubstClosed pe Q) {Z X Y : τ}
    {f f' : Tm Empty Φ 1} (hf : Refinement pe Γ₀ Q (.snoc .nil X) f f' Y) :
    Refinement pe Γ₀ Q (.snoc .nil (product Z X)) (leftTm f) (leftTm f') (product Z Y) :=
  .let₂ (Refinement.refl .bv)
    (.let₁ (SyntacticProofs.refinement_rename pe hQ hf
      ⟨fun _ => 0, fun i => Fin.cases rfl (fun j => j.elim0) i⟩)
      (Refinement.refl (.pair (.bv (ι := 2)) .bv)))

theorem right_congr {Q : TypedRelation Empty Φ τ} (hQ : SubstClosed pe Q) {Z X Y : τ}
    {f f' : Tm Empty Φ 1} (hf : Refinement pe Γ₀ Q (.snoc .nil X) f f' Y) :
    Refinement pe Γ₀ Q (.snoc .nil (product X Z)) (rightTm f) (rightTm f') (product Y Z) :=
  .let₂ (Refinement.refl .bv)
    (.let₁ (SyntacticProofs.refinement_rename pe hQ hf
      ⟨fun _ => 1, fun i => Fin.cases rfl (fun j => j.elim0) i⟩)
      (Refinement.refl (.pair .bv (.bv (ι := 1)))))

/-! ## Term identities -/

theorem rename_onNewest {n m : Nat} (ρ : Fin (n + 1) → Fin (m + 1)) (h : ρ 0 = 0)
    (t : Tm Empty Φ 1) : Tm.rename ρ (onNewest (n := n) t) = onNewest t := by
  rw [Tm.rename_comp]
  exact Tm.rename_congr (fun _ => h) _

theorem underBinder_eq_onNewest (t : Tm Empty Φ 1) : Tm.underBinder t = onNewest (n := 1) t :=
  Tm.rename_congr (fun i => Fin.cases rfl (fun j => j.elim0) i) _

theorem underBinder_onNewest {n : Nat} (t : Tm Empty Φ 1) :
    Tm.underBinder (onNewest (n := n) t) = onNewest t :=
  rename_onNewest _ rfl _

theorem onNewest_comp {n : Nat} (f g : Tm Empty Φ 1) :
    onNewest (n := n) (.let₁ f (Tm.underBinder g)) = .let₁ (onNewest f) (onNewest g) := by
  simp only [Tm.rename, Tm.underBinder, Tm.rename_comp]
  congr 1
  exact Tm.rename_congr (fun i => Fin.cases rfl (fun j => j.elim0) i) _

theorem instantiate_leftBody {n : Nat} (t : Tm Empty Φ 1) (a : Tm Empty Φ (n + 1)) :
    Tm.instantiate (leftBody (n := n) t) a =
      .let₁ (Tm.bsubst (fun _ => a) t) (.pair (.bv 1) (.bv 0)) := by
  simp only [Tm.instantiate, Tm.bsubst, Tm.bsubst_rename]
  rfl

theorem instantiate_twice_leftBody {n : Nat} (t : Tm Empty Φ 1) (a b : Tm Empty Φ n) :
    Tm.instantiate (Tm.instantiate (leftBody t) (Tm.lift b)) a =
      .let₁ (Tm.bsubst (fun _ => b) t) (.pair (Tm.lift a) (.bv 0)) := by
  rw [instantiate_leftBody]
  simp only [Tm.instantiate, Tm.bsubst, Tm.bsubst_comp, Tm.lift, Tm.bsubst_rename, Fin.cases_succ]
  have hb : Tm.bsubst (fun i => .bv i) b = b := by rw [Tm.bsubst_bv_eq_rename, Tm.rename_id]
  rw [hb]
  rfl

theorem bsubst_leftTm {n : Nat} (σ : Fin 1 → Tm Empty Φ n) (t : Tm Empty Φ 1) :
    Tm.bsubst σ (leftTm t) = .let₂ (σ 0) (leftBody t) := by
  simp only [Tm.bsubst, leftBody, onNewest, ← Tm.bsubst_bv_eq_rename, Tm.bsubst_comp]
  rfl

theorem instantiate_onNewest_left {n : Nat} (t : Tm Empty Φ 1) (p : Tm Empty Φ n) :
    Tm.instantiate (onNewest (leftTm t)) p = .let₂ p (leftBody t) := by
  rw [Tm.instantiate, Tm.bsubst_rename, bsubst_leftTm]
  rfl

/-! ## Laws -/

theorem left_on_pair {n : Nat} {β : BoundCtx τ n} {Z A B : τ}
    {t : Tm Empty Φ 1} (h : HasType Φ Γ₀ (.snoc .nil A) t B)
    {a b : Tm Empty Φ n} (ha : HasType Φ Γ₀ β a Z)
    (hb : HasType Φ Γ₀ β b A) (hpa : Pure pe a) (hpb : Pure pe b) :
    Eqv pe Γ₀ β (.let₂ (.pair a b) (leftBody t))
      (.let₁ (Tm.bsubst (fun _ => b) t) (.pair (Tm.lift a) (.bv 0))) (product Z B) := by
  let ht := leftBody_hasType (β := β) (Z := Z) h
  let h₁ := HasType.instantiate ht (HasType.lift hb)
  let h₂ := HasType.instantiate h₁ ha
  refine (LocallyNameless.Equiv.ax (.structural (.pairBeta a b _)) (.let₂ (.pair ha hb) ht)
    (.let₁ ha (.let₁ (HasType.lift hb) ht))).trans ?_
  refine (LocallyNameless.Equiv.let₁ (.refl ha)
    (.ax (.structural (.letBeta (hpb.rename _))) (.let₁ (HasType.lift hb) ht) h₁)).trans ?_
  have e := LocallyNameless.Equiv.ax (pureEff := pe) (.structural (.letBeta hpa)) (.let₁ ha h₁) h₂
  rwa [instantiate_twice_leftBody] at e

theorem let_left_pair {n : Nat} {β : BoundCtx τ n} {Z A B : τ}
    {t : Tm Empty Φ 1} (h : HasType Φ Γ₀ (.snoc .nil A) t B)
    {a b : Tm Empty Φ n} (ha : HasType Φ Γ₀ β a Z)
    (hb : HasType Φ Γ₀ β b A) (hpa : Pure pe a) (hpb : Pure pe b) :
    Eqv pe Γ₀ β (.let₁ (.pair a b) (onNewest (leftTm t)))
      (.let₁ (Tm.bsubst (fun _ => b) t) (.pair (Tm.lift a) (.bv 0))) (product Z B) := by
  let p := HasType.pair ha hb
  let c := onNewest_hasType (β := β) (leftTm_hasType (Z := Z) h)
  have e := LocallyNameless.Equiv.ax (pureEff := pe) (.structural (.letBeta (.pair hpa hpb))) (.let₁ p c)
    (HasType.instantiate c p)
  rw [instantiate_onNewest_left] at e
  exact e.trans (left_on_pair pe h ha hb hpa hpb)

theorem left_body_comp {n : Nat} {β : BoundCtx τ n} {Z A B C : τ}
    {f g : Tm Empty Φ 1}
    (hf : HasType Φ Γ₀ (.snoc .nil A) f B) (hg : HasType Φ Γ₀ (.snoc .nil B) g C) :
    Eqv pe Γ₀ (.snoc (.snoc β Z) A)
      (.let₁ (leftBody f) (onNewest (leftTm g)))
      (leftBody (.let₁ f (Tm.underBinder g))) (product Z C) := by
  let γ := (β.snoc Z).snoc A
  let f' := onNewest_hasType (β := β.snoc Z) hf
  let g' := onNewest_hasType (β := γ) hg
  let p : HasType Φ Γ₀ (.snoc γ B) (.pair (.bv 2) (.bv 0)) (product Z B) :=
    .pair (.bv (ι := 2)) .bv
  let q : HasType Φ Γ₀ (.snoc γ C) (.pair (.bv 2) (.bv 0)) (product Z C) :=
    .pair (.bv (ι := 2)) .bv
  let k := onNewest_hasType (β := γ) (leftTm_hasType (Z := Z) hg)
  have e₁ := LocallyNameless.Equiv.ax (pureEff := pe) (.sequencing (.bindLet _ _ _)) (.let₁ (.let₁ f' p) k)
    (.let₁ f' (.let₁ p (HasType.underBinder k)))
  rw [underBinder_onNewest] at e₁
  have e₂ := let_left_pair pe hg
    (HasType.bv (β := .snoc γ B) (ι := 2)) (HasType.bv (β := .snoc γ B) (ι := 0)) .bv .bv
  have sub : Tm.bsubst (fun _ : Fin 1 => .bv (0 : Fin (n + 3))) g = onNewest g :=
    Tm.bsubst_bv_eq_rename (fun _ => 0) g
  rw [sub] at e₂
  have e₃ := LocallyNameless.Equiv.ax (pureEff := pe) (.sequencing (.bindLet _ _ _)) (.let₁ (.let₁ f' g') q)
    (.let₁ f' (.let₁ g' (HasType.underBinder q)))
  refine e₁.trans ((LocallyNameless.Equiv.let₁ (.refl f') e₂).trans ?_)
  rw [leftBody, onNewest_comp]
  exact e₃.symm

theorem after_destructuring {n : Nat} {β : BoundCtx τ n} {Z A B C : τ}
    {p : Tm Empty Φ n} {body : Tm Empty Φ (n + 2)} {k : Tm Empty Φ 1}
    (hp : HasType Φ Γ₀ β p (product Z A))
    (hb : HasType Φ Γ₀ (.snoc (.snoc β Z) A) body B)
    (hk : HasType Φ Γ₀ (.snoc .nil B) k C) :
    Eqv pe Γ₀ β (.let₁ (.let₂ p body) (onNewest k))
      (.let₂ p (.let₁ body (onNewest k))) C := by
  let c := onNewest_hasType (β := β) hk
  have e := LocallyNameless.Equiv.ax (pureEff := pe) (.sequencing (.bindLetPair _ _ _))
    (.let₁ (.let₂ hp hb) c) (.let₂ hp (.let₁ hb (HasType.underBinder (HasType.underBinder c))))
  rwa [underBinder_onNewest, underBinder_onNewest] at e

theorem left_id {Z A : τ} :
    Eqv pe Γ₀ (.snoc .nil (product Z A)) (leftTm (.bv 0 : Tm Empty Φ 1)) (.bv 0) (product Z A) := by
  have x : HasType Φ Γ₀ (.snoc .nil (product Z A)) (.bv 0) (product Z A) := .bv
  have body : HasType Φ Γ₀ (.snoc (.snoc (.snoc .nil (product Z A)) Z) A)
      (.pair (.bv 1) (.bv 0)) (product Z A) :=
    .pair (.bv (ι := 1)) .bv
  have step : HasType Φ Γ₀ (.snoc (.snoc (.snoc .nil (product Z A)) Z) A)
      (leftBody (.bv 0 : Tm Empty Φ 1)) (product Z A) :=
    leftBody_hasType (.bv (ι := 0) (β := .snoc .nil A))
  have e : Eqv pe Γ₀ _ (leftBody (.bv 0 : Tm Empty Φ 1)) (.pair (.bv 1) (.bv 0)) (product Z A) :=
    .ax (.structural (.letBeta .bv)) step body
  exact (LocallyNameless.Equiv.let₂ (.refl x) e).trans (.ax (.structural (.pairEta _)) (.let₂ x body) x)

theorem left_comp {Z A B C : τ} {f g : Tm Empty Φ 1}
    (hf : HasType Φ Γ₀ (.snoc .nil A) f B) (hg : HasType Φ Γ₀ (.snoc .nil B) g C) :
    Eqv pe Γ₀ (.snoc .nil (product Z A))
      (.let₁ (leftTm f) (Tm.underBinder (leftTm g)))
      (leftTm (.let₁ f (Tm.underBinder g))) (product Z C) := by
  have x : HasType Φ Γ₀ (.snoc .nil (product Z A)) (.bv 0) (product Z A) := .bv
  rw [underBinder_eq_onNewest (leftTm g)]
  exact (after_destructuring pe x (leftBody_hasType (Z := Z) hf) (leftTm_hasType (Z := Z) hg)).trans
    (.let₂ (.refl x) (left_body_comp pe hf hg))

theorem right_id {Z A : τ} :
    Eqv pe Γ₀ (.snoc .nil (product A Z)) (rightTm (.bv 0 : Tm Empty Φ 1)) (.bv 0) (product A Z) := by
  have x : HasType Φ Γ₀ (.snoc .nil (product A Z)) (.bv 0) (product A Z) := .bv
  have body : HasType Φ Γ₀ (.snoc (.snoc (.snoc .nil (product A Z)) A) Z)
      (.pair (.bv 1) (.bv 0)) (product A Z) :=
    .pair (.bv (ι := 1)) .bv
  have step : HasType Φ Γ₀ (.snoc (.snoc (.snoc .nil (product A Z)) A) Z)
      (.let₁ (onSecond (.bv 0 : Tm Empty Φ 1)) (.pair (.bv 0) (.bv 1))) (product A Z) :=
    .let₁ (onSecond_hasType (.bv (ι := 0) (β := .snoc .nil A))) (.pair .bv (.bv (ι := 1)))
  have e : Eqv pe Γ₀ _ (.let₁ (onSecond (.bv 0 : Tm Empty Φ 1)) (.pair (.bv 0) (.bv 1)))
      (.pair (.bv 1) (.bv 0)) (product A Z) :=
    .ax (.structural (.letBeta .bv)) step body
  exact (LocallyNameless.Equiv.let₂ (.refl x) e).trans
    (.ax (.structural (.pairEta _)) (.let₂ x body) x)

/-! ## Right whiskering preserves composition -/

theorem onSecond_comp {n : Nat} (f g : Tm Empty Φ 1) :
    onSecond (n := n) (.let₁ f (Tm.underBinder g)) = .let₁ (onSecond f) (onNewest g) := by
  simp only [Tm.rename, Tm.underBinder, Tm.rename_comp]
  congr 1
  exact Tm.rename_congr (fun i => Fin.cases rfl (fun j => j.elim0) i) _

theorem instantiate_twice_rightBody {n : Nat} (t : Tm Empty Φ 1) (a b : Tm Empty Φ n) :
    Tm.instantiate (Tm.instantiate (rightBody t) (Tm.lift b)) a =
      .let₁ (Tm.bsubst (fun _ => a) t) (.pair (.bv 0) (Tm.lift b)) := by
  simp only [Tm.instantiate, Tm.bsubst, Tm.bsubst_comp, Tm.bsubst_rename, Tm.lift]
  refine congrArg₂ Tm.let₁ rfl (congrArg₂ Tm.pair rfl ?_)
  change Tm.bsubst _ (Tm.rename Fin.succ (Tm.rename Fin.succ b)) = _
  rw [Tm.rename_comp, Tm.bsubst_rename, ← Tm.bsubst_bv_eq_rename]
  exact Tm.bsubst_congr (fun _ => rfl) _

theorem right_on_pair {n : Nat} {β : BoundCtx τ n} {Z A B : τ}
    {t : Tm Empty Φ 1} (h : HasType Φ Γ₀ (.snoc .nil A) t B)
    {a b : Tm Empty Φ n} (ha : HasType Φ Γ₀ β a A)
    (hb : HasType Φ Γ₀ β b Z) (hpa : Pure pe a) (hpb : Pure pe b) :
    Eqv pe Γ₀ β (.let₂ (.pair a b) (rightBody t))
      (.let₁ (Tm.bsubst (fun _ => a) t) (.pair (.bv 0) (Tm.lift b))) (product B Z) := by
  let ht := rightBody_hasType (β := β) (Z := Z) h
  let h₁ := HasType.instantiate ht (HasType.lift hb)
  let h₂ := HasType.instantiate h₁ ha
  refine (LocallyNameless.Equiv.ax (.structural (.pairBeta a b _)) (.let₂ (.pair ha hb) ht)
    (.let₁ ha (.let₁ (HasType.lift hb) ht))).trans ?_
  refine (LocallyNameless.Equiv.let₁ (.refl ha)
    (.ax (.structural (.letBeta (hpb.rename _))) (.let₁ (HasType.lift hb) ht) h₁)).trans ?_
  have e := LocallyNameless.Equiv.ax (pureEff := pe) (.structural (.letBeta hpa)) (.let₁ ha h₁) h₂
  rwa [instantiate_twice_rightBody] at e

theorem bsubst_rightTm {n : Nat} (σ : Fin 1 → Tm Empty Φ n) (t : Tm Empty Φ 1) :
    Tm.bsubst σ (rightTm t) = .let₂ (σ 0) (rightBody t) := by
  simp only [Tm.bsubst, rightBody, onSecond, ← Tm.bsubst_bv_eq_rename, Tm.bsubst_comp]
  rfl

theorem instantiate_onNewest_right {n : Nat} (t : Tm Empty Φ 1) (p : Tm Empty Φ n) :
    Tm.instantiate (onNewest (rightTm t)) p = .let₂ p (rightBody t) := by
  rw [Tm.instantiate, Tm.bsubst_rename, bsubst_rightTm]
  rfl

theorem let_right_pair {n : Nat} {β : BoundCtx τ n} {Z A B : τ}
    {t : Tm Empty Φ 1} (h : HasType Φ Γ₀ (.snoc .nil A) t B)
    {a b : Tm Empty Φ n} (ha : HasType Φ Γ₀ β a A)
    (hb : HasType Φ Γ₀ β b Z) (hpa : Pure pe a) (hpb : Pure pe b) :
    Eqv pe Γ₀ β (.let₁ (.pair a b) (onNewest (rightTm t)))
      (.let₁ (Tm.bsubst (fun _ => a) t) (.pair (.bv 0) (Tm.lift b))) (product B Z) := by
  let p := HasType.pair ha hb
  let c := onNewest_hasType (β := β) (rightTm_hasType (Z := Z) h)
  have e := LocallyNameless.Equiv.ax (pureEff := pe) (.structural (.letBeta (.pair hpa hpb)))
    (.let₁ p c) (HasType.instantiate c p)
  rw [instantiate_onNewest_right] at e
  exact e.trans (right_on_pair pe h ha hb hpa hpb)

theorem right_body_comp {n : Nat} {β : BoundCtx τ n} {Z A B C : τ}
    {f g : Tm Empty Φ 1}
    (hf : HasType Φ Γ₀ (.snoc .nil A) f B) (hg : HasType Φ Γ₀ (.snoc .nil B) g C) :
    Eqv pe Γ₀ (.snoc (.snoc β A) Z)
      (.let₁ (rightBody f) (onNewest (rightTm g)))
      (rightBody (.let₁ f (Tm.underBinder g))) (product C Z) := by
  let γ := (β.snoc A).snoc Z
  let f' := onSecond_hasType (β := β) (C := Z) hf
  let g' := onNewest_hasType (β := γ) hg
  let p : HasType Φ Γ₀ (.snoc γ B) (.pair (.bv 0) (.bv 1)) (product B Z) :=
    .pair .bv (.bv (ι := 1))
  let q : HasType Φ Γ₀ (.snoc γ C) (.pair (.bv 0) (.bv 1)) (product C Z) :=
    .pair .bv (.bv (ι := 1))
  let k := onNewest_hasType (β := γ) (rightTm_hasType (Z := Z) hg)
  have e₁ := LocallyNameless.Equiv.ax (pureEff := pe) (.sequencing (.bindLet _ _ _))
    (.let₁ (.let₁ f' p) k) (.let₁ f' (.let₁ p (HasType.underBinder k)))
  rw [underBinder_onNewest] at e₁
  have e₂ := let_right_pair pe hg
    (HasType.bv (β := .snoc γ B) (ι := 0)) (HasType.bv (β := .snoc γ B) (ι := 1)) .bv .bv
  have sub : Tm.bsubst (fun _ : Fin 1 => .bv (0 : Fin (n + 3))) g = onNewest g :=
    Tm.bsubst_bv_eq_rename (fun _ => 0) g
  rw [sub] at e₂
  have e₃ := LocallyNameless.Equiv.ax (pureEff := pe) (.sequencing (.bindLet _ _ _))
    (.let₁ (.let₁ f' g') q) (.let₁ f' (.let₁ g' (HasType.underBinder q)))
  refine e₁.trans ((LocallyNameless.Equiv.let₁ (.refl f') e₂).trans ?_)
  rw [rightBody, onSecond_comp]
  exact e₃.symm

theorem right_comp {Z A B C : τ} {f g : Tm Empty Φ 1}
    (hf : HasType Φ Γ₀ (.snoc .nil A) f B) (hg : HasType Φ Γ₀ (.snoc .nil B) g C) :
    Eqv pe Γ₀ (.snoc .nil (product A Z))
      (.let₁ (rightTm f) (Tm.underBinder (rightTm g)))
      (rightTm (.let₁ f (Tm.underBinder g))) (product C Z) := by
  have x : HasType Φ Γ₀ (.snoc .nil (product A Z)) (.bv 0) (product A Z) := .bv
  rw [underBinder_eq_onNewest (rightTm g)]
  exact (after_destructuring pe x (rightBody_hasType (Z := Z) hf) (rightTm_hasType (Z := Z) hg)).trans
    (.let₂ (.refl x) (right_body_comp pe hf hg))

end Silmaril.Isotope.LetCase.Syntactic.WhiskerProofs
