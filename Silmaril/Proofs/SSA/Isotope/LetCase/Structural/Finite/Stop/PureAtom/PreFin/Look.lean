module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFin.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreEnum.Look

/-! # Proofs: curried lookup over finite input types

Signature-independent facts about finite literals, curried table terms, entry
projections and the lookup `FTy.look A x`: closed literals, lifting,
substitution, typing and purity. Then, at any purity test:
- `proj_table`: the entry of a pure table term at `p` is the term given for `p`;
- `fin_ext`: over a finite input, terms that agree at every literal are
  equivalent, by unit, case and pair eta;
- `look_lit`: the lookup at a literal is the table entry, by case, pair and
  `let` beta;
- `look_equiv`: `F ≡ look A X` when every entry of the pure table `X` is `F` at
  that input.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFinProofs

open LocallyNameless (Equiv HasType Pure Tm TypedRenaming)
open Reply (Γ₀ specialize)
open PreEnum (fstT sndT)
open PreFin
open PreFin.FTy
open PreEnumProofs (lift_bsubst_upSub)

set_option backward.isDefEq.respectTransparency false

variable {α Φ : Type} [HasTy Φ (Ty α)]

section Syntax

omit [HasTy Φ (Ty α)] in
theorem lit_rename {n m : Nat} {A : FTy} (p : A.Idx) (ρ : Fin n → Fin m) :
    (lit p : Tm Empty Φ n).rename ρ = lit p := by
  induction p with
  | here => rfl
  | inl p ih => exact congrArg Tm.inl ih
  | inr p ih => exact congrArg Tm.inr ih
  | pair p q ihp ihq => exact congrArg₂ Tm.pair ihp ihq

omit [HasTy Φ (Ty α)] in
theorem lit_bsubst {n m : Nat} {A : FTy} (p : A.Idx) (σ : Fin n → Tm Empty Φ m) :
    (lit p : Tm Empty Φ n).bsubst σ = lit p := by
  induction p with
  | here => rfl
  | inl p ih => exact congrArg Tm.inl ih
  | inr p ih => exact congrArg Tm.inr ih
  | pair p q ihp ihq => exact congrArg₂ Tm.pair ihp ihq

omit [HasTy Φ (Ty α)] in
theorem tableTm_lift {n : Nat} : (A : FTy) → (f : A.Idx → Tm Empty Φ n) →
    (tableTm A f).lift = tableTm A (fun p => (f p).lift)
  | .one, _ => rfl
  | .sum A B, f => by
    change Tm.pair (tableTm A _).lift (tableTm B _).lift = _
    rw [tableTm_lift A, tableTm_lift B]
    rfl
  | .prod A B, f => by
    change (tableTm A _).lift = _
    rw [tableTm_lift A]
    congr 1
    funext p
    exact tableTm_lift B _

omit [HasTy Φ (Ty α)] in
theorem proj_lift {n : Nat} {A : FTy} (p : A.Idx) (y : Tm Empty Φ n) :
    (proj p y).lift = proj p y.lift := by
  induction p generalizing y with
  | here => rfl
  | inl p ih => exact ih (fstT y)
  | inr p ih => exact ih (sndT y)
  | pair p q ihp ihq => exact (ihq (proj p y)).trans (congrArg (proj q) (ihp y))

omit [HasTy Φ (Ty α)] in
theorem proj_bsubst {n m : Nat} {A : FTy} (p : A.Idx) (y : Tm Empty Φ n)
    (σ : Fin n → Tm Empty Φ m) : (proj p y).bsubst σ = proj p (y.bsubst σ) := by
  induction p generalizing y with
  | here => rfl
  | inl p ih => exact ih (fstT y)
  | inr p ih => exact ih (sndT y)
  | pair p q ihp ihq => exact (ihq (proj p y)).trans (congrArg (proj q) (ihp y))

omit [HasTy Φ (Ty α)] in
/-- `look` commutes with substitutions fixing the input slot. -/
theorem look_bsubst : (A : FTy) → {n m : Nat} → (x : Tm Empty Φ (n + 1)) →
    (σ : Fin (n + 1) → Tm Empty Φ (m + 1)) → σ 0 = .bv 0 →
    (look A x).bsubst σ = look A (x.bsubst σ)
  | .one, _, _, _, _, _ => rfl
  | .sum A B, _, _, x, σ, h0 => by
    change Tm.case (σ 0) ((look A (fstT x.lift)).bsubst (Tm.upSub σ))
      ((look B (sndT x.lift)).bsubst (Tm.upSub σ)) = _
    rw [h0, look_bsubst A (fstT x.lift) (Tm.upSub σ) rfl,
      look_bsubst B (sndT x.lift) (Tm.upSub σ) rfl]
    change Tm.case (.bv 0) (look A (fstT ((x.lift).bsubst (Tm.upSub σ))))
      (look B (sndT ((x.lift).bsubst (Tm.upSub σ)))) = _
    rw [lift_bsubst_upSub]
    rfl
  | .prod A B, _, _, x, σ, h0 => by
    change Tm.let₂ (σ 0) (Tm.let₁ (Tm.let₁ (.bv 1)
        ((look A x.lift.lift.lift).bsubst (Tm.upSub (Tm.upSub (Tm.upSub σ)))))
      (Tm.let₁ (.bv 1) ((look B (.bv 1)).bsubst
        (Tm.upSub (Tm.upSub (Tm.upSub (Tm.upSub σ))))))) = _
    rw [h0, look_bsubst A (x.lift.lift.lift) (Tm.upSub (Tm.upSub (Tm.upSub σ))) rfl,
      look_bsubst B (.bv 1) (Tm.upSub (Tm.upSub (Tm.upSub (Tm.upSub σ)))) rfl, lift_bsubst_upSub,
      lift_bsubst_upSub, lift_bsubst_upSub]
    rfl

omit [HasTy Φ (Ty α)] in
theorem lift_instantiate {n : Nat} (t a : Tm Empty Φ n) : (t.lift).instantiate a = t := by
  rw [Tm.instantiate, Tm.lift, Tm.bsubst_rename]
  exact Tm.bsubst_id t

end Syntax

section Typing

theorem lit_typed {n : Nat} {β : BoundCtx (Ty α) n} {A : FTy} (p : A.Idx) :
    HasType Φ Γ₀ β (lit p) (A.ty (α := α)) :=
  (litDerivation p).toHasType

theorem tableTm_typed {n : Nat} {β : BoundCtx (Ty α) n} : (A : FTy) → {O : Ty α} →
    {f : A.Idx → Tm Empty Φ n} → (∀ p, HasType Φ Γ₀ β (f p) O) →
    HasType Φ Γ₀ β (tableTm A f) (tabTyOf O A)
  | .one, _, _, h => h .here
  | .sum A B, _, _, h => .pair (tableTm_typed A (fun p => h (.inl p)))
      (tableTm_typed B (fun p => h (.inr p)))
  | .prod A B, O, _, h => tableTm_typed (O := tabTyOf O B) A
      (fun p => tableTm_typed B (fun q => h (.pair p q)))

theorem proj_typed {n : Nat} {β : BoundCtx (Ty α) n} : {A : FTy} → {O : Ty α} → (p : A.Idx) →
    {y : Tm Empty Φ n} → HasType Φ Γ₀ β y (tabTyOf O A) → HasType Φ Γ₀ β (proj p y) O
  | _, _, .here, _, h => h
  | _, _, .inl p, _, h => proj_typed p (.let₂ h .bv)
  | _, _, .inr p, _, h => proj_typed p (.let₂ h .bv)
  | _, _, .pair p q, _, h => proj_typed q (proj_typed p h)

/-- `look A x` has the entry type. -/
theorem look_typed : (A : FTy) → {O : Ty α} → {n : Nat} → {γ : BoundCtx (Ty α) (n + 1)} →
    {x : Tm Empty Φ (n + 1)} → HasType Φ Γ₀ γ x (tabTyOf O A) →
    γ.get 0 = A.ty → HasType Φ Γ₀ γ (look A x) O
  | .one, _, _, _, _, hx, _ => hx
  | .sum A B, _, _, γ, x, hx, h0 => by
    have hy : HasType Φ Γ₀ γ (.bv 0) (FTy.ty (α := α) (.sum A B)) := h0 ▸ .bv
    exact .case hy (look_typed A (.let₂ hx.lift .bv) rfl) (look_typed B (.let₂ hx.lift .bv) rfl)
  | .prod A B, O, _, γ, x, hx, h0 => by
    have hy : HasType Φ Γ₀ γ (.bv 0) (FTy.ty (α := α) (.prod A B)) := h0 ▸ .bv
    exact .let₂ hy (.let₁ (.let₁ .bv (look_typed A hx.lift.lift.lift rfl))
      (.let₁ .bv (look_typed B (O := O) .bv rfl)))

end Typing

section Purity

variable {ε : Type} [HasEff Φ ε] {pe : ε}

omit [HasTy Φ (Ty α)] in
theorem lit_pure {n : Nat} {A : FTy} (p : A.Idx) : Pure pe (lit p : Tm Empty Φ n) := by
  induction p with
  | here => exact .unit
  | inl p ih => exact .inl ih
  | inr p ih => exact .inr ih
  | pair p q ihp ihq => exact .pair ihp ihq

omit [HasTy Φ (Ty α)] in
theorem tableTm_pure {n : Nat} : (A : FTy) → {f : A.Idx → Tm Empty Φ n} →
    (∀ p, Pure pe (f p)) → Pure pe (tableTm A f)
  | .one, _, h => h .here
  | .sum A B, _, h => .pair (tableTm_pure A (fun p => h (.inl p))) (tableTm_pure B (fun p => h (.inr p)))
  | .prod A B, _, h => tableTm_pure A (fun p => tableTm_pure B (fun q => h (.pair p q)))

omit [HasTy Φ (Ty α)] in
theorem proj_pure {n : Nat} {A : FTy} (p : A.Idx) {y : Tm Empty Φ n} (h : Pure pe y) :
    Pure pe (proj p y) := by
  induction p generalizing y with
  | here => exact h
  | inl p ih => exact ih (.let₂ h .bv)
  | inr p ih => exact ih (.let₂ h .bv)
  | pair p q ihp ihq => exact ihq (ihp h)

omit [HasTy Φ (Ty α)] in
theorem look_pure : (A : FTy) → {n : Nat} → {x : Tm Empty Φ (n + 1)} → Pure pe x →
    Pure pe (look A x)
  | .one, _, _, h => h
  | .sum A B, _, _, h => .case .bv (look_pure A (.let₂ (h.rename _) .bv))
      (look_pure B (.let₂ (h.rename _) .bv))
  | .prod A B, _, _, h => .let₂ .bv (.let₁ (.let₁ .bv (look_pure A
      (((h.rename _).rename _).rename _))) (.let₁ .bv (look_pure B .bv)))

end Purity

section Lit

omit [HasTy Φ (Ty α)] in
theorem look_up (A : FTy) {n m : Nat} (x : Tm Empty Φ (n + 1)) (σ : Fin n → Tm Empty Φ m) :
    (look A x).bsubst (Tm.upSub σ) = look A (x.bsubst (Tm.upSub σ)) :=
  look_bsubst A x _ rfl

omit [HasTy Φ (Ty α)] in
theorem lit_lift {n : Nat} {A : FTy} (p : A.Idx) : (lit p : Tm Empty Φ n).lift = lit p :=
  lit_rename p _

omit [HasTy Φ (Ty α)] in
theorem lift_bsubst_cases {n : Nat} (t a : Tm Empty Φ n) :
    (t.lift).bsubst (Fin.cases a Tm.bv) = t :=
  lift_instantiate t a

omit [HasTy Φ (Ty α)] in
theorem look_sum_inl {n : Nat} (A B : FTy) (X : Tm Empty Φ n) (p : A.Idx) :
    (look (.sum A B) X.lift).instantiate (lit (A := .sum A B) (.inl p)) =
      .case (.inl (lit p)) (look A (fstT X).lift) (look B (sndT X).lift) := by
  rw [Tm.instantiate]
  change Tm.case (.inl (lit p))
    ((look A (fstT X.lift.lift)).bsubst (Tm.upSub (Fin.cases (lit (.inl p)) Tm.bv)))
    ((look B (sndT X.lift.lift)).bsubst (Tm.upSub (Fin.cases (lit (.inl p)) Tm.bv))) = _
  rw [look_up A, look_up B]
  change Tm.case _ (look A (fstT ((X.lift.lift).bsubst (Tm.upSub (Fin.cases (lit (.inl p)) Tm.bv)))))
    (look B (sndT ((X.lift.lift).bsubst (Tm.upSub (Fin.cases (lit (.inl p)) Tm.bv))))) = _
  rw [lift_bsubst_upSub, lift_bsubst_cases]
  rfl

omit [HasTy Φ (Ty α)] in
theorem look_sum_inr {n : Nat} (A B : FTy) (X : Tm Empty Φ n) (p : B.Idx) :
    (look (.sum A B) X.lift).instantiate (lit (A := .sum A B) (.inr p)) =
      .case (.inr (lit p)) (look A (fstT X).lift) (look B (sndT X).lift) := by
  rw [Tm.instantiate]
  change Tm.case (.inr (lit p))
    ((look A (fstT X.lift.lift)).bsubst (Tm.upSub (Fin.cases (lit (.inr p)) Tm.bv)))
    ((look B (sndT X.lift.lift)).bsubst (Tm.upSub (Fin.cases (lit (.inr p)) Tm.bv))) = _
  rw [look_up A, look_up B]
  change Tm.case _ (look A (fstT ((X.lift.lift).bsubst (Tm.upSub (Fin.cases (lit (.inr p)) Tm.bv)))))
    (look B (sndT ((X.lift.lift).bsubst (Tm.upSub (Fin.cases (lit (.inr p)) Tm.bv))))) = _
  rw [lift_bsubst_upSub, lift_bsubst_cases]
  rfl

/-- The body of the product lookup, at the table `X`. -/
abbrev prodBody {n : Nat} (A B : FTy) (X : Tm Empty Φ n) : Tm Empty Φ (n + 2) :=
  .let₁ (.let₁ (.bv 1) (look A X.lift.lift.lift)) (.let₁ (.bv 1) (look B (.bv 1)))

omit [HasTy Φ (Ty α)] in
theorem look_prod_pair {n : Nat} (A B : FTy) (X : Tm Empty Φ n) (p : A.Idx) (q : B.Idx) :
    (look (.prod A B) X.lift).instantiate (lit (A := .prod A B) (.pair p q)) =
      .let₂ (.pair (lit p) (lit q)) (prodBody A B X) := by
  rw [Tm.instantiate]
  change Tm.let₂ (.pair (lit p) (lit q)) (Tm.let₁ (Tm.let₁ (.bv 1)
      ((look A X.lift.lift.lift.lift).bsubst
        (Tm.upSub (Tm.upSub (Tm.upSub (Fin.cases (lit (.pair p q)) Tm.bv))))))
    (Tm.let₁ (.bv 1) ((look B (.bv 1)).bsubst
      (Tm.upSub (Tm.upSub (Tm.upSub (Tm.upSub (Fin.cases (lit (.pair p q)) Tm.bv)))))))) = _
  rw [look_up A, look_up B, lift_bsubst_upSub, lift_bsubst_upSub,
    lift_bsubst_upSub, lift_bsubst_cases]
  rfl

omit [HasTy Φ (Ty α)] in
theorem prodBody_inst {n : Nat} (A B : FTy) (X : Tm Empty Φ n) (p : A.Idx) (q : B.Idx) :
    ((prodBody A B X).instantiate (lit q).lift).instantiate (lit p) =
      .let₁ (.let₁ (lit p) (look A X.lift)) (.let₁ (lit q) (look B (.bv 1))) := by
  have h1 : (prodBody A B X).instantiate (lit q).lift =
      .let₁ (.let₁ (.bv 0) (look A X.lift.lift)) (.let₁ (lit q) (look B (.bv 1))) := by
    rw [Tm.instantiate]
    change Tm.let₁ (Tm.let₁ (.bv 0) ((look A X.lift.lift.lift).bsubst
        (Tm.upSub (Fin.cases (lit q).lift Tm.bv))))
      (Tm.let₁ ((lit q).lift.lift) ((look B (.bv 1)).bsubst
        (Tm.upSub (Tm.upSub (Fin.cases (lit q).lift Tm.bv))))) = _
    rw [look_up A, look_up B, lift_bsubst_upSub, lift_bsubst_cases, lit_lift, lit_lift]
    rfl
  rw [h1, Tm.instantiate]
  change Tm.let₁ (Tm.let₁ (lit p) ((look A X.lift.lift).bsubst
      (Tm.upSub (Fin.cases (lit p) Tm.bv))))
    (Tm.let₁ ((lit q).bsubst (Tm.upSub (Fin.cases (lit p) Tm.bv)))
      ((look B (.bv 1)).bsubst (Tm.upSub (Tm.upSub (Fin.cases (lit p) Tm.bv))))) = _
  rw [look_up A, look_up B, lift_bsubst_upSub, lift_bsubst_cases,
    lit_bsubst]
  rfl

omit [HasTy Φ (Ty α)] in
theorem rest_inst {n : Nat} (B : FTy) (Y : Tm Empty Φ n) (q : B.Idx) :
    (Tm.let₁ (lit q) (look B (.bv 1)) : Tm Empty Φ (n + 1)).instantiate Y =
      .let₁ (lit q) (look B Y.lift) := by
  rw [Tm.instantiate]
  change Tm.let₁ ((lit q).bsubst (Fin.cases Y Tm.bv))
    ((look B (.bv 1)).bsubst (Tm.upSub (Fin.cases Y Tm.bv))) = _
  rw [lit_bsubst, look_up B]
  rfl

omit [HasTy Φ (Ty α)] in
theorem spec_inst {n : Nat} {A : FTy} (F : Tm Empty Φ (n + 1))
    (c : {m : Nat} → Tm Empty Φ m → Tm Empty Φ m)
    (hc : ∀ {m k : Nat} (w : Tm Empty Φ m) (τ : Fin m → Tm Empty Φ k), (c w).bsubst τ = c (w.bsubst τ))
    (p : A.Idx) :
    (specialize F (c (.bv 0))).instantiate (lit p) = F.instantiate (c (lit p)) := by
  rw [Tm.instantiate, specialize, Tm.bsubst_comp, Tm.instantiate]
  refine Tm.bsubst_congr (fun i => ?_) F
  cases i using Fin.cases with
  | zero => exact hc _ _
  | succ j => rfl

omit [HasTy Φ (Ty α)] in
theorem pairBody_inst {n : Nat} {A B : FTy} (F : Tm Empty Φ (n + 1)) (p : A.Idx) (q : B.Idx) :
    ((pairBody F).instantiate (lit q)).instantiate (lit p) = F.instantiate (lit (A := .prod A B) (.pair p q)) := by
  rw [Tm.instantiate, Tm.instantiate, pairBody, Tm.bsubst_comp, Tm.bsubst_comp, Tm.instantiate]
  refine Tm.bsubst_congr (fun i => ?_) F
  cases i using Fin.cases with
  | zero =>
    change Tm.pair (lit p) ((lit q).bsubst (Fin.cases (lit p) Tm.bv)) = Tm.pair (lit p) (lit q)
    rw [lit_bsubst]
  | succ j => rfl

end Lit

section Equiv

variable {ε : Type} [HasEff Φ ε] {pe : ε}

/-- Entry projection is a congruence. -/
theorem proj_congr {n : Nat} {β : BoundCtx (Ty α) n} : {A : FTy} → {O : Ty α} → (p : A.Idx) →
    {y y' : Tm Empty Φ n} → Equiv pe Γ₀ β y y' (tabTyOf O A) →
    Equiv pe Γ₀ β (proj p y) (proj p y') O
  | _, _, .here, _, _, h => h
  | _, _, .inl p, _, _, h => proj_congr p (.let₂ h (.refl .bv))
  | _, _, .inr p, _, _, h => proj_congr p (.let₂ h (.refl .bv))
  | _, _, .pair p q, _, _, h => proj_congr q (proj_congr p h)

/-- **The entry of a pure table term at `p` is the term given for `p`.** -/
theorem proj_table {n : Nat} {β : BoundCtx (Ty α) n} : {A : FTy} → {O : Ty α} → (p : A.Idx) →
    {f : A.Idx → Tm Empty Φ n} → (∀ q, Pure pe (f q)) → (∀ q, HasType Φ Γ₀ β (f q) O) →
    Equiv pe Γ₀ β (proj p (tableTm A f)) (f p) O
  | .one, _, .here, _, _, hf => .refl (hf .here)
  | .sum A B, _, .inl p, f, hp, hf => by
    have fst := Syntactic.OpenReflectionProofs.fst_pair pe
      (tableTm_typed A (fun q => hf (.inl q))) (tableTm_typed B (fun q => hf (.inr q)))
      (tableTm_pure A (fun q => hp (.inl q))) (tableTm_pure B (fun q => hp (.inr q)))
    exact (proj_congr p fst).trans (proj_table p (fun q => hp (.inl q)) (fun q => hf (.inl q)))
  | .sum A B, _, .inr p, f, hp, hf => by
    have snd := Syntactic.OpenReflectionProofs.snd_pair pe
      (tableTm_typed A (fun q => hf (.inl q))) (tableTm_typed B (fun q => hf (.inr q)))
      (tableTm_pure A (fun q => hp (.inl q))) (tableTm_pure B (fun q => hp (.inr q)))
    exact (proj_congr p snd).trans (proj_table p (fun q => hp (.inr q)) (fun q => hf (.inr q)))
  | .prod A B, O, .pair p q, f, hp, hf =>
    (proj_congr q (proj_table (O := tabTyOf O B) p
      (fun r => tableTm_pure B (fun s => hp (.pair r s)))
      (fun r => tableTm_typed B (fun s => hf (.pair r s))))).trans
      (proj_table q (fun s => hp (.pair p s)) (fun s => hf (.pair p s)))

/-- **Finite extensionality**: over a finite input, two terms that agree at every
literal agree. It uses unit eta, case eta and pair eta on the input. -/
theorem fin_ext : (A : FTy) → {m : Nat} → {γ : BoundCtx (Ty α) m} → {D : Ty α} →
    {F G : Tm Empty Φ (m + 1)} → HasType Φ Γ₀ (γ.snoc A.ty) F D →
    HasType Φ Γ₀ (γ.snoc A.ty) G D →
    (∀ p : A.Idx, Equiv pe Γ₀ γ (F.instantiate (lit p)) (G.instantiate (lit p)) D) →
    Equiv pe Γ₀ (γ.snoc A.ty) F G D
  | .one, _, _, _, F, G, hF, hG, h => by
    have uF := Stop.Pure.PureProofs.equiv_of_allTrue (pe := pe) (unit_replay hF)
    have uG := Stop.Pure.PureProofs.equiv_of_allTrue (pe := pe) (unit_replay hG)
    exact uF.trans ((h .here).lift.trans uG.symm)
  | .sum A B, _, γ, D, F, G, hF, hG, h => by
    have sF := Stop.Pure.PureProofs.equiv_of_allTrue (pe := pe) (split_slot hF)
    have sG := Stop.Pure.PureProofs.equiv_of_allTrue (pe := pe) (split_slot hG)
    have spec : ∀ {H : Tm Empty Φ (_ + 1)}, HasType Φ Γ₀ (γ.snoc (FTy.ty (α := α) (.sum A B))) H D →
        HasType Φ Γ₀ (γ.snoc A.ty) (specialize H (.inl (.bv 0))) D ∧
          HasType Φ Γ₀ (γ.snoc B.ty) (specialize H (.inr (.bv 0))) D := fun hH =>
      ⟨hH.bsubst (fun i => by
        cases i using Fin.cases with
        | zero => exact .inl .bv
        | succ j => exact .bv),
       hH.bsubst (fun i => by
        cases i using Fin.cases with
        | zero => exact .inr .bv
        | succ j => exact .bv)⟩
    have left := fin_ext A (spec hF).1 (spec hG).1 (fun p => by
      rw [spec_inst F Tm.inl (fun _ _ => rfl), spec_inst G Tm.inl (fun _ _ => rfl)]
      exact h (.inl p))
    have right := fin_ext B (spec hF).2 (spec hG).2 (fun p => by
      rw [spec_inst F Tm.inr (fun _ _ => rfl), spec_inst G Tm.inr (fun _ _ => rfl)]
      exact h (.inr p))
    exact sF.trans ((Equiv.case (.refl .bv) left.underBinder right.underBinder).trans sG.symm)
  | .prod A B, _, γ, _, F, G, hF, hG, h => by
    have pF := Stop.Pure.PureProofs.equiv_of_allTrue (pe := pe) (pair_replay hF)
    have pG := Stop.Pure.PureProofs.equiv_of_allTrue (pe := pe) (pair_replay hG)
    have inner := fin_ext B (γ := γ.snoc A.ty) (pairBody_typed hF) (pairBody_typed hG) (fun q =>
      fin_ext A (γ := γ) ((pairBody_typed hF).instantiate (lit_typed q))
        ((pairBody_typed hG).instantiate (lit_typed q)) (fun p => by
          rw [pairBody_inst, pairBody_inst]
          exact h (.pair p q)))
    exact pF.trans ((Equiv.let₂ (.refl .bv) inner.underTwoBinders).trans pG.symm)

/-- **Lookup at a literal is the table's entry**, derivably: case beta, pair beta
and `let`-beta on the pure literal and the pure table. -/
theorem look_lit : (A : FTy) → {O : Ty α} → {m : Nat} → {γ : BoundCtx (Ty α) m} →
    {X : Tm Empty Φ m} → Pure pe X → HasType Φ Γ₀ γ X (tabTyOf O A) → (p : A.Idx) →
    Equiv pe Γ₀ γ ((look A X.lift).instantiate (lit p)) (proj p X) O
  | .one, _, _, _, X, _, hx, .here => by
    change Equiv pe Γ₀ _ ((X.lift).instantiate _) X _
    rw [lift_instantiate]
    exact .refl hx
  | .sum A B, O, _, γ, X, hp, hx, .inl p => by
    rw [look_sum_inl]
    have hl : HasType Φ Γ₀ (γ.snoc A.ty) (look A (fstT X).lift) O :=
      look_typed A (.let₂ hx.lift .bv) rfl
    have hr : HasType Φ Γ₀ (γ.snoc B.ty) (look B (sndT X).lift) O :=
      look_typed B (.let₂ hx.lift .bv) rfl
    exact (Equiv.caseBetaL (lit_typed p) hl hr).trans
      ((Equiv.letBeta (lit_pure p) (lit_typed p) hl).trans
        (look_lit A (.let₂ hp .bv) (.let₂ hx .bv) p))
  | .sum A B, O, _, γ, X, hp, hx, .inr p => by
    rw [look_sum_inr]
    have hl : HasType Φ Γ₀ (γ.snoc A.ty) (look A (fstT X).lift) O :=
      look_typed A (.let₂ hx.lift .bv) rfl
    have hr : HasType Φ Γ₀ (γ.snoc B.ty) (look B (sndT X).lift) O :=
      look_typed B (.let₂ hx.lift .bv) rfl
    exact (Equiv.caseBetaR (lit_typed p) hl hr).trans
      ((Equiv.letBeta (lit_pure p) (lit_typed p) hr).trans
        (look_lit B (.let₂ hp .bv) (.let₂ hx .bv) p))
  | .prod A B, O, _, γ, X, hp, hx, .pair p q => by
    rw [look_prod_pair]
    have hc : HasType Φ Γ₀ ((γ.snoc A.ty).snoc B.ty) (prodBody A B X) O :=
      .let₁ (.let₁ .bv (look_typed A hx.lift.lift.lift rfl)) (.let₁ .bv (look_typed B .bv rfl))
    have step1 := Syntactic.OpenReflectionProofs.pair_subst pe (lit_typed p) (lit_typed q) hc
      (lit_pure p) (lit_pure q)
    rw [prodBody_inst] at step1
    have hrest : HasType Φ Γ₀ (γ.snoc (tabTyOf O B)) (.let₁ (lit q) (look B (.bv 1))) O :=
      .let₁ (lit_typed q) (look_typed B .bv rfl)
    have inner : Equiv pe Γ₀ γ (.let₁ (lit p) (look A X.lift)) (proj p X) (tabTyOf O B) :=
      (Equiv.letBeta (lit_pure p) (lit_typed p) (look_typed A hx.lift rfl)).trans
        (look_lit A hp hx p)
    have s3 := Equiv.letBeta (proj_pure p hp) (proj_typed p hx) hrest
    rw [rest_inst] at s3
    have s4 : Equiv pe Γ₀ γ (.let₁ (lit q) (look B (proj p X).lift)) (proj q (proj p X)) O :=
      (Equiv.letBeta (lit_pure q) (lit_typed q) (look_typed B (proj_typed p hx).lift rfl)).trans
        (look_lit B (proj_pure p hp) (proj_typed p hx) q)
    exact step1.trans ((Equiv.let₁ inner (.refl hrest)).trans (s3.trans s4))

/-- **Lookup reconstruction over a finite input**: if every entry of the pure
table `X` is `F` at that input, then `F ≡ look A X`, derivably. -/
theorem look_equiv (A : FTy) {O : Ty α} {m : Nat} {γ : BoundCtx (Ty α) m}
    {F : Tm Empty Φ (m + 1)} {X : Tm Empty Φ m}
    (hF : HasType Φ Γ₀ (γ.snoc A.ty) F O) (hx : HasType Φ Γ₀ γ X (tabTyOf O A)) (hp : Pure pe X)
    (h : ∀ p : A.Idx, Equiv pe Γ₀ γ (proj p X) (F.instantiate (lit p)) O) :
    Equiv pe Γ₀ (γ.snoc A.ty) F (look A X.lift) O :=
  fin_ext A hF (look_typed A hx.lift rfl) (fun p => (h p).symm.trans (look_lit A hp hx p).symm)

end Equiv

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFinProofs
