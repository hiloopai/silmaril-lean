module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreEnum.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Pure
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Extensional
public import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.OpenReflection

/-! # Proofs: looking up a typed truth table

The entry type `O` of a table is any type; `tabTyOf O A` is the table type.
`ETy.tabTy Out A` is the case `O = Out.ty`.

Signature-independent facts about enumeration literals, table terms, entry
projections and the lookup `look A x`:
- substitution and lifting: literals are closed, `look` commutes with
  substitutions fixing the input slot (`look_bsubst`);
- typing: `look A x` has the entry type when `x` has the table type;
- `proj_table`: the entry of a pure table term at `p` is the term given for `p`,
  by pure pair beta;
- **`look_equiv`**: if every entry of the table `x` is `F` at that input, then
  `F ≡ look A x`, derivably. The proof splits the input by case eta
  (`split_slot`) one level at a time, and a `unit` input by unit eta
  (`unit_replay`).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreEnumProofs

open LocallyNameless (Equiv HasType Pure Tm TypedRenaming)
open Reply (Γ₀ specialize)
open PreEnum
open PreEnum.ETy

set_option backward.isDefEq.respectTransparency false

variable {α Φ : Type} [HasTy Φ (Ty α)]

section Syntax

omit [HasTy Φ (Ty α)] in
theorem lift_bsubst_upSub {m k : Nat} (t : Tm Empty Φ m) (σ : Fin m → Tm Empty Φ k) :
    (t.lift).bsubst (Tm.upSub σ) = (t.bsubst σ).lift := by
  rw [Tm.lift, Tm.bsubst_rename, Tm.lift, Tm.rename_bsubst]
  rfl

omit [HasTy Φ (Ty α)] in
theorem lit_rename {n m : Nat} {A : ETy} (p : A.Idx) (ρ : Fin n → Fin m) :
    (lit p : Tm Empty Φ n).rename ρ = lit p := by
  induction p with
  | here => rfl
  | inl p ih => exact congrArg Tm.inl ih
  | inr p ih => exact congrArg Tm.inr ih

omit [HasTy Φ (Ty α)] in
theorem lit_bsubst {n m : Nat} {A : ETy} (p : A.Idx) (σ : Fin n → Tm Empty Φ m) :
    (lit p : Tm Empty Φ n).bsubst σ = lit p := by
  induction p with
  | here => rfl
  | inl p ih => exact congrArg Tm.inl ih
  | inr p ih => exact congrArg Tm.inr ih

omit [HasTy Φ (Ty α)] in
theorem tableTm_lift {n : Nat} : (A : ETy) → (f : A.Idx → Tm Empty Φ n) →
    (tableTm A f).lift = tableTm A (fun p => (f p).lift)
  | .one, _ => rfl
  | .sum A B, f => by
    change Tm.pair (tableTm A _).lift (tableTm B _).lift = _
    rw [tableTm_lift A, tableTm_lift B]
    rfl

omit [HasTy Φ (Ty α)] in
theorem proj_lift {n : Nat} {A : ETy} (p : A.Idx) (y : Tm Empty Φ n) :
    (proj p y).lift = proj p y.lift := by
  induction p generalizing y with
  | here => rfl
  | inl p ih => exact ih (fstT y)
  | inr p ih => exact ih (sndT y)

omit [HasTy Φ (Ty α)] in
/-- `look` commutes with substitutions fixing the input slot. -/
theorem look_bsubst : (A : ETy) → {n m : Nat} → (x : Tm Empty Φ (n + 1)) →
    (σ : Fin (n + 1) → Tm Empty Φ (m + 1)) → σ 0 = .bv 0 →
    (look A x).bsubst σ = look A (x.bsubst σ)
  | .one, _, _, _, _, _ => rfl
  | .sum A B, _, _, x, σ, h0 => by
    change Tm.case (σ 0) ((look A (fstT x.lift)).bsubst (Tm.upSub σ))
      ((look B (sndT x.lift)).bsubst (Tm.upSub σ)) = _
    rw [h0, look_bsubst A (fstT x.lift) (Tm.upSub σ) rfl, look_bsubst B (sndT x.lift) (Tm.upSub σ) rfl]
    change Tm.case (.bv 0) (look A (fstT ((x.lift).bsubst (Tm.upSub σ))))
      (look B (sndT ((x.lift).bsubst (Tm.upSub σ)))) = _
    rw [lift_bsubst_upSub]
    rfl

omit [HasTy Φ (Ty α)] in
/-- Instantiating a weakened body is specializing it. -/
theorem instantiate_underBinder {n : Nat} (k v : Tm Empty Φ (n + 1)) :
    Tm.instantiate k.underBinder v = specialize k v := by
  rw [Tm.instantiate, Tm.underBinder, Tm.bsubst_rename]
  exact Tm.bsubst_congr (Fin.cases rfl (fun _ => rfl)) k

end Syntax

section Typing

variable {O : Ty α}

theorem lit_typed {n : Nat} {β : BoundCtx (Ty α) n} {A : ETy} (p : A.Idx) :
    HasType Φ Γ₀ β (lit p) (A.ty (α := α)) := by
  induction p with
  | here => exact .unit
  | inl p ih => exact .inl ih
  | inr p ih => exact .inr ih

theorem tableTm_typed {n : Nat} {β : BoundCtx (Ty α) n} : (A : ETy) →
    {f : A.Idx → Tm Empty Φ n} → (∀ p, HasType Φ Γ₀ β (f p) O) →
    HasType Φ Γ₀ β (tableTm A f) (tabTyOf O A)
  | .one, _, h => h .here
  | .sum A B, _, h => .pair (tableTm_typed A (fun p => h (.inl p))) (tableTm_typed B (fun p => h (.inr p)))

theorem proj_typed {n : Nat} {β : BoundCtx (Ty α) n} {A : ETy} (p : A.Idx) {y : Tm Empty Φ n}
    (h : HasType Φ Γ₀ β y (tabTyOf O A)) : HasType Φ Γ₀ β (proj p y) O := by
  induction p generalizing y with
  | here => exact h
  | inl p ih => exact ih (.let₂ h .bv)
  | inr p ih => exact ih (.let₂ h .bv)

/-- `look A x` has the entry type. -/
theorem look_typed : (A : ETy) → {n : Nat} → {γ : BoundCtx (Ty α) (n + 1)} →
    {x : Tm Empty Φ (n + 1)} → HasType Φ Γ₀ γ x (tabTyOf O A) →
    γ.get 0 = A.ty → HasType Φ Γ₀ γ (look A x) O
  | .one, _, _, _, hx, _ => hx
  | .sum A B, _, γ, x, hx, h0 => by
    have hy : HasType Φ Γ₀ γ (.bv 0) (ETy.ty (α := α) (.sum A B)) := h0 ▸ .bv
    exact .case hy (look_typed A (.let₂ hx.lift .bv) rfl) (look_typed B (.let₂ hx.lift .bv) rfl)

end Typing

section Equiv

variable {ε : Type} [HasEff Φ ε] {pe : ε} {O : Ty α}

omit [HasTy Φ (Ty α)] in
theorem lit_pure {n : Nat} {A : ETy} (p : A.Idx) : Pure pe (lit p : Tm Empty Φ n) := by
  induction p with
  | here => exact .unit
  | inl p ih => exact .inl ih
  | inr p ih => exact .inr ih

omit [HasTy Φ (Ty α)] in
theorem tableTm_pure {n : Nat} : (A : ETy) → {f : A.Idx → Tm Empty Φ n} →
    (∀ p, Pure pe (f p)) → Pure pe (tableTm A f)
  | .one, _, h => h .here
  | .sum A B, _, h => .pair (tableTm_pure A (fun p => h (.inl p))) (tableTm_pure B (fun p => h (.inr p)))

/-- Entry projection is a congruence. -/
theorem proj_congr {n : Nat} {β : BoundCtx (Ty α) n} {A : ETy} (p : A.Idx) {y y' : Tm Empty Φ n}
    (h : Equiv pe Γ₀ β y y' (tabTyOf O A)) :
    Equiv pe Γ₀ β (proj p y) (proj p y') O := by
  induction p generalizing y y' with
  | here => exact h
  | inl p ih => exact ih (.let₂ h (.refl .bv))
  | inr p ih => exact ih (.let₂ h (.refl .bv))

/-- **The entry of a pure table term at `p` is the term given for `p`.** -/
theorem proj_table {n : Nat} {β : BoundCtx (Ty α) n} : {A : ETy} → (p : A.Idx) →
    {f : A.Idx → Tm Empty Φ n} → (∀ q, Pure pe (f q)) →
    (∀ q, HasType Φ Γ₀ β (f q) O) →
    Equiv pe Γ₀ β (proj p (tableTm A f)) (f p) O
  | .one, .here, _, _, hf => .refl (hf .here)
  | .sum A B, .inl p, f, hp, hf => by
    have fst := Syntactic.OpenReflectionProofs.fst_pair pe
      (tableTm_typed (O := O) A (fun q => hf (.inl q)))
      (tableTm_typed (O := O) B (fun q => hf (.inr q)))
      (tableTm_pure A (fun q => hp (.inl q))) (tableTm_pure B (fun q => hp (.inr q)))
    exact (proj_congr p fst).trans (proj_table p (fun q => hp (.inl q)) (fun q => hf (.inl q)))
  | .sum A B, .inr p, f, hp, hf => by
    have snd := Syntactic.OpenReflectionProofs.snd_pair pe
      (tableTm_typed (O := O) A (fun q => hf (.inl q)))
      (tableTm_typed (O := O) B (fun q => hf (.inr q)))
      (tableTm_pure A (fun q => hp (.inl q))) (tableTm_pure B (fun q => hp (.inr q)))
    exact (proj_congr p snd).trans (proj_table p (fun q => hp (.inr q)) (fun q => hf (.inr q)))

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- Instantiating a specialized branch at a literal. -/
theorem branch_instantiate {n : Nat} {A : ETy} (F : Tm Empty Φ (n + 1))
    (c : Tm Empty Φ (n + 1) → Tm Empty Φ (n + 1)) (c' : Tm Empty Φ n → Tm Empty Φ n)
    (hc : ∀ (w : Tm Empty Φ (n + 1)) (τ : Fin (n + 1) → Tm Empty Φ (n + 1)),
      (c w).bsubst τ = c (w.bsubst τ))
    (hl : ∀ q : A.Idx, c (lit q) = (c' (lit q)).lift) (q : A.Idx) :
    ((specialize F (c (.bv 0))).underBinder).instantiate (lit q) =
      (F.instantiate (c' (lit q))).lift := by
  rw [instantiate_underBinder, specialize, specialize, Tm.bsubst_comp, Tm.instantiate, Tm.lift,
    Tm.rename_bsubst]
  refine Tm.bsubst_congr (fun i => ?_) F
  cases i using Fin.cases with
  | zero =>
    change (c (.bv 0)).bsubst _ = Tm.rename Fin.succ (c' (lit q))
    rw [hc]
    exact hl q
  | succ j => rfl

/-- **Lookup reconstruction**: if every entry of the table `x` is `F` at that
input, then `F ≡ look A x`, derivably at any purity test. -/
theorem look_equiv : (A : ETy) → {m : Nat} → {γ : BoundCtx (Ty α) m} →
    {F : Tm Empty Φ (m + 1)} → {x : Tm Empty Φ m} →
    HasType Φ Γ₀ (γ.snoc A.ty) F O → HasType Φ Γ₀ γ x (tabTyOf O A) →
    (∀ p : A.Idx, Equiv pe Γ₀ γ (proj p x) (F.instantiate (lit p)) O) →
    Equiv pe Γ₀ (γ.snoc A.ty) F (look A x.lift) O
  | .one, _, _, F, x, hF, _, hx => by
    have unit := Stop.Pure.PureProofs.equiv_of_allTrue (pe := pe) (unit_replay hF)
    exact unit.trans ((hx .here).symm.lift)
  | .sum A B, _, γ, F, x, hF, hxT, hx => by
    have split := Stop.Pure.PureProofs.equiv_of_allTrue (pe := pe) (split_slot hF)
    have hL : HasType Φ Γ₀ (γ.snoc A.ty) (specialize F (.inl (.bv 0))) O :=
      hF.bsubst (fun i => by
        cases i using Fin.cases with
        | zero => exact .inl .bv
        | succ j => exact .bv)
    have hR : HasType Φ Γ₀ (γ.snoc B.ty) (specialize F (.inr (.bv 0))) O :=
      hF.bsubst (fun i => by
        cases i using Fin.cases with
        | zero => exact .inr .bv
        | succ j => exact .bv)
    have left := look_equiv A (γ := γ.snoc (ETy.ty (.sum A B))) (x := fstT x.lift)
      hL.underBinder (.let₂ hxT.lift .bv) (fun q => by
        have e := (hx (.inl q)).lift (X := ETy.ty (α := α) (.sum A B))
        rw [proj_lift] at e
        rw [branch_instantiate F Tm.inl Tm.inl (fun _ _ => rfl)
          (fun q => (congrArg Tm.inl (lit_rename q Fin.succ)).symm) q]
        exact e)
    have right := look_equiv B (γ := γ.snoc (ETy.ty (.sum A B))) (x := sndT x.lift)
      hR.underBinder (.let₂ hxT.lift .bv) (fun q => by
        have e := (hx (.inr q)).lift (X := ETy.ty (α := α) (.sum A B))
        rw [proj_lift] at e
        rw [branch_instantiate F Tm.inr Tm.inr (fun _ _ => rfl)
          (fun q => (congrArg Tm.inr (lit_rename q Fin.succ)).symm) q]
        exact e)
    exact split.trans (.case (.refl .bv) left right)

end Equiv

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreEnumProofs
