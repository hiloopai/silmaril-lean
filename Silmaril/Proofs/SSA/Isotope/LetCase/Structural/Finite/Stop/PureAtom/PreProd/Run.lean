module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Model
public import Silmaril.SSA.Isotope.LetIter.Categorical.Kleisli.Thms

/-! # Proofs: runs of the ordered code model

- pure generators are the only declared-pure primitives, and the model
  interprets each as a pure map (`ocodeModel_respectsPure`), so repaired equations at
  purity test `false` are sound (`ocrun_of_abortEquiv`);
- a pure generator answers with the value of its leaf codes (`genVal`); for a
  product tree that is `pureValue` (`pureValue_val`);
- symbolic values `Free` run purely to their code value (`ocrun_free`): a
  leaf node `Free.app (gen g) … p x` is answered by the code
  `Code.app (gen g) (pathTag p (encode x))` and is neither pending nor logged;
- renaming reads the environment back, and a shape's opening runs the body at
  the shape's value (`ocrun_open`).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProdProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PrSig PTy ocodeModel ocrun)
open PureAtomProofs (free_pure pureValue_some projVal)

set_option backward.isDefEq.respectTransparency false

variable {G : Type} {α : Type} {gsrc : G → Ty α} {gtrg : G → PreProd.PTy α} {K : Type} {P : K → Type} {src trg : K → Ty α}
  [∀ k, Preorder (P k)]

local notation "Σ'" => PrSig G gsrc gtrg K P src trg
local notation "M" => ocodeModel (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P) (src := src) (trg := trg)

omit [∀ k, Preorder (P k)] in
theorem prim_not_pure (k : K) (p : P k) : ¬ IsPure false (PrSig.prim k p : Σ') := by
  intro h
  cases h

omit [∀ k, Preorder (P k)] in
theorem pure_gen {f : Σ'} (hf : IsPure false f) : ∃ c, f = .gen c := by
  cases f with
  | gen c => exact ⟨c, rfl⟩
  | prim k p => exact (prim_not_pure k p hf).elim

/-- The value of a pure generator at `x`: its leaf codes at `x`. -/
@[expose] def genVal (g : G) (x : CVal α Σ' (gsrc g)) : CVal α Σ' (gtrg g).ty :=
  (gtrg g).val (fun _ p => Code.app (.gen g) (pathTag p (encode (A := gsrc g) x)))

theorem eval_gen (g : G) (x : CVal α Σ' (instrSrc (τ := Ty α) (PrSig.gen g : Σ'))) :
    Isotope.Semantics.InstructionModel.eval M (.gen g) x = pure (genVal g x) :=
  rfl

omit [∀ k, Preorder (P k)] in
/-- A product tree is product-generated. -/
theorem prodTy_ty : (T : PTy α) → ProdTy T.ty
  | .atom a => prodTy_base a
  | .unit => prodTy_unit
  | .pair A B => ⟨prodTy_ty A, prodTy_ty B⟩

omit [∀ k, Preorder (P k)] in
/-- `pureValue` of a product tree is its assembled value. -/
theorem pureValue_val {Φ : Type} : (T : PTy α) → (leaf : (a : α) → LeafPath T.ty a → Code Φ) →
    pureValue T.ty leaf = some (T.val leaf)
  | .atom _, _ => rfl
  | .unit, _ => rfl
  | .pair A B, leaf => by
    change ((pureValue A.ty (fun a p => leaf a (.fst p))).bind fun x =>
      (pureValue B.ty (fun a p => leaf a (.snd p))).map fun y => (x, y)) = _
    rw [pureValue_val A, pureValue_val B]
    rfl

theorem ocodeModel_respectsPure :
    Isotope.Semantics.InstructionModel.RespectsPure (ε := Bool) M := by
  intro f h
  cases f with
  | gen c => exact ⟨genVal c, fun _ => rfl⟩
  | prim k p => exact (prim_not_pure k p h).elim

/-- Repaired equations at purity test `false` are sound in the ordered code model. -/
theorem ocrun_of_abortEquiv {n : Nat} {β : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ β t A) (e : Derivation Σ' Γ₀ β u A)
    (h : AbortEquiv false Γ₀ β t u A) (ρ : BoundEnv (CVal α Σ') β) : ocrun d ρ = ocrun e ρ := by
  classical
  have := LetIter.Semantics.Categorical.denote_eq_of_abortEquiv_nil (fun _ : α => Code Σ') M
    ocodeModel_respectsPure h.toLetIter (Morphism.CaseIter.derivation d)
    (Morphism.CaseIter.derivation e) ρ
  simp only [Morphism.CaseIter.denote_derivation] at this
  exact this

section Free

variable {n : Nat} {Δ : BoundCtx (Ty α) n}

theorem ocrun_var (i : Fin n) {B : Ty α} (h : Δ.get i = B) (ρ : BoundEnv (CVal α Σ') Δ) :
    ocrun (varDerivation (Φ := Σ') i h) ρ = pure (cast (congrArg (CVal α Σ') h) (ρ i)) := by
  subst h
  rfl

theorem ocrun_proj {T : Ty α} {a : α} (p : LeafPath T a) {t : Tm Empty Σ' n}
    (d : Derivation Σ' Γ₀ Δ t T) (ρ : BoundEnv (CVal α Σ') Δ) {V : CVal α Σ' T}
    (h : ocrun d ρ = pure V) : ocrun (projDerivation p d) ρ = pure (projVal p V) := by
  induction p generalizing t with
  | here => exact h
  | @fst A B b p ih =>
    apply ih
    change (ocrun d ρ >>= fun ab =>
      ocrun (varDerivation (Φ := Σ') (Δ := (Δ.snoc A).snoc B) 1 rfl)
        ((ρ.snoc ab.1).snoc ab.2)) = _
    rw [h, pure_bind]
    rfl
  | @snd A B b p ih =>
    apply ih
    change (ocrun d ρ >>= fun ab =>
      ocrun (varDerivation (Φ := Σ') (Δ := (Δ.snoc A).snoc B) 0 rfl)
        ((ρ.snoc ab.1).snoc ab.2)) = _
    rw [h, pure_bind]
    rfl

/-- **Pure generators give central pure values**: symbolic values run purely to their
code value. -/
theorem ocrun_free {A : Ty α} (v : Free Σ' false Δ A) (ρ : BoundEnv (CVal α Σ') Δ) :
    ocrun v.derivation ρ = pure (v.eval ρ) := by
  induction v with
  | var i _ h => exact ocrun_var i h ρ
  | unit => rfl
  | pair a b ha hb =>
    change (ocrun a.derivation ρ >>= fun x => ocrun b.derivation ρ >>= fun y => pure (x, y)) = _
    rw [ha, hb, pure_bind, pure_bind]
    rfl
  | inl a ih =>
    change (ocrun a.derivation ρ >>= fun x => pure (Sum.inl x)) = _
    rw [ih, pure_bind]
    rfl
  | inr a ih =>
    change (ocrun a.derivation ρ >>= fun x => pure (Sum.inr x)) = _
    rw [ih, pure_bind]
    rfl
  | app f hf prod a p x ih =>
    obtain ⟨V, hV, hproj⟩ := pureValue_some (instrTrg (τ := Ty α) f) prod
      (fun _ q => Code.app f (pathTag q (encode (x.eval ρ))))
    have hop : ocrun (.op (f := f) x.derivation) ρ = pure V := by
      change (ocrun x.derivation ρ >>= Isotope.Semantics.InstructionModel.eval M f) = _
      rw [ih, pure_bind]
      cases f with
      | prim k q => exact (prim_not_pure k q hf).elim
      | gen c =>
        have hv := (pureValue_val (gtrg c) _).symm.trans hV
        rw [← Option.some.inj hv]
        rfl
    exact (ocrun_proj p _ ρ hop).trans (congrArg pure (hproj a p))

theorem ocrun_symbol {A : Ty α} (a : Symbol Δ A) (ρ : BoundEnv (CVal α Σ') Δ) :
    ocrun (a.derivation (Φ := Σ')) ρ =
      pure ((Free.ofSymbol (Φ := Σ') (pe := false) a).eval ρ) := by
  induction a with
  | var i _ h => exact ocrun_var i h ρ
  | unit => rfl
  | pair a b ha hb =>
    change (ocrun a.derivation ρ >>= fun x => ocrun b.derivation ρ >>= fun y => pure (x, y)) = _
    rw [ha, hb, pure_bind, pure_bind]
    rfl
  | inl a ih =>
    change (ocrun a.derivation ρ >>= fun x => pure (Sum.inl x)) = _
    rw [ih, pure_bind]
    rfl
  | inr a ih =>
    change (ocrun a.derivation ρ >>= fun x => pure (Sum.inr x)) = _
    rw [ih, pure_bind]
    rfl

end Free

section Rename

omit [∀ k, Preorder (P k)] in
private theorem extend_agreement {n m : Nat} {β : BoundCtx (Ty α) n}
    {δ : BoundCtx (Ty α) m} (ren : BoundCtx.Renaming β δ) {src : BoundEnv (CVal α Σ') β}
    {tgt : BoundEnv (CVal α Σ') δ}
    (agree : ∀ i, HEq (tgt (ren.toFun i)) (src i)) {A : Ty α} (a : CVal α Σ' A) :
    ∀ i, HEq ((tgt.snoc a) ((ren.up A).toFun i)) ((src.snoc a) i) :=
  Fin.cases HEq.rfl (fun i => agree i)

/-- Renaming reads the environment through the index map. -/
theorem ocrun_rename {n m : Nat} {β : BoundCtx (Ty α) n} {δ : BoundCtx (Ty α) m}
    {t : Tm Empty Σ' n} {A : Ty α} (d : Derivation Σ' Γ₀ β t A)
    (ren : BoundCtx.Renaming β δ) (src : BoundEnv (CVal α Σ') β) (tgt : BoundEnv (CVal α Σ') δ)
    (agree : ∀ i, HEq (tgt (ren.toFun i)) (src i)) :
    ocrun (d.rename ren) tgt = ocrun d src := by
  induction d generalizing m with
  | fv | unit => rfl
  | @bv n β i =>
    rw [Derivation.rename]
    have typed : δ.get (ren.toFun i) = β.get i := ren.typed i
    have interpret : ∀ {B} (h : δ.get (ren.toFun i) = B),
        ocrun (h ▸ (.bv : Derivation Σ' Γ₀ δ (.bv (ren.toFun i)) _) :
          Derivation Σ' Γ₀ δ (.bv (ren.toFun i)) B) tgt =
        pure (cast (congrArg (CVal α Σ') h) (tgt (ren.toFun i))) := by
      intro B h
      cases h
      rfl
    exact (interpret typed).trans (congrArg pure (eq_of_heq ((cast_heq _ _).trans (agree i))))
  | op _ ih | inl _ ih | inr _ ih | abort _ ih =>
    simp only [ocrun] at ih ⊢
    simp only [Derivation.rename, LocallyNameless.Derivation.denote, ih ren src tgt agree]
  | pair _ _ left right =>
    simp only [ocrun] at left right ⊢
    simp only [Derivation.rename, LocallyNameless.Derivation.denote, left ren src tgt agree,
      right ren src tgt agree]
  | let₁ _ _ producer body =>
    simp only [ocrun] at producer body ⊢
    simp only [Derivation.rename, LocallyNameless.Derivation.denote, producer ren src tgt agree]
    apply bind_congr
    intro value
    exact body _ _ _ (extend_agreement ren agree value)
  | let₂ _ _ producer body =>
    simp only [ocrun] at producer body ⊢
    simp only [Derivation.rename, LocallyNameless.Derivation.denote, producer ren src tgt agree]
    apply bind_congr
    intro value
    exact body _ _ _ (extend_agreement _ (extend_agreement ren agree _) _)
  | case _ _ _ scrutinee left right =>
    simp only [ocrun] at scrutinee left right ⊢
    simp only [Derivation.rename, LocallyNameless.Derivation.denote, scrutinee ren src tgt agree]
    apply bind_congr
    intro value
    cases Isotope.Semantics.CoproductModel.coprodEquiv (D := CVal α Σ') _ _ value with
    | inl a => exact left _ _ _ (extend_agreement ren agree a)
    | inr b => exact right _ _ _ (extend_agreement ren agree b)

omit [∀ k, Preorder (P k)] in
/-- Read a target environment back along a renaming. -/
@[expose] def cpullEnv {n m : Nat} {β : BoundCtx (Ty α) n} {δ : BoundCtx (Ty α) m}
    (ren : BoundCtx.Renaming β δ) (tgt : BoundEnv (CVal α Σ') δ) : BoundEnv (CVal α Σ') β :=
  fun i => cast (congrArg (CVal α Σ') (ren.typed i)) (tgt (ren.toFun i))

theorem ocrun_rename_pull {n m : Nat} {β : BoundCtx (Ty α) n} {δ : BoundCtx (Ty α) m}
    {t : Tm Empty Σ' n} {A : Ty α} (d : Derivation Σ' Γ₀ β t A)
    (ren : BoundCtx.Renaming β δ) (tgt : BoundEnv (CVal α Σ') δ) :
    ocrun (d.rename ren) tgt = ocrun d (cpullEnv ren tgt) :=
  ocrun_rename d ren _ tgt (fun _ => (cast_heq _ _).symm)

/-- Running a shape's opening runs the body at the shape's value. -/
theorem ocrun_open_pull {n : Nat} {Δ : BoundCtx (Ty α) n} {R D : Ty α} (s : Shape R)
    {body : Tm Empty Σ' (n + 1)} (dk : Derivation Σ' Γ₀ (Δ.snoc R) body D)
    (dopen : Derivation Σ' Γ₀ (s.extend Δ).2 (s.open Δ body) D)
    (ρ : BoundEnv (CVal α Σ') (s.extend Δ).2) :
    ocrun dopen ρ = ocrun dk (cpullEnv ((s.weaken Δ).up R)
      (ρ.snoc ((Free.ofSymbol (Φ := Σ') (pe := false) (s.symbol Δ)).eval ρ))) := by
  have inst : Tm.instantiate (body.rename ((s.weaken Δ).up R).toFun) (s.symbol Δ).term =
      s.open Δ body := by
    rw [Tm.instantiate, Tm.bsubst_rename]
    exact Tm.bsubst_congr (Fin.cases rfl (fun _ => rfl)) body
  have spure : LocallyNameless.Pure false ((s.symbol Δ).term : Tm Empty Σ' _) := by
    have := free_pure (Free.ofSymbol (Φ := Σ') (pe := false) (s.symbol Δ))
    rwa [MixedProofs.ofSymbol_term] at this
  have beta := Equiv.letBeta spure (symbol_typed (s.symbol Δ))
    (dk.toHasType.rename ((s.weaken Δ).up R))
  rw [inst] at beta
  rw [ocrun_of_abortEquiv dopen (.let₁ (s.symbol Δ).derivation (dk.rename ((s.weaken Δ).up R)))
    (Refinement.equiv beta.symm)]
  change (ocrun (s.symbol Δ).derivation ρ >>= fun y =>
    ocrun (dk.rename ((s.weaken Δ).up R)) (ρ.snoc y)) = _
  rw [ocrun_symbol, pure_bind]
  exact ocrun_rename_pull dk _ _

/-- At the fresh environment of a shape, the opening runs the body at the
shape's value. -/
theorem ocrun_open {n : Nat} {Δ : BoundCtx (Ty α) n} {R D : Ty α} (s : Shape R)
    {body : Tm Empty Σ' (n + 1)} (dk : Derivation Σ' Γ₀ (Δ.snoc R) body D)
    (dopen : Derivation Σ' Γ₀ (s.extend Δ).2 (s.open Δ body) D)
    (ρ : BoundEnv (CVal α Σ') Δ) (N : Nat) :
    ocrun dopen (MixedProofs.Shape.cfreshEnv s ρ N) = ocrun dk (ρ.snoc
      ((Free.ofSymbol (Φ := Σ') (pe := false) (s.symbol Δ)).eval
        (MixedProofs.Shape.cfreshEnv s ρ N))) := by
  rw [ocrun_open_pull s dk dopen]
  congr 1
  funext i
  refine eq_of_heq ((cast_heq _ _).trans ?_)
  cases i using Fin.cases with
  | zero => exact HEq.rfl
  | succ j => exact MixedProofs.Shape.cfreshEnv_agree s ρ N j

end Rename

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProdProofs
