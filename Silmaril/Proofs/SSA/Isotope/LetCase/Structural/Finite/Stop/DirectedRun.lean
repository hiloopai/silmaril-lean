module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Directed.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Kleisli.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Model
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Extensional

/-! # Proofs: runs of the directed pending-request model

The model-independent facts about `prun` carry over to `drun`:
- repaired equations are sound;
- symbolic values run to their value;
- renaming reads the environment back;
- a shape's opening runs the body at the shape's value.

The exchange lemmas describe the directed primitive `hi`, which may answer as
itself or as `lo`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop

open LocallyNameless (AbortEquiv Derivation Equiv HasType Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetSeq.StraightLine.Structural (Event Log)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open Ordered.Directed (DirSig dirModel extra)
open scoped LetSeq.StraightLine.Structural

set_option backward.isDefEq.respectTransparency false

variable {α Ψ : Type} [HasTy Ψ (Ty α)] {S T : Ty α}

local notation "Σ'" => DirSig Ψ S T

theorem dirModel_respectsPure :
    Isotope.Semantics.InstructionModel.RespectsPure (ε := Bool) (dirModel (Ψ := Ψ) (S := S) (T := T)) := by
  intro f h
  exact absurd (show (true : Bool) = false from h) (by decide)

/-- Repaired equations are sound in the directed model. -/
theorem drun_of_abortEquiv {n : Nat} {β : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ β t A) (e : Derivation Σ' Γ₀ β u A)
    (h : AbortEquiv false Γ₀ β t u A) (ρ : BoundEnv (Val α) β) : drun d ρ = drun e ρ := by
  classical
  have := LetIter.Semantics.Categorical.denote_eq_of_abortEquiv_nil (fun _ : α => Nat) dirModel
    dirModel_respectsPure h.toLetIter (Morphism.CaseIter.derivation d)
    (Morphism.CaseIter.derivation e) ρ
  simp only [Morphism.CaseIter.denote_derivation] at this
  exact this

private theorem drun_var {n : Nat} {Δ : BoundCtx (Ty α) n} (i : Fin n) {B : Ty α}
    (h : Δ.get i = B) (ρ : BoundEnv (Val α) Δ) :
    drun (varDerivation (Φ := Σ') i h) ρ = pure (cast (congrArg (Val α) h) (ρ i)) := by
  subst h
  rfl

theorem symbol_drun {n : Nat} {Δ : BoundCtx (Ty α) n} {A : Ty α}
    (a : Symbol Δ A) (ρ : BoundEnv (Val α) Δ) :
    drun (a.derivation (Φ := Σ')) ρ = pure (a.eval ρ) := by
  induction a with
  | var i _ h => exact drun_var i h ρ
  | unit => rfl
  | pair a b ha hb =>
    change (drun a.derivation ρ >>= fun x => drun b.derivation ρ >>= fun y => pure (x, y)) = _
    rw [ha, hb, pure_bind, pure_bind]
    rfl
  | inl a ih =>
    change (drun a.derivation ρ >>= fun x => pure (Sum.inl x)) = _
    rw [ih, pure_bind]
    rfl
  | inr a ih =>
    change (drun a.derivation ρ >>= fun x => pure (Sum.inr x)) = _
    rw [ih, pure_bind]
    rfl

private theorem extend_agreement' {n m : Nat} {β : BoundCtx (Ty α) n} {δ : BoundCtx (Ty α) m}
    (ren : BoundCtx.Renaming β δ) {src : BoundEnv (Val α) β} {tgt : BoundEnv (Val α) δ}
    (agree : ∀ i, HEq (tgt (ren.toFun i)) (src i)) {A : Ty α} (a : Val α A) :
    ∀ i, HEq ((tgt.snoc a) ((ren.up A).toFun i)) ((src.snoc a) i) :=
  Fin.cases HEq.rfl (fun i => agree i)

theorem drun_rename {n m : Nat} {β : BoundCtx (Ty α) n} {δ : BoundCtx (Ty α) m}
    {t : Tm Empty Σ' n} {A : Ty α} (d : Derivation Σ' Γ₀ β t A)
    (ren : BoundCtx.Renaming β δ) (src : BoundEnv (Val α) β) (tgt : BoundEnv (Val α) δ)
    (agree : ∀ i, HEq (tgt (ren.toFun i)) (src i)) :
    drun (d.rename ren) tgt = drun d src := by
  induction d generalizing m with
  | fv | unit => rfl
  | @bv n β i =>
    rw [Derivation.rename]
    have typed : δ.get (ren.toFun i) = β.get i := ren.typed i
    have interpret : ∀ {B} (h : δ.get (ren.toFun i) = B),
        drun (h ▸ (.bv : Derivation Σ' Γ₀ δ (.bv (ren.toFun i)) _) :
          Derivation Σ' Γ₀ δ (.bv (ren.toFun i)) B) tgt =
        pure (cast (congrArg (Val α) h) (tgt (ren.toFun i))) := by
      intro B h
      cases h
      rfl
    exact (interpret typed).trans (congrArg pure (eq_of_heq ((cast_heq _ _).trans (agree i))))
  | op _ ih | inl _ ih | inr _ ih | abort _ ih =>
    simp only [drun] at ih ⊢
    simp only [Derivation.rename, LocallyNameless.Derivation.denote, ih ren src tgt agree]
  | pair _ _ left right =>
    simp only [drun] at left right ⊢
    simp only [Derivation.rename, LocallyNameless.Derivation.denote, left ren src tgt agree,
      right ren src tgt agree]
  | let₁ _ _ producer body =>
    simp only [drun] at producer body ⊢
    simp only [Derivation.rename, LocallyNameless.Derivation.denote, producer ren src tgt agree]
    apply bind_congr
    intro value
    exact body _ _ _ (extend_agreement' ren agree value)
  | let₂ _ _ producer body =>
    simp only [drun] at producer body ⊢
    simp only [Derivation.rename, LocallyNameless.Derivation.denote, producer ren src tgt agree]
    apply bind_congr
    intro value
    exact body _ _ _ (extend_agreement' _ (extend_agreement' ren agree _) _)
  | case _ _ _ scrutinee left right =>
    simp only [drun] at scrutinee left right ⊢
    simp only [Derivation.rename, LocallyNameless.Derivation.denote, scrutinee ren src tgt agree]
    apply bind_congr
    intro value
    cases Isotope.Semantics.CoproductModel.coprodEquiv (D := Val α) _ _ value with
    | inl a => exact left _ _ _ (extend_agreement' ren agree a)
    | inr b => exact right _ _ _ (extend_agreement' ren agree b)

/-- Running a shape's opening at its fresh environment runs the body at the
shape's value. -/
theorem drun_open {n : Nat} {Δ : BoundCtx (Ty α) n} {R D : Ty α} (s : Shape R)
    {body : Tm Empty Σ' (n + 1)} (dk : Derivation Σ' Γ₀ (Δ.snoc R) body D)
    (dopen : Derivation Σ' Γ₀ (s.extend Δ).2 (s.open Δ body) D)
    (ρ : BoundEnv (Val α) Δ) (N : Nat) :
    drun dopen (s.freshEnv ρ N) = drun dk (ρ.snoc ((s.symbol Δ).eval (s.freshEnv ρ N))) := by
  have inst : Tm.instantiate (body.rename ((s.weaken Δ).up R).toFun) (s.symbol Δ).term =
      s.open Δ body := by
    rw [Tm.instantiate, Tm.bsubst_rename]
    exact Tm.bsubst_congr (Fin.cases rfl (fun _ => rfl)) body
  have beta := Equiv.letBeta (pureEff := false) (s.symbol Δ).pure (symbol_typed (s.symbol Δ))
    (dk.toHasType.rename ((s.weaken Δ).up R))
  rw [inst] at beta
  rw [drun_of_abortEquiv dopen (.let₁ (s.symbol Δ).derivation (dk.rename ((s.weaken Δ).up R)))
    (Refinement.equiv beta.symm)]
  change (drun (s.symbol Δ).derivation (s.freshEnv ρ N) >>= fun y =>
    drun (dk.rename ((s.weaken Δ).up R)) ((s.freshEnv ρ N).snoc y)) = _
  rw [symbol_drun, pure_bind]
  exact drun_rename dk _ _ _ (extend_agreement' _ (s.freshEnv_agree ρ N) _)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop
