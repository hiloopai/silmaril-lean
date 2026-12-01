module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Closure
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MixedPrefix.Defs

/-! # Shape requests under a shared mixed prefix

A public prefix is translated to a path closure (`toPCtx`) with the same
filling, path, purity and freshness. `prefix_shape_iff` then reduces
completeness to `ClosureProofs.shape_goal`: closed-program runs descend
through the prefix (`desc`) to the request, whose two heads are aligned from
the runs; the dispatches are compared shape by shape under the closure step
`PCtx.shapeS` (`shape_step`), each shape by `ClosureProofs.main`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MixedPrefixProofs

open LocallyNameless (AbortEquiv Derivation Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open ClosureProofs (PCtx)
open SumTreeProofs (Distinct)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
  {d : Nat} {Δ : BoundCtx (Ty α) d} {C : Ty α}

/-- The path closure of a prefix. -/
@[expose] def toPCtx : {n : Nat} → {Γ : BoundCtx (Ty α) n} → MixedPrefix Φ Δ C Γ → PCtx Φ Δ C Γ
  | _, _, .root => .root
  | _, _, .left P f arg htrg R dR => (toPCtx P).left f arg htrg R dR
  | _, _, .right P f arg htrg L dL => (toPCtx P).right f arg htrg L dL
  | _, _, .req P g a => (toPCtx P).req g a
  | _, _, .pair P g a htrg => (toPCtx P).pair g a htrg
  | _, _, .sumL P g a htrg R dR => (toPCtx P).sumL g a htrg R dR
  | _, _, .sumR P g a htrg L dL => (toPCtx P).sumR g a htrg L dL

theorem fill_toPCtx : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (P : MixedPrefix Φ Δ C Γ) →
    ∀ t : Tm Empty Φ n, (toPCtx P).fill t = P.fill t
  | _, _, .root, _ => rfl
  | _, _, .left P _ _ _ _ _, _ => fill_toPCtx P _
  | _, _, .right P _ _ _ _ _, _ => fill_toPCtx P _
  | _, _, .req P _ _, _ => fill_toPCtx P _
  | _, _, .pair P _ _ _, _ => fill_toPCtx P _
  | _, _, .sumL P _ _ _ _ _, _ => fill_toPCtx P _
  | _, _, .sumR P _ _ _ _ _, _ => fill_toPCtx P _

omit [HasEff Φ ε] in
theorem path_toPCtx : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (P : MixedPrefix Φ Δ C Γ) →
    (toPCtx P).path = P.path
  | _, _, .root => rfl
  | _, _, .left P f arg htrg _ _ => by
    change ((toPCtx P).path).left f arg htrg = _
    rw [path_toPCtx P]
    rfl
  | _, _, .right P f arg htrg _ _ => by
    change ((toPCtx P).path).right f arg htrg = _
    rw [path_toPCtx P]
    rfl
  | _, _, .req P g _ => by
    change ((toPCtx P).path).req _ = _
    rw [path_toPCtx P]
    rfl
  | _, _, .pair P _ _ _ => by
    change (((toPCtx P).path).req _).req _ = _
    rw [path_toPCtx P]
    rfl
  | _, _, .sumL P _ _ _ _ _ => by
    change ((toPCtx P).path).req _ = _
    rw [path_toPCtx P]
    rfl
  | _, _, .sumR P _ _ _ _ _ => by
    change ((toPCtx P).path).req _ = _
    rw [path_toPCtx P]
    rfl

theorem ok_toPCtx : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (P : MixedPrefix Φ Δ C Γ) → P.OK pe →
    (toPCtx P).OK pe
  | _, _, .root, _ => trivial
  | _, _, .left P _ _ _ _ _, h => ⟨h.1, ok_toPCtx P h.2⟩
  | _, _, .right P _ _ _ _ _, h => ⟨h.1, ok_toPCtx P h.2⟩
  | _, _, .req P _ _, h => ⟨h.1, ok_toPCtx P h.2⟩
  | _, _, .pair P _ _ _, h => ⟨h.1, ok_toPCtx P h.2⟩
  | _, _, .sumL P _ _ _ _ _, h => ⟨h.1, ok_toPCtx P h.2⟩
  | _, _, .sumR P _ _ _ _ _, h => ⟨h.1, ok_toPCtx P h.2⟩

omit [HasEff Φ ε] in
theorem distinct_of_fresh : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (P : MixedPrefix Φ Δ C Γ) →
    P.Fresh → Distinct P.path
  | _, _, .root, _ => trivial
  | _, _, .left P _ _ _ _ _, h => ⟨h.1, distinct_of_fresh P h.2⟩
  | _, _, .right P _ _ _ _ _, h => ⟨h.1, distinct_of_fresh P h.2⟩
  | _, _, .req P _ _, h => distinct_of_fresh P h
  | _, _, .pair P _ _ _, h => distinct_of_fresh P h
  | _, _, .sumL P _ _ _ _ _, h => distinct_of_fresh P h
  | _, _, .sumR P _ _ _ _ _, h => distinct_of_fresh P h

/-- Closed-program runs through the prefix's closure are those through the
prefix. -/
theorem runs_toPCtx {n : Nat} {Γ : BoundCtx (Ty α) n} (P : MixedPrefix Φ Δ C Γ) {t : Tm Empty Φ n}
    (e : Derivation Φ Γ₀ Γ t C) (ch : Choice α Φ) (htot : ChoiceTotal pe ch)
    (ρ : BoundEnv (CVal α Φ) Δ) (sep : Separated ρ) :
    mrun (choiceModel pe ch) ((toPCtx P).fillD e) ρ = mrun (choiceModel pe ch) (P.fillD e) ρ :=
  ReplyQueryProofs.choiceRuns_of_abortEquiv _ _
    (by rw [fill_toPCtx]; exact Refinement.refl (P.fillD e).toHasType) ch htot ρ sep

/-- **Completeness for a shape request under a shared mixed prefix.** -/
theorem prefix_shape_iff (hps : PureSum (α := α) (Φ := Φ) pe) {n : Nat} {Γ : BoundCtx (Ty α) n}
    (P : MixedPrefix Φ Δ C Γ) (hP : P.OK pe) (hF : P.Fresh) (g g' : Φ)
    (a : Symbol Γ (instrSrc (τ := Ty α) g)) (a' : Symbol Γ (instrSrc (τ := Ty α) g'))
    (hg : ¬ IsPure pe g) (hg' : ¬ IsPure pe g')
    (T₁ : (s : Shape (instrTrg (τ := Ty α) g)) → ControlTree Φ (s.extend Γ).2)
    (T₂ : (s : Shape (instrTrg (τ := Ty α) g')) → ControlTree Φ (s.extend Γ).2)
    (F₁ : ∀ s, (T₁ s).Fill C) (F₂ : ∀ s, (T₂ s).Fill C)
    (o₁ : ∀ s, (T₁ s).OpsOK pe) (o₂ : ∀ s, (T₂ s).OpsOK pe)
    (r₁ : ∀ s, (T₁ s).RetOK pe (F₁ s)) (r₂ : ∀ s, (T₂ s).RetOK pe (F₂ s))
    (d₁ : Derivation Φ Γ₀ Γ (.let₁ (.op g a.term) (Shape.disp _ Γ (fun s => (T₁ s).term (F₁ s)))) C)
    (d₂ : Derivation Φ Γ₀ Γ (.let₁ (.op g' a'.term) (Shape.disp _ Γ (fun s => (T₂ s).term (F₂ s)))) C) :
    AbortEquiv pe Γ₀ Δ (P.fill (.let₁ (.op g a.term) (Shape.disp _ Γ (fun s => (T₁ s).term (F₁ s)))))
        (P.fill (.let₁ (.op g' a'.term) (Shape.disp _ Γ (fun s => (T₂ s).term (F₂ s))))) C ↔
      ValidAt pe (P.fillD d₁) (P.fillD d₂) := by
  refine ⟨fun h => validAt_of_abortEquiv _ _ h, fun h => ?_⟩
  have hc := ok_toPCtx P hP
  have hd : Distinct (toPCtx P).path := by
    rw [path_toPCtx]
    exact distinct_of_fresh P hF
  have H := PCtx.desc (toPCtx P) hc d₁ d₂ (fun ch htot ρ sep =>
    (runs_toPCtx P d₁ ch htot ρ sep).trans
      ((SumPayloadProofs.mrun_of_validAt (SumPayloadProofs.choice_pure htot) h ρ).trans
        (runs_toPCtx P d₂ ch htot ρ sep).symm))
  have E := ClosureProofs.shape_goal hps (toPCtx P) hc hd g g' a a' hg hg' T₁ T₂ F₁ F₂ o₁ o₂ r₁ r₂
    d₁ d₂ H
  rw [fill_toPCtx, fill_toPCtx] at E
  exact E

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MixedPrefixProofs
