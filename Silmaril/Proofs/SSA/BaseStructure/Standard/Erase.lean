module

public import Silmaril.SSA.BaseStructure.Standard.Defs

/-!
# Discarding effect guarantees while keeping the refinements

Extends Neel Krishnaswami's *ssa-v2*, §§1.3–1.8 of `notes/lab-assertions-theory.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/guides/ssa-base-structure.md`.
-/

public section

namespace SSA.BaseStructure.Standard.Proofs

open Nom Ref SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Sg : Specs (Std.model 𝔸)} {Γ : Ctx Std.sig}

/-- Drop all three guarantees on a typing while keeping its mode, terms, and assertions.
The induction does not need equations at erased effects. -/
private def Erased (Sg : Specs (Std.model 𝔸)) : Judg (Std.model 𝔸) (HeapTypicality.effects 𝔸) → Prop
  | .reg m L r P _ => On Sg (HeapTypicality.effects 𝔸) Regular (.reg m (L.seq .none) r P Fx.none)
  | .lab m L t M => On Sg (HeapTypicality.effects 𝔸) Regular (.lab m (L.seq .none) t (M.seq .none))
  | .eqReg .. | .eqLab .. => True

private theorem both_none (ε : Fx) : ε.both .none = .none := by
  simp only [Fx.both, Fx.none, and_false]

/-- On any label type the empty suffix forgets all effect guarantees. -/
theorem seq_none {l : Std.sig.LTy} (L : LTyR (Std.model 𝔸) Γ l) :
    L.seq .none = L.set .none := by
  induction L <;> simp_all [LTyR.seq, LTyR.set, both_none]

local macro "ok" : term => `(by unfold Regular; decide)

private theorem drop {l : Std.sig.LTy} {L : LTyR (Std.model 𝔸) Γ l}
    {m : Mode} {r : RTm (Std.model 𝔸) Γ l .reg} {P : Assn (Std.model 𝔸) Γ} {ε : Fx}
    (h : On Sg (HeapTypicality.effects 𝔸) Regular (.reg m L r P ε)) :
    On Sg (HeapTypicality.effects 𝔸) Regular (.reg m L r P Fx.none) :=
  .subEffectReg ok h (Fx.le_none _)

private theorem erased {j : Judg (Std.model 𝔸) (HeapTypicality.effects 𝔸)}
    (h : On Sg (HeapTypicality.effects 𝔸) NoInv j) : Erased Sg j := by
  induction h with
  | roInv hc => exact (hc rfl).elim
  | eqEffectReg _ _ _ _ ih _ _ => exact ih
  | eqEffectLab _ _ he _ _ ih _ _ =>
    simp only [Erased, seq_none, he] at ih ⊢
    exact ih
  | thenReg _ _ _ ih | thenLab _ _ _ ih =>
    simpa only [Erased, LTyR.seq_seq, both_none] using ih
  | subEffectReg _ _ _ ih => exact ih
  | subLab _ _ h ih => exact .subLab ok ih (h.seq_mono .none)
  | narrowLab _ _ h ih => exact .narrowLab ok ih (h.seq_mono .none)
  | narrowReg _ _ h ih => exact .narrowReg ok ih (h.seq_mono .none)
  | lam _ _ ih =>
    simp only [Erased, ← LTyR.seq_wk] at ih
    simp only [Erased, LTyR.seq, both_none]
    exact .lam ok ih
  | fixTotal _ ρ hρ hwf _ _ ih ih' =>
    simp only [Erased, LTyR.seq_prod, ← LTyR.seq_wk, LTyR.lower_seq] at ih'
    simp only [Erased, LTyR.ex_seq]
    exact .fixTotal ok ρ hρ hwf ih ih'
  | meet _ _ _ ih ih' =>
    simp only [Erased, LTyR.meet_seq]
    exact .meet ok ih ih'
  | exLab _ _ ih =>
    simp only [Erased, ← LTyR.seq_wk] at ih
    simp only [Erased, LTyR.ex_seq]
    exact .exLab ok ih
  | frameReg _ _ F ih | frameLab _ _ F ih =>
    simp only [Erased, ← LTyR.seq_star] at ih ⊢
    rule_by_tag SSA.BaseStructure.On <;> first | assumption | exact ok
  | app _ _ v _ ih => exact .app ok ih v (Fx.le_none _)
  | par _ _ _ ht hu _ ih₁ ih₂ ih =>
    simp only [Erased, ← LTyR.seq_wk] at ih
    exact drop (.par ok (.narrowReg ok ih₁ (SubD.seq _ .none))
      (.narrowReg ok ih₂ (SubD.seq _ .none)) ht hu ih)
  | op _ v e _ ih =>
    simp only [Erased, ← LTyR.seq_wk] at ih
    exact drop (.op (𝓔 := HeapTypicality.effects 𝔸) (ε := Fx.none) ok v e ih)
  | opFresh _ v e hf _ ih =>
    simp only [Erased, ← LTyR.seq_wk] at ih
    exact drop (.opFresh (𝓔 := HeapTypicality.effects 𝔸) (ε := Fx.none) ok v e hf ih)
  | case _ _ _ ih ih' =>
    simp only [Erased, ← LTyR.seq_wk] at ih ih'
    exact drop (.case (𝓔 := HeapTypicality.effects 𝔸) (ε := Fx.none) (ε' := Fx.none) ok ih ih')
  | abort _ v =>
    exact drop (.abort ok v)
  | bot _ =>
    exact drop (.bot ok)
  | inhale _ _ ih =>
    simp only [Erased, ← LTyR.seq_wk] at ih
    exact drop (.inhale (𝓔 := HeapTypicality.effects 𝔸) (ε := Fx.none) ok ih)
  | exhale _ e hd _ ih =>
    simp only [Erased, ← LTyR.seq_wk] at ih
    exact drop (.exhale (𝓔 := HeapTypicality.effects 𝔸) (ε := Fx.none) ok e hd ih)
  | observe _ e hf _ ih =>
    simp only [Erased, ← LTyR.seq_wk] at ih
    exact drop (.observe (𝓔 := HeapTypicality.effects 𝔸) (ε := Fx.none) ok e hf ih)
  | new _ _ ih =>
    simp only [Erased, ← LTyR.seq_wk] at ih
    exact drop (.new (𝓔 := HeapTypicality.effects 𝔸) (ε := Fx.none) ok ih)
  | inhaleTotal _ ha _ ih =>
    simp only [Erased, ← LTyR.seq_wk] at ih
    exact drop (.inhaleTotal (𝓔 := HeapTypicality.effects 𝔸) (ε := Fx.none) ok ha ih)
  | refillTotal _ e hd hr _ ih =>
    simp only [Erased, ← LTyR.seq_wk] at ih
    exact drop (.refillTotal (𝓔 := HeapTypicality.effects 𝔸) (ε := Fx.none) ok e hd hr ih)
  | newInhaleTotal _ ha _ ih =>
    simp only [Erased, ← LTyR.seq_wk] at ih
    exact drop (.newInhaleTotal (𝓔 := HeapTypicality.effects 𝔸) (ε := Fx.none) ok ha ih)
  | _ =>
    first
    | exact trivial
    | simp only [Erased, ← LTyR.seq_wk] at *
      rule_by_tag SSA.BaseStructure.On <;> first | assumption | exact ok

variable {m : Mode} {l k : Std.sig.LTy} {L : LTyR (Std.model 𝔸) Γ l}
  {M : LTyR (Std.model 𝔸) Γ k} {P : Assn (Std.model 𝔸) Γ} {ε : Fx}

/-- A region typing with no use of read-only invariance has a regular typing
at the same assertions with unconstrained exit and region effects. -/
theorem erase_reg {r : RTm (Std.model 𝔸) Γ l .reg}
    (h : On Sg (HeapTypicality.effects 𝔸) NoInv (.reg m L r P ε)) :
    On Sg (HeapTypicality.effects 𝔸) Regular (.reg m (L.seq .none) r P Fx.none) :=
  erased h

/-- Erase all effects from a label typing while preserving the mode and refinements. -/
theorem erase_lab {t : RTm (Std.model 𝔸) Γ l (.lab k)}
    (h : On Sg (HeapTypicality.effects 𝔸) NoInv (.lab m L t M)) :
    On Sg (HeapTypicality.effects 𝔸) Regular (.lab m (L.seq .none) t (M.seq .none)) :=
  erased h

end SSA.BaseStructure.Standard.Proofs
