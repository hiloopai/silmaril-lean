module

public import Silmaril.SSA.BasePreservation.Coarse.Defs
import Silmaril.Proofs.SSA.BasePreservation.Coarse.Contract
import Silmaril.Proofs.SSA.BasePreservation.Coarse.Classification

/-!
# Observation, weakening and the precision of an exit type

New results for Neel Krishnaswami's *ssa-v2*. See
`docs/ssa/ssa-v2/comparisons/base-coarse-observe.md`.
-/

public section

namespace SSA.BasePreservation.Coarse

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard Escape SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A B : sig.Ty} {l : sig.LTy}

open Weakening (ptr load)
open scoped ProdAlg

variable {μ : Mode} {P : Assn (model N) Γ} {L : LTyR (model N) Γ l}
  {Q : Assn (model N) (A :: Γ)} {v : Tm sig .pure Γ A} {r : RTm (model N) (A :: Γ) l .reg}

/-! ## S7 at an observation -/

section
variable {ε : Fx}

/-- Every admitted input contains a part offered by the head observation.
The particular witness can depend on the input. -/
theorem has_part (d : Proven (.reg μ L (.observe A Q r) P ε))
    {γ : (model N).env Γ} {w : Heap N} (h : w ∈ P.sat γ) :
    ∃ a p f, p ∈ Q.sat (γ, a) ∧ Join p f w :=
  Proofs.has_part d h

/-- Given the written premises, eliminate an observation at exactly
the same contract, mode and effect. All typing rules are allowed. -/
theorem contract (hf : ∀ γ, (Q.fam γ).Functional) (hp : P.Entails (enabled Q v))
    (d : Proven (.reg μ L (.observe A Q r) P ε)) :
    Proven (.reg μ L (r.subst₁ v) P ε) ∧ Proven (.eqReg L (.observe A Q r) (r.subst₁ v) P) :=
  Proofs.contract hf hp d

/-- For unit the observation typing alone supplies the two side conditions. -/
theorem contract_unit {Q : Assn (model N) (.unit :: Γ)} {r : RTm (model N) (.unit :: Γ) l .reg}
    (d : Proven (.reg μ L (.observe .unit Q r) P ε)) :
    Proven (.reg μ L (r.subst₁ .unit) P ε) ∧ Proven (.eqReg L (.observe .unit Q r) (r.subst₁ .unit) P) :=
  Proofs.unit d

end

variable {X : Assn (model N) (Data :: Γ)} {H : EffAlg (model N)} {ε : H.E Γ}
  {γ : (model N).env Γ} {w : Heap N}

/-- The contents may be any pointer. -/
theorem points_at (x : Var Γ Addr) (γ : (model N).env Γ) (w : Heap N) :
    w ∈ (points N x).sat γ ↔ ∃ y, w = Heap.single ((model N).var x γ) (.name y) :=
  Proofs.points_at x γ w

/-- Every typing must admit every pointer on such an input. The effect algebra is arbitrary. -/
theorem inspect_exit {L : LTyR (model N) Γ (.arr Data)} {x : Var Γ Addr}
    (h : Der (specs N) H (.reg μ L (inspect N x) P ε)) (hp : w ∈ P.sat γ)
    (hw : w ∈ (points N x).sat γ) (y : N) : emp ∈ L.at γ (Val.name y) :=
  Proofs.inspect_exit h hp hw y

/-- With standard effects this requirement suffices for total, deterministic, nonblocking typing. -/
theorem inspect_iff (x : Var Γ Addr) (hp : P.Entails (points N x)) :
    Proven (.reg .tot (.arr Data X .one) (inspect N x) P Fx.detNb) ↔
      ∀ γ, (P.sat γ).Nonempty → ∀ y, emp ∈ X.sat (γ, Val.name y) :=
  Proofs.inspect_iff x hp

/-- Inserting a functional and enabled unit observation can destroy every typing at the required exit. -/
theorem reverse (N : Type) [DecidableEq N] [Infinite N] :
    let P := pt (.var (.z : Var [Addr] Addr)) (ptr .z)
    let Q := (points N (.z : Var [Addr] Addr)).wk (A := .unit)
    let r := load (𝔸 := N) (.s .z : Var [.unit, Addr] Addr)
    let L := LTyR.arr Data (Weakening.result N) .one
    (∀ γ, (Q.fam γ).Functional) ∧ P.Entails (enabled Q .unit) ∧
      Proven (.reg .tot L (r.subst₁ .unit) P Fx.detNb) ∧
      ∀ (H : EffAlg (model N)) μ ε, ¬ Der (specs N) H (.reg μ L (.observe .unit Q r) P ε) :=
  Proofs.reverse N

/-! ## S2 with an escaping pointer -/

/-- The closed proof needs no read-only invariance or effect transfer. -/
theorem total : On (specs N) (HeapTypicality.effects N) Regular (code N).typing :=
  Proofs.total

/-- Any postcondition at the empty input must allow each pointer and the empty heap. -/
theorem issue_exit {L : LTyR (model N) Γ (.arr Data)} (σ : Subst Δ Γ)
    (h : Der (specs N) H (.reg μ L ((issue N Δ).subst σ) P ε)) (hp : emp ∈ P.sat γ) (y : N) :
    emp ∈ L.at γ (Val.name y) :=
  Proofs.issue_exit σ h hp y

/-- Classify all derivable exits with the standard effects and empty input. -/
theorem issue_iff (σ : Subst [] Γ) :
    Proven (.reg .tot (.arr Data X .one) ((issue N []).subst σ) .emp Fx.detNb) ↔
      ∀ γ y, emp ∈ X.sat (γ, Val.name y) :=
  Proofs.issue_iff σ

/-- Even a partial proof of the strengthened exit requires every environment to have empty support. -/
theorem visible (σ : Subst [] Γ)
    (h : Der (specs N) H (.reg μ (.arr Data (freshExit ((Weakening.result N).substS σ.lift.lift)) .one)
      ((issue N []).subst σ) .emp ε)) (γ : (model N).env Γ) : supp (𝔸 := N) γ = ∅ :=
  Proofs.visible σ h γ

/-- An exact criterion for retyping the producer after substitution. -/
theorem target_iff (σ : Subst [] Γ) :
    Proven (.reg .tot (.arr Data (freshExit ((Weakening.result N).substS σ.lift.lift)) .one)
      ((issue N []).subst σ) .emp Fx.detNb) ↔ ∀ γ : (model N).env Γ, supp (𝔸 := N) γ = ∅ :=
  Proofs.target_iff σ

/-- Given both caller typings, exactly when can replacement be the last inference? -/
theorem last_iff (a : Parameters.Call (code N) Γ) {d e : Fx}
    (hl : Proven (a.site d e).left) (hr : Proven (a.site d e).right) :
    Step (specs N) (HeapTypicality.effects N) Proven .replace (a.site d e).equation ↔
      ∀ γ : (model N).env Γ, supp (𝔸 := N) γ = ∅ :=
  Proofs.last_iff a hl hr

/-- One visible address suffices. No assumptions on the caller or its endpoint typings. -/
theorem no_last (a : Parameters.Call (code N) [Addr]) {d e : Fx} :
    ¬ Step (specs N) (HeapTypicality.effects N) Proven .replace (a.site d e).equation :=
  Proofs.no_last a

/-- No substitution-stable producer certificate exists for the observed program. -/
theorem no_certificate : ¬ Producer (Weakening.result N) (issue N []) .emp :=
  Proofs.no_certificate

/-! ## Recover the original equation -/

/-- The program with the observation removed has a certificate for the same contract. -/
theorem certificate : Producer (Weakening.result N) (Weakening.code N) .emp :=
  Proofs.certificate

/-- Relate the two programs without using replacement. -/
theorem compare : On (specs N) (HeapTypicality.effects N) NoReplace
    (.eqReg (.arr Data (freshExit (Weakening.result N)) .one) (issue N []) (Weakening.code N) .emp) :=
  Proofs.compare

/-- Use the producer in any caller with a substitution-stable typing of the continuation. -/
theorem call (a : Parameters.Call (code N) Δ) {d e δ : Fx}
    (hk : Live.Tracked (.reg .part a.L.wk a.r
      (((freshExit (Weakening.result N)).substS a.args.lift).star a.F.wk) δ)) :
    Proven (a.site d e).equation :=
  Proofs.call a hk

/-- The forwarding comparison is derivable in every context. -/
theorem forward_eq (Γ : Ctx sig) : Proven ((forward N Γ).site .detNb .none).equation :=
  Proofs.forward_eq Γ

/-- The exact final-rule criterion needs no typing assumptions for forwarding. -/
theorem forward_last (Γ : Ctx sig) :
    Step (specs N) (HeapTypicality.effects N) Proven .replace ((forward N Γ).site .detNb .none).equation ↔
      ∀ γ : (model N).env Γ, supp (𝔸 := N) γ = ∅ :=
  Proofs.forward_last Γ

/-- The original equation survives adding any variable. Its final inference can change. -/
theorem weaken (A : sig.Ty) :
    let j := ((forward N []).site .detNb .none).equation
    Step (specs N) (HeapTypicality.effects N) Proven .replace j ∧ Proven (wk A j) ∧
      (Step (specs N) (HeapTypicality.effects N) Proven .replace (wk A j) ↔
        ∀ γ : (model N).env [A], supp (𝔸 := N) γ = ∅) :=
  Proofs.weaken A

end SSA.BasePreservation.Coarse
