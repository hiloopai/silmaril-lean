module

public import Silmaril.SSA.BasePreservation.Endpoints.Defs
import Silmaril.Proofs.SSA.BasePreservation.Endpoints.Unit

/-!
# Syntactic presupposition for Krishnaswami's base equations

See `NOTICES/KrishnaswamiSSA` and
`docs/projects/compilers/ssa-v2/comparisons/base-endpoints.md`.
These new proofs use standard heap effects. The typing results assume an empty region axiom table.
-/

public section

namespace SSA.BasePreservation.Endpoints

open Ref SSA.Std BaseStructure

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
  {S : Specs (model N)} {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k}
  {r s : RTm (model N) Γ l .reg} {t u : RTm (model N) Γ l (.lab k)}
  {P : Assn (model N) Γ} {ε : Fx}

section

variable (ha : ∀ {Δ j} X (x y : RTm (model N) Δ j .reg) Q, ¬ S.ax X x y Q)
include ha

/-- The two sides are partially typable at the original stoup and precondition. -/
theorem region (d : Der S (HeapTypicality.effects N) (.eqReg L r s P)) :
    Der S (HeapTypicality.effects N) (.reg .part L r P Fx.none) ∧
      Der S (HeapTypicality.effects N) (.reg .part L s P Fx.none) :=
  Proofs.region ha d

/-- Keep the stoup and every entry assertion. The equation alone makes no effect promise. -/
theorem label (d : Der S (HeapTypicality.effects N) (.eqLab L t u M)) :
    Der S (HeapTypicality.effects N) (.lab .part L t (M.set .none)) ∧
      Der S (HeapTypicality.effects N) (.lab .part L u (M.set .none)) :=
  Proofs.label ha d

/-- Either side can inherit any region grade the other side has. -/
theorem reg_effect (e : Der S (HeapTypicality.effects N) (.eqReg L r s P)) :
    Der S (HeapTypicality.effects N) (.reg .part L r P ε) ↔
      Der S (HeapTypicality.effects N) (.reg .part L s P ε) :=
  Proofs.reg_effect ha e

/-- Either side can inherit all the entry grades of the other. -/
theorem lab_effect (e : Der S (HeapTypicality.effects N) (.eqLab L t u M)) :
    Der S (HeapTypicality.effects N) (.lab .part L t M) ↔
      Der S (HeapTypicality.effects N) (.lab .part L u M) :=
  Proofs.lab_effect ha e

/-- For root let, pair, injection and stoup β this criterion rules out all alternative proofs. -/
theorem reg_beta_iff (b : RegBeta r s) :
    Der S (HeapTypicality.effects N) (.eqReg L r s P) ↔
      Der S (HeapTypicality.effects N) (.reg .part L r P Fx.none) ∧
      Der S (HeapTypicality.effects N) (.reg .part L s P Fx.none) :=
  Proofs.reg_beta_iff ha b

/-- For projections, stoup β and fix unfolding, just the two partial typings suffice. -/
theorem lab_beta_iff (b : LabBeta t u) :
    Der S (HeapTypicality.effects N) (.eqLab L t u M) ↔
      Der S (HeapTypicality.effects N) (.lab .part L t (M.set .none)) ∧
      Der S (HeapTypicality.effects N) (.lab .part L u (M.set .none)) :=
  Proofs.lab_beta_iff ha b

end

/-! ## Testing weakening with a single sort -/

open Nom Escape

variable {Δ : Ctx sig} {B : sig.Ty}

/-- One slot carries at most one name. -/
theorem slot_small (x : (model N).ty slot) : (supp (𝔸 := N) x).card ≤ 1 :=
  Proofs.slot_small x

/-- If one unused variable can carry the missing support, its weakening suffices. -/
theorem reindex {j : Site.J N} (h : Der S (HeapTypicality.effects N) (wk B j)) (σ : Subst (ctx j) Δ)
    (v : Tm sig .pure Δ B)
    (cover : ∀ δ, supp (𝔸 := N) δ ⊆ supp ((model N).substEnv σ δ) ∪ supp ((model N).val v δ)) :
    Der S (HeapTypicality.effects N) (subst (heapSubst N) j σ) :=
  Proofs.reindex h σ v cover

/-- For each judgment independently, one slot suffices for any of the four base sorts. -/
theorem base {j : Site.J N} (h : Der S (HeapTypicality.effects N) (wk slot j)) (b : SBase) :
    Der S (HeapTypicality.effects N) (wk (.base b) j) :=
  Proofs.base h b

/-- It suffices to test unrestricted standard weakening on region equations with one fixed sort. -/
theorem single_sort :
    (∀ (j : Site.J N) A, Proven j → Proven (wk A j)) ↔
      (∀ {Γ l} {L : LTyR (model N) Γ l} {r s : RTm (model N) Γ l .reg} {P : Assn (model N) Γ},
        Proven (.eqReg L r s P) → Proven (.eqReg (L.wk (A := slot)) r.wk s.wk P.wk)) :=
  Proofs.single_sort

/-- Unit abstraction reflects equations. The entry effect is arbitrary. -/
theorem unit_iff (φ : Fx) :
    Proven (.eqReg L r s P) ↔ Proven (.eqLab L (.lam r.wk) (.lam s.wk) (.arr .unit P.wk φ)) :=
  Proofs.unit_iff φ

/-- Equivalently, test only unit abstractions with no promised effect and only add a slot. -/
theorem unit_test :
    (∀ (j : Site.J N) A, Proven j → Proven (wk A j)) ↔
      (∀ {Γ l} {L : LTyR (model N) Γ l} {r s : RTm (model N) Γ l .reg} {P : Assn (model N) Γ},
        let j : Site.J N := .eqLab L (.lam r.wk) (.lam s.wk) (.arr .unit P.wk .none)
        Proven j → Proven (wk slot j)) :=
  Proofs.unit_test

end SSA.BasePreservation.Endpoints
