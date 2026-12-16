module

public import Silmaril.SSA.BasePreservation.Abstraction.Defs
import Silmaril.SSA.RuleCorrespondence.Control

/-! Move a region under a constant lambda without transporting its
equational derivation to a larger name context. -/

public section

namespace SSA.BasePreservation.Abstraction.Proofs
open Nom Ref SSA.Std Escape BaseStructure

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy} {S : Specs (model N)}
  {L : LTyR (model N) Γ l} {P : Assn (model N) Γ} {r t : RTm (model N) Γ l .reg}
  {m : Mode} {φ ε : Fx} {A : sig.Ty}

local notation "D" => Der S (HeapTypicality.effects N)

private theorem unit_wk {j : Site.J N} (d : D j) : D (wk .unit j) :=
  weaken_nameFree (heapSubst N) d .unit (fun a => supp_punit a)

private theorem force :
    D (.lab m (.arr .unit P.wk ε) (.lam (.app .stoup .unit)) (.arr A P.wk ε)) :=
  .lam (𝓔 := HeapTypicality.effects N) (ε := ε) (.app .stoup .unit (Fx.le_refl _))

theorem delayed (A : sig.Ty) (d : D (.reg m L r P ε)) :
    D (.lab m L (delay A r) (.arr A P.wk ε)) :=
  .sletLab (.lam (unit_wk d)) force

theorem delayed_eq (A : sig.Ty) (d : D (.eqReg L r t P)) :
    D (.eqLab L (delay A r) (delay A t) (.arr A P.wk φ)) :=
  .congSletLab (.congLam (unit_wk d)) (.reflLab (force (P := P) (ε := φ)))

private theorem cancel (r : RTm (model N) Γ l .reg) : (r.wk (A := .unit)).subst₁ .unit = r := by
  rw [RTm.subst₁, wk_eq_subst, subst_subst, Subst.wk_comp_cons, RuleCorrespondence.subst_identity]

private theorem commute (r : RTm (model N) Γ l .reg) :
    (RTm.lam (A := .unit) r.wk).wk (A := A) = .lam ((r.wk (A := A)).wk) := by
  rw [wk_eq_subst, RTm.subst, subst_wk, ← wk_eq_subst]

theorem inline (d : D (.reg .part L r P Fx.none)) (h : D (.reg .part (L.wk (A := A)) r.wk P.wk Fx.none)) :
    D (.eqLab L (delay A r) (.lam r.wk) (.arr A P.wk .none)) := by
  let f := RTm.lam (A := .unit) r.wk
  let u : RTm (model N) Γ (.arr .unit) (.lab (.arr A)) := .lam (.app .stoup .unit)
  have x : D (.reg .part (L.wk (A := A)) (.app (.lam (A := .unit) r.wk.wk) .unit) P.wk Fx.none) :=
    .app (.lam (unit_wk h)) .unit (Fx.le_refl _)
  have eu : u.ssubst f = .lam (.app (.lam (A := .unit) r.wk.wk) .unit) := by
    change RTm.lam (.app (RTm.lam (A := .unit) r.wk).wk .unit) = _
    rw [commute]
  have y : D (.lab .part L (u.ssubst f) (.arr A P.wk .none)) := by rw [eu]; exact .lam x
  have a := Der.stoupBetaLab (t := f) (s := u) (delayed A d) y
  have b := (RootBeta.ValueStep.contract (.arrow _ .unit) x).2
  rw [cancel] at b
  rw [eu] at a
  exact .transLab a (.congLam b)

end SSA.BasePreservation.Abstraction.Proofs
