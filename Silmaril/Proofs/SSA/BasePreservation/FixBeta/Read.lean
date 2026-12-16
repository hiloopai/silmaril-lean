module

public import Silmaril.SSA.BasePreservation.FixBeta.Defs

/-! The folded read has a total proof with the empty order on unit. -/

public section

namespace SSA.BasePreservation.FixBeta.Proofs

open Nom Ref SSA.Std SepAlg BaseStructure Escape
open Invariant (finish loc)
open Silmaril.SSA.StoupRead (someZero)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}

private theorem exit_type : Proven (.lab .tot (Read.out N) (Read.exit N) (Read.input N .one)) := by
  unfold Read.exit Read.input Read.out Invariant.cell
  have h : Proven (N := N) (.reg .tot (.arr .unit .top .one)
      (BaseStructure.Read.readJump (Γ := [.unit, loc]) (.var (.s .z)))
      ((pt (.var (.s .z)) (numT 0)).star .emp) (Fx.one.both Fx.one)) := by
    refine .op (𝓔 := HeapTypicality.effects N) (Sg := specs N) (f := SEOp.read) (ε := Fx.one)
      (.var (.s .z)) (numT 0) (.conseq (.app .stoup .unit (Fx.one_le _)) (fun _ _ _ => trivial))
  rw [Std.star_emp, ← Std.pt_wk_num] at h
  exact .lam (𝓔 := HeapTypicality.effects N) (ε := Fx.one)
    (.subEffectReg h (Fx.le_both (Fx.le_refl _) (Fx.le_refl _)))

private theorem observe_type (Q : Assn (model N) Γ) (K : LTyR (model N) Γ finish)
    (hz : Q.Entails someZero) :
    Proven (.reg .tot (.prod (.arr .unit Q.wk .one) K)
      (.observe .unit someZero (.app (.fst .stoup) .unit)) Q Fx.one) := by
  let L : LTyR (model N) Γ (.prod finish finish) :=
    .prod (.arr .unit .top .one) (.arr .unit .bot .none)
  let r : RTm (model N) Γ (.prod finish finish) .reg :=
    .observe .unit someZero (.app (.fst .stoup) .unit)
  have d : Proven (.reg .tot L r Q (Fx.one.both Fx.one)) := by
    refine .conseq (.observe (𝓔 := HeapTypicality.effects N) (P := someZero) (F := .emp)
      (ε := Fx.one) .unit (fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl) ?_) ?_
    · exact .conseq (.app (.fst .stoup) .unit (Fx.one_le _)) (fun _ _ _ => trivial)
    · exact fun γ w hw => ⟨w, emp, hz γ hw, rfl, join_emp w⟩
  have i := Der.roInv d ⟨trivial, trivial⟩ Q .emp Fx.one
  refine .subEffectReg (.narrowReg (.conseq i (fun _ w hw => ⟨w, emp, ⟨hw, hw⟩, rfl, join_emp w⟩))
    (.prod (.arr ?_ (Fx.one_le _)) ?_)) (Fx.le_both (Fx.le_both (Fx.le_refl _) (Fx.le_refl _)) (Fx.le_refl _))
  · rintro γ w ⟨p, _, ⟨_, hp⟩, rfl, hj⟩
    rw [join_func hj (join_emp p)]
    exact hp
  · cases K
    exact .arr (fun _ _ ⟨_, _, ⟨h, _⟩, _⟩ => h.elim)
      ⟨fun h => h.1.elim, fun h => h.1.elim, fun h => h.1.elim⟩

theorem folded : Proven (.lab .tot (Read.out N) (.fix (Read.exit N) (Read.body N)) (Read.input N .one)) := by
  let M := Read.input N Fx.one
  let ρ : (model N).ty .unit → (model N).ty .unit → Prop := fun _ _ => False
  have hρ : ∀ (π : FinPerm N) m n, ρ m n → ρ (π • m) (π • n) := fun _ _ _ h => h
  have hb : Proven (.lab .tot (.prod M.wk ((M.wk (A := .unit)).lower ρ hρ)) (Read.body N).wk M.wk) := by
    refine .lam (𝓔 := HeapTypicality.effects N) (ε := Fx.one) ?_
    apply observe_type
    intro γ w hw
    refine ⟨γ.1.1.2, ?_⟩
    change w ∈ (Invariant.cell N).sat γ.1.1 at hw
    simpa only [Invariant.cell, pt, Set.mem_ofPred_eq, val_numT, Model.val, Model.var] using hw
  have h := Der.fixTotal ρ hρ ⟨fun a => ⟨a, fun _ h => h.elim⟩⟩ exit_type hb
  exact .subLab h (.arr (fun _ _ hw => ⟨(), hw⟩) (Fx.le_refl _))

end SSA.BasePreservation.FixBeta.Proofs
