module

public import Silmaril.Proofs.SSA.BasePreservation.DiscardName.Expand

/-! Does congruence for an unused name generator reflect open equations?
Closing the binder may erase the obstacle to weakening. -/

public section

namespace SSA.BasePreservation.DiscardName.Proofs
open Ref Nom SSA.Std BaseStructure Escape
open Weakening (code result forward)

variable {N : Type} [DecidableEq N] [Infinite N] {S : Specs (model N)}
  {Γ : Ctx sig} {l : sig.LTy} {L : LTyR (model N) Γ l}
  {r t : RTm (model N) Γ l .reg} {P : Assn (model N) Γ}

local notation "D" => Der S (HeapTypicality.effects N)

theorem close_eq (ha : ∀ {Δ k} X (x y : RTm (model N) Δ k .reg) Q, ¬ S.ax X x y Q)
    (e : D (.eqReg L r t P)) (a : D (wk Addr (.reg .part L r P Fx.none)))
    (b : D (wk Addr (.reg .part L t P Fx.none))) :
    D (.eqReg L (.new r.wk) (.new t.wk) P) := by
  obtain ⟨dr, dt⟩ := Endpoints.region ha e
  exact (equation_iff ha).mpr ⟨e, (of_wk dr a).1, (of_wk dt b).1⟩

theorem weakening_iff :
    (∀ (j : Site.J N) A, Proven j → Proven (wk A j)) ↔
    (∀ {Γ l} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ} {r t : RTm (model N) Γ l .reg},
      Proven (.eqReg L (.new r.wk) (.new t.wk) P) →
      Proven (.eqReg (L.wk (A := Addr)) r.wk t.wk (P.wk.and Assn.fresh))) := by
  constructor
  · intro h Γ l L P r t e
    have c := ((equation_iff (S := specs N) (fun _ _ _ _ a => a)).mp e).1
    exact (AddressTest.fresh_eq c).mp (h _ Addr c)
  · intro h
    apply AddressTest.weakening_iff.mpr
    intro s _ _ c a b
    have e := AddressTest.before s c a b
    exact h (close_eq (S := specs N) (fun _ _ _ _ q => q) e
      (.subEffectReg a (Fx.le_none _)) (.subEffectReg b (Fx.le_none _)))

theorem counterexample (N : Type) [DecidableEq N] [Infinite N] :
    let r := forward (code N)
    let t := RTm.specTm .emp (result N)
    let L := LTyR.arr (I := model N) (Γ := []) (.base SBase.val) .top Fx.one
    Der (Weakening.specs N) (HeapTypicality.effects N) (.eqReg L (.new r.wk) (.new t.wk) .emp) ∧
      ¬ Der (Weakening.specs N) (HeapTypicality.effects N)
        (.eqReg (L.wk (A := Addr)) r.wk t.wk (Assn.emp.and Assn.fresh)) := by
  intro r t L
  have e := Weakening.closed_equation N
  obtain ⟨labs, bad⟩ := Abstraction.Imprecise.counterexample N .none
  obtain ⟨a, b⟩ := (Abstraction.constant_eq (S := Weakening.specs N) (fun _ _ _ _ q => q) e).mp labs
  refine ⟨close_eq (S := Weakening.specs N) (fun _ _ _ _ q => q) e a b, fun h => bad (.conseqEq h ?_)⟩
  rintro ⟨γ, x⟩ w hw
  refine ⟨hw, ?_⟩
  change Disjoint (supp (𝔸 := N) x) (supp γ)
  rw [supp_punit]
  exact Finset.disjoint_empty_right _

end SSA.BasePreservation.DiscardName.Proofs
