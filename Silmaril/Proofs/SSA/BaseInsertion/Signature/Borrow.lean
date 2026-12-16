module

public import Silmaril.Proofs.SSA.BaseInsertion.Signature.Take

/-!
# Replace two closed producers by the same specification statement

Here the first producer removes its cell by exhale. Its opaque operation
belongs to the expanded signature. The cancellation follows the first
example in `BaseInsertion`.
-/

public section
noncomputable section

namespace SSA.BaseInsertion.Signature.Proofs

open Nom Ref SepAlg BaseStructure

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}

abbrev anyExit : LTyR (model N) Γ finish := .arr .unit .top .one
abbrev stop : RTm (model N) Γ finish .reg := .app .stoup .unit

theorem stop_type {m : Mode} (P : Assn (model N) Γ) :
    Der (specs N) (effects N) (.reg m anyExit stop P Fx.one) :=
  .conseq (.app .stoup .unit (Fx.one_le _)) (fun _ _ _ => trivial)

private theorem determinate (v : Tm sig .pure Γ value) :
    ∀ δ : (model N).env (.unit :: Γ),
      (((pointed N v).wk.wk (A := .unit)).fam δ).Determinate := by
  rintro δ w p q p' q' x y hj hk ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  have e : a = b := Val.name.inj (ha.symm.trans hb)
  subst b
  exact ⟨rfl, join_cancel hj hk⟩

private theorem borrow_type (v : Tm sig .pure Γ value) (P : Assn (model N) Γ) :
    Der (specs N) (effects N)
      (.reg .part anyExit (borrow N v) P Fx.none) := by
  refine .subEffectReg (.inhale (𝓔 := effects N) (ε := Fx.detNb.both Fx.one) ?_)
    (Fx.le_none _)
  exact .exhale (𝓔 := effects N) (ε := Fx.one) .unit (determinate v) (stop_type _)

private abbrev useCell : RTm (model N) Γ finish (.lab (.arr value)) := .lam (borrow N (.var .z))
abbrev accepts : LTyR (model N) Γ (.arr value) := .arr value .top .none

private theorem use_type :
    Der (specs N) (effects N) (.lab .part (anyExit (Γ := Γ)) useCell accepts) :=
  .lam (𝓔 := effects N) (ε := Fx.none) (borrow_type _ _)

private theorem use_wk {A : sig.Ty} : (useCell (N := N) (Γ := Γ)).wk (A := A) = useCell := by
  simp only [useCell, borrow, RTm.wk, RTm.ren, Tm.ren]
  congr 2
  · refine Assn.ext fun ⟨⟨δ, v⟩, u⟩ => ?_
    simp only [Assn.ren, Assn.map, Assn.wk, pointed, Model.val, Model.var]
    rw [Model.renEnv_lift, Model.renEnv_lift]
  · congr 1
    refine Assn.ext fun ⟨⟨⟨δ, v⟩, u⟩, u'⟩ => ?_
    simp only [Assn.ren, Assn.map, Assn.wk, pointed, Model.val, Model.var]
    rw [Model.renEnv_lift, Model.renEnv_lift, Model.renEnv_lift]

private theorem borrow_subst (v : Tm sig .pure Γ value) :
    (borrow N (.var .z)).subst₁ v = borrow N v := by
  simp only [borrow, RTm.subst₁, RTm.subst, Tm.subst]
  congr 1
  · refine Assn.ext fun ⟨δ, u⟩ => ?_
    simp only [Assn.substS, Assn.map, Assn.wk, pointed, Model.val, Model.var]
    rw [Model.substEnv_lift, Model.substEnv_cons]
  · congr 1
    refine Assn.ext fun ⟨⟨δ, u⟩, u'⟩ => ?_
    simp only [Assn.substS, Assn.map, Assn.wk, pointed, Model.val, Model.var]
    rw [Model.substEnv_lift, Model.substEnv_lift, Model.substEnv_cons]

private theorem avail :
    ((pointed N (ptr (Γ := [loc]) .z)).wk (A := .unit)).AvailNu := by
  intro γ w a _ ha
  refine ⟨(), _, ⟨a, ?_, rfl⟩, _, Heap.join_single (fun h => ha (Heap.dom_subset_supp w h)) _⟩
  rw [val_ptr]
  rfl

abbrev direct (N : Type) [DecidableEq N] [Infinite N] : RTm (model N) [] (.arr value) .reg :=
  .new (.app .stoup (ptr .z))

theorem direct_type :
    Der (specs N) (effects N) (.reg .tot (.arr value freshResult .one)
      (direct N) .emp (Fx.detNb.both Fx.one)) := by
  refine .new (𝓔 := effects N) (ε := Fx.one) ?_
  refine .conseq (.app .stoup (ptr .z) (Fx.one_le _)) ?_
  rintro ⟨γ, a⟩ w ⟨he, hf⟩
  exact ⟨a, ⟨rfl, he⟩, hf⟩

theorem relax_total {r : RTm (model N) [] (.arr value) .reg} {ε : Fx}
    (d : Der (specs N) (effects N) (.reg .tot (.arr value freshResult .one) r .emp ε)) :
    Der (specs N) (effects N) (.reg .tot accepts r .emp Fx.none) := by
  have h := Der.thenReg d Fx.none
  refine .subEffectReg (.narrowReg h (.arr (fun _ _ _ => trivial) ?_)) (Fx.le_none _)
  exact ⟨fun g => g.2, fun g => g.2, fun g => g.2⟩

theorem relax {r : RTm (model N) [] (.arr value) .reg} {ε : Fx}
    (d : Der (specs N) (effects N) (.reg .tot (.arr value freshResult .one) r .emp ε)) :
    Der (specs N) (effects N) (.reg .part accepts r .emp Fx.none) :=
  .forgetReg (relax_total d)

private theorem under (A : sig.Ty) :
    (borrow N (Γ := value :: Γ) (.var .z)).ren (Ren.wk (A := A)).lift = borrow N (.var .z) := by
  have h := use_wk (N := N) (Γ := Γ) (A := A)
  exact RTm.lam.inj h

/-- Supply a typing under the two new binders explicitly. The proof
does not appeal to unrestricted weakening. -/
theorem producer_eq (u : RTm (model N) [value] finish .reg)
    (hu : Der (specs N) (effects N) (.lab .part anyExit (.lam u) accepts))
    (hw : Der (specs N) (effects N) (.reg .part (anyExit (Γ := [value, loc, .unit]))
      ((u.ren Ren.wk.lift).ren Ren.wk.lift) .top Fx.none)) :
    Der (specs N) (effects N) (.eqReg anyExit (.slet (.lam u) (code N))
      (.slet (.lam u) (direct N)) .emp) := by
  let statement : RTm (model N) [] finish .reg :=
    .exhale .unit .emp (.new (.inhale value ((result N).ren Ren.wk.lift.lift)
      ((u.ren Ren.wk.lift).ren Ren.wk.lift)))
  have hs : Der (specs N) (effects N) (.reg .part anyExit statement (.star .emp .emp)
      (Fx.detNb.both (Fx.detNb.both (Fx.none.both Fx.none)))) := by
    refine .exhale (𝓔 := effects N) (ε := Fx.detNb.both (Fx.none.both Fx.none)) .unit ?_ ?_
    · rintro γ w w₁ p₁ w₂ p₂ a b h₁ h₂ rfl rfl
      exact ⟨rfl, join_cancel h₁ h₂⟩
    · exact .new (𝓔 := effects N) (ε := Fx.none.both Fx.none)
        (.inhale (𝓔 := effects N) (ε := Fx.none) (.conseq hw (fun _ _ _ => trivial)))
  have eq {r : RTm (model N) [] (.arr value) .reg} {ε : Fx}
      (d : Der (specs N) (effects N) (.reg .tot (.arr value freshResult .one) r .emp ε)) (hn : ε.nb) :
      Der (specs N) (effects N) (.eqReg anyExit (.slet (.lam u) r) statement .emp) := by
    have e := Der.replace (F := .emp) (Q := result N) u d hn
      (fun _ _ ha _ hb => ha.trans hb.symm)
      ⟨fun _ _ _ _ _ h k => h.2.trans k.2.symm, fun _ _ _ _ _ _ _ _ _ _ h k => h.1.trans k.1.symm⟩
      (fun a => ⟨a, rfl⟩) (ε := Fx.none) (by rw [Std.star_emp]; exact .sletReg hu (relax d)) hs
    rwa [Std.star_emp] at e
  exact .transReg (eq code_type ⟨trivial, trivial, trivial, trivial⟩) (.symmReg (eq direct_type ⟨trivial, trivial⟩))

private theorem direct_cancel :
    Der (specs N) (effects N)
      (.eqReg anyExit (.slet useCell (direct N)) stop .emp) := by
  have start := Der.sletReg use_type (relax (direct_type (N := N)))
  have call : Der (specs N) (effects N)
      (.reg .part (anyExit (Γ := [loc])) (.app useCell (ptr .z)) (.and .emp .fresh) Fx.none) :=
    .conseq (.app use_type (ptr .z) (Fx.le_refl _)) (fun _ _ _ => trivial)
  have h := borrow_type (N := N) (ptr (Γ := [loc]) .z) (.and .emp .fresh)
  have β := Der.arrBeta (𝓔 := effects N) (ε' := Fx.none) call (by rwa [borrow_subst])
  rw [borrow_subst] at β
  have step : (direct N).ssubst useCell = .new (.app useCell (ptr .z)) := by
    simp only [RTm.ssubst, use_wk]
  have cut := Der.stoupBetaReg (𝓔 := effects N) (ε' := Fx.detNb.both Fx.none) start
    (by rw [step]; exact .new (𝓔 := effects N) (ε := Fx.none) call)
  rw [step] at cut
  exact .transReg cut (.transReg (.congNew β) (.newInhaleExhale stop avail (determinate _)
    (.new (𝓔 := effects N) (ε := Fx.none) h) (stop_type _)))

theorem trip_eq : Der (specs N) (effects N) (.eqReg anyExit (trip N) stop .emp) :=
  .transReg (producer_eq _ use_type (by rw [under, under]; exact borrow_type _ _)) direct_cancel

theorem trip_type : Der (specs N) (effects N) (.reg .part anyExit (trip N) .emp Fx.one) :=
  .eqEffectReg (.sletReg use_type (relax code_type)) trip_eq (stop_type _)

end SSA.BaseInsertion.Signature.Proofs
