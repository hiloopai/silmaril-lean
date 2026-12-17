module

public import Silmaril.Proofs.SSA.BasePreservation.ProtectedNames.PointerFlow.Example.Pair

/-! Establish nonblocking in the old contract by a value rewrite
under the pair assertion and cancellation of the two ghost commands. -/

public section
namespace SSA.BasePreservation.PointerFlow.Example.Proofs
open Nom Ref SSA.Std SepAlg BaseStructure Standard Escape

variable (N : Type) [DecidableEq N] [Infinite N] (Γ : Ctx sig)
local notation "E" => HeapTypicality.effects N

private theorem available : (offer N Γ).Avail :=
  fun δ w => ⟨(δ.2, δ.2), emp, (offered _ _ _).mpr ⟨rfl, rfl⟩, w, join_emp w⟩

private theorem determinate : ∀ δ, (((offer N Γ).wk (A := .unit)).fam δ).Determinate := by
  rintro ⟨δ, a⟩ w f x g y _ _ i j hx hy
  have eq : x = y := ((offered δ a _).mp hx).2.trans ((offered δ a _).mp hy).2.symm
  subst y
  exact ⟨rfl, join_cancel i j⟩

private theorem echo_type : Proven (.reg .tot (.arr Addr .emp .one) (echo N Γ) .emp Fx.one) := by
  let P := offer N Γ
  let L := LTyR.arr Addr (Assn.emp (I := model N) (Γ := Addr :: Addr :: Γ)) Fx.one
  let D := P.wk.and (Assn.eqTop .unit)
  let x : Tm sig .pure (.unit :: Pair :: Addr :: Γ) Addr := .var (.s (.s .z))
  let v : Tm sig .pure (.unit :: Pair :: Addr :: Γ) Addr := (first (Addr :: Γ)).wk
  have jump (z : Tm sig .pure (.unit :: Pair :: Addr :: Γ) Addr) :
      Proven (.reg .tot L.wk.wk (.app .stoup z) D Fx.one) := by
    refine .conseq (.app .stoup z (Fx.le_refl _)) ?_
    rintro ⟨⟨δ, a⟩, _⟩ w h
    exact ((offered δ a _).mp h.1).2
  have split : (P.star Assn.emp.wk).Entails ((P.wk.subst .unit).star P) := by
    rintro ⟨δ, a⟩ _ ⟨w, _, hw, rfl, j⟩
    have eq := ((offered δ a w).mp hw).2
    subst w
    exact ⟨emp, emp, hw, hw, j⟩
  let go (z : Tm sig .pure (.unit :: Pair :: Addr :: Γ) Addr) : RTm (model N) (Addr :: Γ) (.arr Addr) .reg :=
    .inhale Pair P (.exhale .unit P.wk (.app .stoup z))
  have type (z) : Proven (.reg .tot L (go z) .emp Fx.none) := by
    have a := Der.exhale (𝓔 := E) (ε := Fx.one) (F := P) .unit (determinate N Γ) (jump z)
    exact .subEffectReg (.inhaleTotal (𝓔 := E) (ε := Fx.detNb.both Fx.one)
      (available N Γ) (a.conseq split)) (Fx.le_none _)
  have val : ∀ δ, (D.sat δ).Nonempty → (model N).val v δ = (model N).val x δ := by
    rintro ⟨⟨γ, a⟩, b⟩ ⟨w, hw, _⟩
    simp only [v, x, Tm.wk, Model.val_ren, Model.val_var]
    erw [Model.renEnv_wk, first_at]
    exact ((offered γ a w).mp hw).1
  have same : Proven (.eqReg L.wk.wk (.app .stoup v) (.app .stoup x) D) := by
    let j : RTm (model N) (Addr :: .unit :: Pair :: Addr :: Γ) (.arr Addr) .reg := .app .stoup (.var .z)
    have sel (z : Tm sig .pure (.unit :: Pair :: Addr :: Γ) Addr) : j.subst₁ z = .app .stoup z := by
      simp only [j, RTm.subst₁, RTm.subst, Tm.subst, Tm.up_pure, Subst.cons]
    rw [← sel v, ← sel x]
    exact .rewrite j val ((sel v).symm ▸ (jump v).forgetReg) ((sel x).symm ▸ (jump x).forgetReg)
  have cmp : Proven (.eqReg L (go v) (go x) .emp) :=
    .congInhale (.conseqEq (.congExhale .unit (determinate N Γ) same) split)
  let r : RTm (model N) (Addr :: Γ) (.arr Addr) .reg := .app .stoup (.var .z)
  have ret : Proven (.reg .part L r .emp Fx.one) := .app .stoup (.var .z) (Fx.le_refl _)
  have cancel := Der.inhaleExhale r (available N Γ) (determinate N Γ) (type x).forgetReg ret
  exact .eqEffectReg (type v) (cmp.transReg cancel) ret

private theorem generated : Proven (.reg .tot (.arr Addr .emp .one) (program N Γ) .emp Fx.nbOnly) := by
  refine .sletReg (.lam (𝓔 := E) (ε := Fx.one) (echo_type N Γ)) ?_
  exact .subEffectReg (.new (𝓔 := E) (ε := Fx.one)
    (.conseq (.app .stoup (.var .z) (Fx.le_refl _)) (fun _ _ h => h.1)))
    ⟨False.elim, False.elim, fun _ => ⟨trivial, trivial⟩⟩

private theorem shifted : (program N []).wk (A := Addr) = program N [Addr] := by
  have e : (offer N []).ren ((Ren.wk (A := Addr)).lift.lift) = offer N [Addr] := by
    refine Assn.ext fun ⟨⟨δ, x⟩, a⟩ => Set.ext fun w => ?_
    simp only [Assn.ren, Assn.map]
    erw [Model.renEnv_lift, Model.renEnv_lift, offered, offered]
  have b : ((offer N []).wk (A := .unit)).ren ((Ren.wk (A := Addr)).lift.lift.lift) = (offer N [Addr]).wk := by
    rw [← e]
    refine Assn.ext fun ⟨δ, a⟩ => ?_
    simp only [Assn.ren, Assn.map]
    erw [Model.renEnv_lift]
    rfl
  simp only [program, echo, RTm.wk, RTm.ren, first, Tm.wk, Tm.ren, Ren.wk, Ren.lift, e, b]

theorem trial : Proven (ProtectedNames.trial (code N)) := by
  have h := generated N [Addr]
  rw [← shifted] at h
  refine .conseq (.narrowReg h (.arr ?_ (Fx.le_refl _))) (fun _ _ k => k.1)
  rintro ⟨⟨γ, x⟩, a⟩ w hw
  refine (freshExit_iff γ a w).mpr ⟨a, ?_, ?_⟩
  · rw [Weakening.empty_support]
    exact Finset.notMem_empty _
  · refine ⟨?_, hw⟩
    change a = (model N).val (Γ := [Addr]) (.var .z) (γ, a)
    rw [Model.val_var]
    rfl

end SSA.BasePreservation.PointerFlow.Example.Proofs
