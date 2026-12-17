module

public import Silmaril.SSA.RecordEntailment.Defs

/-! Compute an arbitrary equivariant view by observing the empty footprint. -/

@[expose] public noncomputable section

namespace SSA.RecordEntailment.Proofs
open Ref SSA.Std BasePreservation.Escape SepAlg HeapTypicality

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A B Y : sig.Ty}

def shift (P : Assn (model N) (B :: Γ)) (Y : sig.Ty) : Assn (model N) (B :: Y :: Γ) :=
  P.map (fun δ => (δ.1.1, δ.2)) (fun _ _ => rfl)

private def read (G : Assn (model N) (B :: Γ)) : RTm (model N) Γ (.arr B) .reg :=
  .observe B G (.app .stoup (.var .z))

theorem run_lift (v : View N Γ A B) (Y : sig.Ty) : v.run.wk = (v.lift Y).run := by
  have h : v.graph.ren (Ren.wk (A := Y)).lift.lift = (v.lift Y).graph := by
    apply Assn.ext
    rintro ⟨⟨⟨γ, y⟩, a⟩, b⟩
    change v.graph.sat ((model N).renEnv (Ren.wk (A := Y)).lift.lift (((γ, y), a), b)) = _
    rw [Model.renEnv_lift, Model.renEnv_lift, Model.renEnv_wk]
    rfl
  simp [View.run, RTm.wk, RTm.ren, Tm.ren, Ren.lift, h]

private theorem read_wk (G : Assn (model N) (B :: Γ)) : (read G).wk (A := Y) = read (shift G Y) := by
  have h : G.ren (Ren.wk (A := Y)).lift = shift G Y := by
    apply Assn.ext
    rintro ⟨⟨γ, y⟩, b⟩
    change G.sat ((model N).renEnv (Ren.wk (A := Y)).lift ((γ, y), b)) = _
    rw [Model.renEnv_lift, Model.renEnv_wk]
    rfl
  simp [read, RTm.wk, RTm.ren, Tm.ren, Ren.lift, h]

theorem jump (U : Assn (model N) (B :: Γ)) (x : Var Γ B) {P : Assn (model N) Γ}
    (h : ∀ γ w, w ∈ P.sat γ → w ∈ U.sat (γ, (model N).var x γ)) :
    Proven (.reg .part (.arr B U .none) (.app .stoup (.var x)) P Fx.none) := by
  refine .conseq (.app .stoup (.var x) (Fx.le_refl _)) ?_
  intro γ w hw
  change w ∈ U.sat (γ, (model N).val (.var x) γ)
  rw [Model.val_var]
  exact h γ w hw

private theorem read_at (G U : Assn (model N) (B :: Γ)) (x : Var Γ B) (P : Assn (model N) Γ)
    (funct : ∀ γ, (G.fam γ).Functional) (empty : ∀ δ w, w ∈ G.sat δ → w = emp)
    (h : ∀ γ w, w ∈ P.sat γ → emp ∈ G.sat (γ, (model N).var x γ) ∧ w ∈ U.sat (γ, (model N).var x γ)) :
    let L := LTyR.arr B U .none
    Proven (.reg .part L (read G) P Fx.none) ∧ Proven (.eqReg L (read G) (.app .stoup (.var x)) P) := by
  let L := LTyR.arr B U .none
  let R := (G.subst (.var x)).star P
  have includeG : P.Entails R := by
    intro γ w hw
    refine ⟨emp, w, ?_, hw, join_comm (join_emp w)⟩
    change emp ∈ G.sat (γ, (model N).val (.var x) γ)
    rw [Model.val_var]
    exact (h γ w hw).1
  have cont : Proven (.reg .part L.wk (.app .stoup (.var .z)) (R.wk.and (Assn.eqTop (.var x))) Fx.none) := by
    apply jump (shift U B) .z
    rintro ⟨γ, z⟩ w ⟨⟨p, q, hp, hq, j⟩, eq⟩
    obtain rfl := empty _ p hp
    have eqw := join_func j (join_comm (join_emp q))
    subst w
    change z = (model N).val (.var x) γ at eq
    rw [Model.val_var] at eq
    subst z
    exact (h γ q hq).2
  have d : Proven (.reg .part L (read G) P Fx.none) :=
    .conseq (.subEffectReg (.observe (𝓔 := effects N) (ε := Fx.none) (.var x) funct cont) (Fx.le_none _)) includeG
  let r : RTm (model N) (B :: Γ) (.arr B) .reg := .app .stoup (.var .z)
  have eq : r.subst₁ (.var x) = .app .stoup (.var x) := by
    simp [r, RTm.subst₁, RTm.subst, Tm.subst, Subst.cons]
  have j := jump U x (fun γ w p => (h γ w p).2)
  rw [← eq] at j ⊢
  refine ⟨d, Der.observeLaw (.var x) r funct ?_ d j⟩
  intro γ w hw
  obtain ⟨p, q, hp, _, j⟩ := includeG γ hw
  exact ⟨p, q, hp, trivial, j⟩

private theorem read_type (v : View N Γ A B) (P : Assn (model N) (A :: Γ)) :
    Proven (.reg .part (LTyR.arr B (v.image P) .none).wk (read v.graph) P Fx.none) := by
  let L := LTyR.arr B (v.image P) .none
  let R := v.graph.star P.wk
  have h : Proven (.reg .part L.wk.wk (read v.graph).wk R Fx.none) := by
    rw [read_wk]
    refine (read_at (shift v.graph B) (shift (shift (v.image P) A) B) .z R
      (fun _ _ _ _ _ _ _ _ _ _ h g => h.2.symm.trans g.2) (fun _ _ p => p.1) ?_).1
    rintro ⟨⟨γ, x⟩, b⟩ w ⟨_, q, ⟨rfl, eq⟩, hq, j⟩
    have eqw := join_func j (join_comm (join_emp q))
    subst w
    exact ⟨⟨rfl, eq⟩, x, hq, eq⟩
  refine .conseq (.exReg (𝓔 := effects N) (L := L.wk) (ε := Fx.none) h) ?_
  rintro ⟨γ, x⟩ w hw
  exact ⟨v.get γ x, emp, w, ⟨rfl, rfl⟩, hw, join_comm (join_emp w)⟩

theorem forward (v : View N Γ A B) (P : Assn (model N) (A :: Γ)) :
    Proven (.lab .part (.arr B (v.image P) .none) v.run (.arr A P .none)) :=
  Der.lam (𝓔 := effects N) (read_type v P)

-- A real jump can replace the ghost observation if the actual computes
-- the view on the admitted inputs. No hypothesis about other inputs.
theorem pure (v : View N Γ A B) (P : Assn (model N) (A :: Γ)) (b : Tm sig .pure (A :: Γ) B)
    (h : ∀ γ x, (P.sat (γ, x)).Nonempty → v.get γ x = (model N).val b (γ, x)) :
    let K := LTyR.arr B (v.image P) .none
    let M := LTyR.arr A P .none
    Proven (.lab .part K (.lam (.app .stoup b)) M) ∧ Proven (.eqLab K (.lam (.app .stoup b)) v.run M) := by
  let K := LTyR.arr B (v.image P) .none
  have j : Proven (.reg .part K.wk (.app .stoup b) P Fx.none) :=
    .conseq (.app .stoup b (Fx.le_refl _)) (fun ⟨γ, x⟩ w p => ⟨x, p, h γ x ⟨w, p⟩⟩)
  have f : ∀ γ, (v.graph.fam γ).Functional := fun _ _ _ _ _ _ _ _ _ _ p q => p.2.symm.trans q.2
  have e : P.Entails ((v.graph.subst b).star .top) :=
    fun ⟨γ, x⟩ w p => ⟨emp, w, ⟨rfl, h γ x ⟨w, p⟩⟩, trivial, join_comm (join_emp w)⟩
  let r : RTm (model N) (B :: A :: Γ) (.arr B) .reg := .app .stoup (.var .z)
  have eq : r.subst₁ b = .app .stoup b := by simp [r, RTm.subst₁, RTm.subst, Tm.subst, Subst.cons]
  have d := Der.observeLaw b r f e (read_type v P) (eq.symm ▸ j)
  rw [eq] at d
  exact ⟨Der.lam (L := K) (𝓔 := effects N) j, .congLam d.symmReg⟩

theorem run_at (v : View N Γ A B) (P : Assn (model N) (A :: Γ)) (x : Var Γ A) (b : Var Γ B)
    (F : Assn (model N) Γ)
    (h : ∀ γ w, w ∈ F.sat γ → w ∈ P.sat (γ, (model N).var x γ) ∧ v.get γ ((model N).var x γ) = (model N).var b γ) :
    let L := LTyR.arr B (v.image P) .none
    Proven (.reg .part L (.app v.run (.var x)) F Fx.none) ∧
      Proven (.eqReg L (.app v.run (.var x)) (.app .stoup (.var b)) F) := by
  let L := LTyR.arr B (v.image P) .none
  let G := v.graph.substS ((Subst.id Γ).cons (.var x)).lift
  have spec (γ) (y) (w) : w ∈ G.sat (γ, y) ↔ w = emp ∧ v.get γ ((model N).var x γ) = y := by
    change w ∈ v.graph.sat ((model N).substEnv ((Subst.id Γ).cons (.var x)).lift (γ, y)) ↔ _
    rw [Model.substEnv_lift, Model.substEnv_cons, Model.substEnv_id, Model.val_var]
    rfl
  have call : Proven (.reg .part L (.app v.run (.var x)) F Fx.none) := by
    refine .conseq (.app (forward v P) (.var x) (Fx.le_refl _)) ?_
    intro γ w hw
    change w ∈ P.sat (γ, (model N).val (.var x) γ)
    rw [Model.val_var]
    exact (h γ w hw).1
  obtain ⟨d, e⟩ := read_at G (v.image P) b F
    (fun γ _ _ _ _ _ _ _ _ _ p q => ((spec γ _ _).mp p).2.symm.trans ((spec γ _ _).mp q).2)
    (fun δ _ hw => ((spec δ.1 δ.2 _).mp hw).1)
    (fun γ w hw => ⟨(spec γ _ _).mpr ⟨rfl, (h γ w hw).2⟩, _, h γ w hw⟩)
  have eq : (read v.graph).subst₁ (.var x) = read G := by
    simp [read, RTm.subst₁, RTm.subst, Tm.subst, Subst.lift, G]
  rw [← eq] at d e
  exact ⟨call, (Der.arrBeta (r := read v.graph) call d).transReg e⟩

end SSA.RecordEntailment.Proofs
