module

public import Silmaril.Proofs.SSA.BasePreservation.Parallel.Grade

/-! Extract a unit thread's typing when the other thread and the continuation
return immediately. See Neel Krishnaswami, `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

namespace SSA.BasePreservation.Parallel.Proofs
open Ref Nom SSA.Std BaseStructure Escape Conservativity.Sequential

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy} {p : sig.CTy}
  {A B : sig.Ty}

open SepAlg

abbrev U : sig.LTy := .arr .unit
abbrev now : RTm (model N) Γ U .reg := .app .stoup .unit

variable {L : LTyR (model N) Γ U} {P P₁ P₂ F : Assn (model N) Γ}
  {Q₁ Q₂ : Assn (model N) (.unit :: Γ)} {x : RTm (model N) Γ U .reg} {ε ε₁ ε₂ : Fx}

theorem returns (d : Proven (.reg .part L now P ε)) (γ : (model N).env Γ) {w : Heap N}
    (hw : w ∈ P.sat γ) : w ∈ L.at γ () := by
  have h : ValidReg .part L now P ε := valid d
  have he : (model N).M.Exits (now.den γ) w ∅ () w := .ret _ _
  obtain ⟨q, hj, hq⟩ := (h γ).1.exits (L.supports_post γ) hw (join_emp w) he
    (Finset.disjoint_empty_left _)
  obtain rfl := join_func hj (join_emp q)
  exact hq

private theorem framed (d : Proven (.reg .part (.arr .unit Q₁ .one) x P₁ ε₁))
    (h : ∀ γ u v w f z, u ∈ Q₁.sat (γ, ()) → v ∈ P₂.sat γ → Join u v w →
      f ∈ F.sat γ → Join w f z → z ∈ L.at γ ()) :
    Proven (.reg .part L x ((P₁.star P₂).star F) Fx.none) := by
  have hd := Der.thenReg ((d.frameReg P₂).frameReg F) Fx.none
  cases L with
  | arr _ Q φ =>
    refine .subEffectReg (.narrowReg hd (.arr ?_ ⟨fun a => a.2.elim, fun a => a.2.elim, fun a => a.2.elim⟩)) (Fx.le_none _)
    rintro ⟨γ, _⟩ z ⟨w, f, ⟨u, v, hu, hv, hj⟩, hf, j⟩
    exact h γ u v w f z hu hv hj hf j

variable (dc : Proven (.reg .part L.wk.wk now
  ((Q₁.wk.star (Q₂.ren Ren.wk.lift)).star F.wk.wk) ε))

include dc in
private theorem finish (γ : (model N).env Γ) (u v w f z : Heap N)
    (hu : u ∈ Q₁.sat (γ, ())) (hv : v ∈ Q₂.sat (γ, ())) (hj : Join u v w)
    (hf : f ∈ F.sat γ) (h : Join w f z) : z ∈ L.at γ () := by
  have hv' : v ∈ (Q₂.ren (Ren.wk (A := .unit)).lift).sat ((γ, ()), ()) := by
    change v ∈ Q₂.sat ((model N).renEnv (Ren.wk (A := .unit)).lift ((γ, ()), ()))
    rwa [Model.renEnv_lift, Model.renEnv_wk]
  have hn := returns dc ((γ, ()), ()) ⟨w, f, ⟨u, v, hu, hv', hj⟩, hf, h⟩
  rwa [LTyR.at_wk, LTyR.at_wk] at hn

include dc in
theorem left_thread (d : Proven (.reg .part (.arr .unit Q₁ .one) x P₁ ε₁))
    (e : Proven (.reg .part (.arr .unit Q₂ .one) now P₂ ε₂)) :
    Proven (.reg .part L x ((P₁.star P₂).star F) Fx.none) :=
  framed d fun γ u v w f z hu hv => finish dc γ u v w f z hu (returns e γ hv)

include dc in
theorem right_thread (d : Proven (.reg .part (.arr .unit Q₁ .one) now P₁ ε₁))
    (e : Proven (.reg .part (.arr .unit Q₂ .one) x P₂ ε₂)) :
    Proven (.reg .part L x ((P₁.star P₂).star F) Fx.none) := by
  have h := framed (P₂ := P₁) (F := F) (L := L) e fun γ v u w f z hv hu j =>
    finish dc γ u v w f z (returns d γ hu) hv (join_comm j)
  refine .conseq h ?_
  rintro _ _ ⟨w, f, ⟨u, v, hu, hv, hj⟩, hf, j⟩
  exact ⟨w, f, ⟨v, u, hv, hu, join_comm hj⟩, hf, j⟩

end SSA.BasePreservation.Parallel.Proofs
