module

public import Silmaril.Proofs.SSA.BasePreservation.ChangeExits.Context

/-! Use the actual left-hand typing, without inferring a common
intermediate label contract. No condition is imposed on the continuation. -/

public section

namespace SSA.BasePreservation.ChangeExits.Proofs
open Ref SSA.Std BaseStructure BaseStructure.Standard Escape SepAlg RecordSaturation

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l : sig.LTy}
  {a b : RTm (model N) (Addr :: Γ) l .reg} {ε : Fx}

theorem allocation (v : Tm sig .pure Γ (sig.esrc .alloc)) (e : Edit a b)
    (h : ∀ {Θ} (σ : Subst Γ Θ), ∃ (X : LTyR (model N) Θ l) (φ : Fx),
      Proven (.reg .part X.wk (a.subst σ.lift) (allocSpec.postAt (v.subst σ) .unit) φ)) :
    Allocation v a b := by
  intro Θ σ
  obtain ⟨X, φ, d⟩ := h σ
  have eq := (apply_edit (edit_subst e σ.lift) d).2
  apply Der.narrowEq (L := X) _ (exits_sub _)
  refine .conseqEq (.congOp (Sg := specs N) (f := .alloc) (F := .emp) .unit (fun _ => rfl)
    (.conseqEq eq ?_)) ?_
  · rintro γ w ⟨p, _, hp, rfl, hj⟩
    rwa [join_func hj (join_emp p)]
  · exact fun _ w hw => ⟨w, emp, hw, rfl, join_emp w⟩

theorem compare (s : Site N) {v : RTm (model N) s.Γ (.arr s.A) .reg} (g : Edit s.c v)
    (hl : Proven s.left) (hr : Proven s.right)
    (hb : Proven (.reg .tot (.arr s.A (freshExit s.Q) .one) v s.P ε)) (hn : ε.nb) :
    Proven s.equation := by
  obtain ⟨d, e⟩ := apply_edit (.slet (.lam s.r) g) hl
  exact .transReg e (.replace s.r hb hn s.exactPre s.uniquePost (fun x => ⟨x, rfl⟩) d hr)

theorem substitute (s : Site N) (σ : Subst s.Γ Δ) {v : RTm (model N) s.Γ (.arr s.A) .reg}
    (g : Edit s.c v) (hl : Proven (subst (heapSubst N) s.left σ)) (hr : Proven (subst (heapSubst N) s.right σ))
    (hb : Proven (({s with c := v} : Site N).target σ ε)) (hn : ε.nb) :
    Proven (subst (heapSubst N) s.equation σ) := by
  obtain ⟨d, e⟩ := apply_edit (edit_subst (.slet (.lam s.r) g) σ) hl
  exact .transReg e (({s with c := v} : Site N).reapply σ hb hn d hr)

theorem obstruction (o : Obstruction N) {v : RTm (model N) o.site.Γ (.arr o.site.A) .reg}
    (g : Edit o.site.c v) : ¬ Producer o.site.Q v o.site.P := by
  intro h
  let σ := Subst.ofRen (Ren.wk (Γ := o.site.Γ) (A := o.added))
  obtain ⟨_, hn, hb⟩ := producer_exit σ o.site.exactPre h
  have he := substitute o.site σ g (o.left σ) (o.right σ) hb hn
  exact o.after (wk_subst o.site.equation o.added ▸ he)

theorem call {p : Parameters.Code N Γ} (u : Parameters.Call p Δ) {v : RTm (model N) Γ (.arr p.A) .reg} {d e : Fx}
    (g : Edit p.c v) (h : Producer p.Q v p.P)
    (hl : Proven (u.site d e).left) (hr : Proven (u.site d e).right) :
    Proven (u.site d e).equation := by
  obtain ⟨_, hn, hb⟩ := producer_exit u.args p.exactPre h
  exact compare (u.site d e) (edit_subst g u.args) hl hr hb hn

open Conservativity.Sequential

theorem embedded (s : Site N) (w : Reg sig s.Γ (.arr s.A)) (g : Edit s.c (embed (model N) w))
    (hc : Proven s.produce) (σ : Subst s.Γ Δ)
    (hl : Proven (subst (heapSubst N) s.left σ)) (hr : Proven (subst (heapSubst N) s.right σ)) :
    Proven (subst (heapSubst N) s.equation σ) := by
  obtain ⟨_, hn, hb⟩ := producer_exit σ s.exactPre (Tightening.producer (apply_edit g hc).1)
  exact substitute s σ g hl hr hb hn

end SSA.BasePreservation.ChangeExits.Proofs
