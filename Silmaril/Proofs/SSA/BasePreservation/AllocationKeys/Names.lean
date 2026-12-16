module

public import Silmaril.Proofs.SSA.BasePreservation.AllocationKeys.Domain

/-! Empty-heap location inhale can supply any name but no key. At the
restricted heap exit compare it with generation to recover nonblocking.
This changes the derivation in place, even in labels and paired rules. -/

public section
namespace SSA.BasePreservation.AllocationKeys.Proofs.Keys
open Ref SSA.Std Escape SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy} {A : sig.Ty}
  {L : LTyR (model N) Γ l} {F : Assn (model N) Γ} {P : Assn (model N) (A :: Γ)}
  {u : RTm (model N) (A :: Γ) l .reg} {r : RTm (model N) (Addr :: Γ) l .reg}
local notation "E" => HeapTypicality.effects N

private theorem nb : (Fx.detNb.both (grade false)).le (grade false) :=
  ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, fun _ => ⟨trivial, trivial⟩⟩

theorem pick (d : Proven (.reg .tot L.wk r F.wk (grade false))) :
    Proven (.reg .tot L (.inhale Addr .emp r) F (grade false)) := by
  have a := Der.new (𝓔 := E) (ε := grade false) (.conseq d (fun _ _ k => k.1))
  have h : (Assn.emp (I := model N) (Γ := Addr :: Γ)).Avail :=
    fun _ w => ⟨Classical.choice (inferInstance : Nonempty N), emp, rfl, w, join_emp w⟩
  have t : (Assn.emp.star (F.wk (A := Addr))).Entails F.wk := by
    rintro _ w ⟨_, q, rfl, hq, j⟩
    rw [join_func (join_comm j) (join_emp q)]
    exact hq
  have b := Der.inhaleTotal (𝓔 := E) (ε := grade false) h (.conseq d t)
  have e := Der.newInhale r (fun x => ⟨x, rfl⟩) (.forgetReg a) (.forgetReg b)
  exact .eqEffectReg b e.symmReg (.subEffectReg (.forgetReg a) nb)

variable (g : Keys N Γ)

theorem inhale (d : Proven (.reg .tot (g.wk.lab false L.wk) r (g.wk.cut (Assn.emp.star F.wk)) (grade false))) :
    Proven (.reg .tot (g.lab false L) (.inhale Addr .emp r) (g.cut F) (grade false)) := by
  rw [under] at d
  exact pick (.conseq d (fun _ w k => ⟨⟨emp, w, rfl, k.1, join_comm (join_emp w)⟩, k.2⟩))

theorem paired {v : RTm (model N) (Addr :: A :: Γ) l .reg} {G : Assn (model N) (A :: Γ)}
    (d : Proven (.reg .tot (g.wk.wk.lab false L.wk.wk) v
      (g.wk.wk.cut ((Assn.emp.star F.wk.wk).and G.wk)) (grade false))) :
    Proven (.reg .tot (g.wk.lab false L.wk) (.inhale Addr .emp v) (g.wk.cut (F.wk.and G)) (grade false)) := by
  rw [under] at d
  exact pick (.conseq d (fun _ w k => ⟨⟨⟨emp, w, rfl, k.1.1, join_comm (join_emp w)⟩, k.1.2⟩, k.2⟩))

theorem generate (d : Proven (.reg .tot (g.wk.lab false L.wk) r (g.wk.cut (F.wk.and .fresh)) (grade false))) :
    Proven (.reg .tot (g.lab false L) (.new r) (g.cut F) (grade false)) := by
  rw [under] at d
  exact .subEffectReg (.new (𝓔 := E) (ε := grade false) (.conseq d (fun _ _ k => ⟨⟨k.1.1, k.2⟩, k.1.2⟩))) nb

theorem exhale (e : Tm sig .pure Γ A) (hd : ∀ γ, (P.fam γ).Determinate)
    (d : Proven (.reg .tot (g.wk.lab false L.wk) u (g.wk.cut (F.wk.and (Assn.eqTop e))) (grade false))) :
    Proven (.reg .tot (g.lab false L) (.exhale A P u) (g.cut ((P.subst e).star F)) (grade false)) := by
  rw [under] at d
  refine .conseq (.subEffectReg (.exhale (𝓔 := E) (ε := grade false) (F := g.cut F) e hd
    (.conseq d (fun _ _ k => ⟨⟨k.1.1, k.2⟩, k.1.2⟩))) nb) ?_
  rintro _ _ ⟨⟨p, q, hp, hq, j⟩, h⟩
  exact ⟨p, q, hp, ⟨hq, ((split _ j).mp h).2⟩, j⟩

end SSA.BasePreservation.AllocationKeys.Proofs.Keys
