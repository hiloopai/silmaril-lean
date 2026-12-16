module

public import Silmaril.Proofs.SSA.BasePreservation.ProtectedNames.Actions

/-! The ghost witness is chosen by the typing, so bound it using the
actual input footprint before forgetting or consuming that footprint. -/

public section
namespace SSA.BasePreservation.ProtectedNames.Proofs.Fence
open Ref Nom SSA.Std SepAlg Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}
  {A B : sig.Ty} {nb : Bool} (g : Fence N Γ) {L : LTyR (model N) Γ l}
  {P : Assn (model N) (A :: Γ)} {F : Assn (model N) Γ}
  {r : RTm (model N) (A :: Γ) l .reg} (e : Tm sig .pure Γ A)

local notation "E" => HeapTypicality.effects N

private theorem consume (h : ∀ γ, g.allow γ → Extracts P (g.names γ) γ)
    (hf : ∀ γ, (P.fam γ).Functional) :
    (g.cut ((P.subst e).star F)).Entails ((P.subst e).star (g.remember F e)) := by
  rintro γ w ⟨⟨p, q, hp, hq, j⟩, hg, hw⟩
  obtain ⟨a, b⟩ := (join _ j).mp hw
  refine ⟨p, q, hp, ⟨hq, ⟨hg, h γ hg _ p ?_ a hp⟩, b⟩, j⟩
  exact fun _ k => hf γ (join_comm (join_emp p)) (join_comm (join_emp p)) k hp

theorem exhale (h : g.Good nb (.exhale A P r)) (hd : ∀ γ, (P.fam γ).Determinate)
    (d : Proven (.reg .tot (g.lift.lab nb L.wk) r (g.lift.cut (F.wk.and (Assn.eqTop e))) (grade nb))) :
    Proven (.reg .tot (g.lab nb L) (.exhale A P r) (g.cut ((P.subst e).star F)) (grade nb)) := by
  refine .conseq (.subEffectReg (.exhale (𝓔 := E) (ε := grade nb) e hd
    (.conseq (.narrowReg d (g.under nb L)) ?_)) (nonblocking (ε := .detNb) trivial))
    (g.consume e (fun γ k => (h γ k).1) (fun γ => (hd γ).functional))
  rintro ⟨γ, a⟩ w ⟨⟨hp, k, hs⟩, ha⟩
  change a = (model N).val e γ at ha
  subst a
  exact ⟨⟨hp, rfl⟩, k, hs⟩

theorem observe (h : g.Good nb (.observe A P r)) (hf : ∀ γ, (P.fam γ).Functional)
    (d : Proven (.reg .tot (g.lift.lab nb L.wk) r (g.lift.cut (((P.subst e).star F).wk.and (Assn.eqTop e)))
      (grade nb))) :
    Proven (.reg .tot (g.lab nb L) (.observe A P r) (g.cut ((P.subst e).star F)) (grade nb)) := by
  refine .conseq (.subEffectReg (.observe (𝓔 := E) (ε := grade nb) e hf
    (.conseq (.narrowReg d (g.under nb L)) ?_)) (nonblocking (ε := .one) trivial))
    (g.consume e (fun γ k => (h γ k).1) hf)
  rintro ⟨γ, a⟩ w ⟨⟨p, q, hp, ⟨hq, ⟨k, hv⟩, hs⟩, j⟩, ha⟩
  change a = (model N).val e γ at ha
  subst a
  exact ⟨⟨⟨p, q, hp, hq, j⟩, rfl⟩, ⟨k, hv⟩, (join _ j).mpr ⟨(h γ k).2.1 _ _ hv hp, hs⟩⟩

private theorem loss {u : RTm (model N) Γ l .reg} {ε : Fx}
    (h : ∀ γ, (F.sat γ).Nonempty → nb = false) (d : Proven (.reg .tot L u F ε)) :
    Proven (.reg .tot L u F (grade nb)) := by
  cases nb with
  | false => exact .subEffectReg d ⟨False.elim, False.elim, fun e => Bool.noConfusion e⟩
  | true =>
    exact .subEffectReg (.conseq .bot (fun γ w hw => Bool.noConfusion (h γ ⟨w, hw⟩))) (Fx.one_le _)

theorem inhale (h : g.Good nb (.inhale A P r)) (hv : P.Avail)
    (d : Proven (.reg .tot (g.lift.lab nb L.wk) r (g.lift.cut (P.star F.wk)) (grade nb))) :
    Proven (.reg .tot (g.lab nb L) (.inhale A P r) (g.cut F) (grade nb)) := by
  refine loss (fun γ ⟨_, hw⟩ => (h γ hw.2.1).1)
    (.inhaleTotal (𝓔 := E) (ε := grade nb) hv (.conseq (.narrowReg d (g.under nb L)) ?_))
  rintro ⟨γ, a⟩ w ⟨p, q, hp, ⟨hq, k, hs⟩, j⟩
  obtain ⟨ha, ht⟩ := (h γ k).2.1 _ _ hp
  exact ⟨⟨p, q, hp, hq, j⟩, ⟨k, ha⟩, (join _ j).mpr ⟨ht, hs⟩⟩

theorem refill {Q : Assn (model N) (B :: A :: Γ)} {u : RTm (model N) (B :: A :: Γ) l .reg}
    (h : g.Good nb (.exhale A P (.inhale B Q u))) (hd : ∀ γ, (P.fam γ).Determinate) (ha : Assn.Room P Q)
    (d : Proven (.reg .tot (g.lift.lift.lab nb L.wk.wk) u
      (g.lift.lift.cut ((Q.star F.wk.wk).and (Assn.eqTop e).wk)) (grade nb))) :
    Proven (.reg .tot (g.lab nb L) (.exhale A P (.inhale B Q u)) (g.cut ((P.subst e).star F)) (grade nb)) := by
  have k := Der.narrowReg (.narrowReg d (g.lift.under nb L.wk)) (g.under nb L).wk
  have cut := g.consume (F := F) e (fun γ z => (h γ z).1) (fun γ => (hd γ).functional)
  apply Der.conseq _ cut
  refine loss ?_ (.refillTotal (𝓔 := E) (ε := grade nb) e hd ha (.conseq k ?_))
  · rintro γ ⟨_, _, _, _, ⟨_, ⟨z, he⟩, _⟩, _⟩
    exact ((h γ z).2 _ he).1
  · rintro ⟨⟨γ, a⟩, b⟩ w ⟨⟨p, q, hp, ⟨hq, ⟨z, he⟩, hs⟩, j⟩, hv⟩
    change a = (model N).val e γ at hv
    subst a
    obtain ⟨hb, ht⟩ := ((h γ z).2 _ he).2.1 _ _ hp
    exact ⟨⟨⟨p, q, hp, hq, j⟩, rfl⟩, ⟨⟨z, he⟩, hb⟩, (join _ j).mpr ⟨ht, hs⟩⟩

theorem generate {Q : Assn (model N) (B :: Addr :: Γ)} {u : RTm (model N) (B :: Addr :: Γ) l .reg}
    (h : g.Good nb (.new (.inhale B Q u))) (ha : Assn.AvailNu Q)
    (d : Proven (.reg .tot (g.lift.lift.lab nb L.wk.wk) u
      (g.lift.lift.cut ((Q.star F.wk.wk).and (Assn.fresh (Γ := Γ) (A := Addr)).wk)) (grade nb))) :
    Proven (.reg .tot (g.lab nb L) (.new (.inhale B Q u)) (g.cut F) (grade nb)) := by
  have k := Der.narrowReg (.narrowReg d (g.lift.under nb L.wk)) (g.under nb L).wk
  refine loss ?_ (.newInhaleTotal (𝓔 := E) (ε := grade nb) ha (.conseq k ?_))
  · rintro γ ⟨_, _, z, _⟩
    obtain ⟨a, he⟩ := Infinite.exists_notMem_finset (g.names γ)
    have hs : Safe (g.names γ) a := by rwa [Safe, supp_name, Finset.disjoint_singleton_left]
    exact (h γ z a hs).1
  · rintro ⟨⟨γ, a⟩, b⟩ w ⟨⟨p, q, hp, ⟨hq, z, hs⟩, j⟩, hv⟩
    have he : Safe (g.names γ) a := hv.mono_right (g.sub _)
    obtain ⟨hb, ht⟩ := (h γ z a he).2.1 _ _ hp
    exact ⟨⟨⟨p, q, hp, hq, j⟩, hv⟩, ⟨⟨z, he⟩, hb⟩, (join _ j).mpr ⟨ht, hs⟩⟩

end SSA.BasePreservation.ProtectedNames.Proofs.Fence
