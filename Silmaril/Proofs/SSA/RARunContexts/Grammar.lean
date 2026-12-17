module

public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolAdequacyR.Thms
public import Silmaril.SSA.RunCong.Holed.Thms

/-! Relating Neel Krishnaswami's unrestricted bind to Silmaril's growing intermediate posts. -/

public section

namespace SSA.RARunContexts.Proofs

open Nom SepAlg Pool RunCong.Holed
open scoped ProdAlg
universe u

variable {A W F : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S H : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [∀ k, Nominal A (H.Arg k)] [∀ k, Nominal A (H.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {ty : HoleTy A W F H}
  {X : Type u} [Nominal A X] {Φ : Fill A S F H → Tree (thrSigF A F S).R X}
  {Q Q' : Finset A → Set (X × Part A W F)} {Sp Sp' : Finset A → Set (Part A W F)}
  {D : Finset A} {p : Part A W F}

/-- Reuse the independent program at any growing upper bound on its exits.
No growth of the hole posts or of the principal stop post is needed. -/
theorem toAuthor (prog : HoledRuns M sem ty Φ Q Sp D p) (hq : Q ≤ Q') (grow : Monotone Q') :
    V4b3f8f5b.SC.Pool.HoledRuns M sem ty Φ Q' Sp D p := by
  induction prog with
  | tree h => exact .tree (h.conseq hq (fun _ => subset_rfl))
  | hole hj hi ha hp post => exact .hole hj hi ha hp (fun K => (post K).trans (hq K))
  | bind m _ hk hs _ _ ih ih' =>
    exact .bind hk hs (ih le_rfl (fun _ _ h => m _ _ h))
      (fun K z p hd hz hp => ih' K z p hd hz hp hq grow)
  | fork prec pc j hk ha hs _ _ ih ih' =>
    exact .fork prec pc j hk ha hs
      (fun a hn c p hc hj => ih a hn c p hc hj le_rfl monotone_const)
      (fun a hn c p p' hc hj ht => ih' a hn c p p' hc hj ht hq grow)
  | loop mj hk hs _ ha hp ih =>
    refine .loop mj (fun _ _ h => grow h) hk hs ?_ ha hp
    intro K a p hd hx hm
    refine ih K a p hd hx hm ?_ ?_
    · rintro L ⟨x | y, p⟩ hy
      · exact hq L hy
      · exact hy
    · rintro L N h ⟨x | y, p⟩ hy
      · exact grow h hy
      · exact mj L N h hy
  | conseq _ h hs ih => exact .conseq (ih (fun K => (h K).trans (hq K)) grow) (fun _ => subset_rfl) hs

/-- At growing hole posts each author program admits the greatest growing
subpost of its exits. The stop post may be weakened to any growing upper bound. -/
theorem stable (w1 : NomSepAlg.W1 A W) (holes : ∀ k γ, Monotone (ty.post k γ))
    (prog : V4b3f8f5b.SC.Pool.HoledRuns M sem ty Φ Q Sp D p) (hs : Sp ≤ Sp') (grow : Monotone Sp') :
    HoledRuns M sem ty Φ (stablePost Q) Sp' D p := by
  induction prog generalizing Sp' with
  | tree hv => exact .tree ((hv.stablePost w1).conseq (fun _ => subset_rfl) hs)
  | hole hj hi ha hp post =>
    refine .hole hj hi ha hp ?_
    rintro K y ⟨q, hj, hq⟩ L extend
    exact post L ⟨q, hj, holes _ _ extend hq⟩
  | bind hk support _ _ ih ih' =>
    refine .bind ?_ (fun _ _ h => grow h) hk support (ih le_rfl monotone_const) ?_
    · exact fun _ _ hd _ h K hK => h K (hd.trans hK)
    · exact fun K z p hd hz hp => ih' K z p hd hz (hp K (Finset.Subset.refl K)) hs grow
  | fork prec pc j hk ha support _ _ ih ih' =>
    refine .fork prec pc j hk ha support ?_ (fun a hn c p p' hc hj ht => ih' a hn c p p' hc hj ht hs grow)
    intro a hn c p hc hj
    exact .conseq (ih a hn c p hc hj le_rfl monotone_const)
      (fun K _ h => h K (Finset.Subset.refl K)) (fun _ => subset_rfl)
  | loop mj _ hk support _ ha hp ih =>
    refine .conseq (.loop mj hk support ?_ ha hp) (fun _ => Set.Subset.rfl) hs
    intro K a p hd hx hm
    refine .conseq (ih K a p hd hx hm le_rfl monotone_const) ?_ (fun _ => subset_rfl)
    rintro L ⟨x | y, p⟩ hy
    · exact fun N h => hy N h
    · exact hy L (Finset.Subset.refl L)
  | conseq _ hq hsp ih =>
    exact .conseq (ih (fun K => (hsp K).trans (hs K)) grow)
      (fun _ _ h L hd => hq L (h L hd)) (fun _ => subset_rfl)

end SSA.RARunContexts.Proofs
