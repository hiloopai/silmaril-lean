module

public import Silmaril.SSA.HoareTransport.FairFrontend
public import Silmaril.SSA.HoareTransport.Locks
public import Silmaril.SSA.TypedHoare.Open.Thms

/-! # Frame rules and weakest preconditions for Neel Krishnaswami's SSA under fair scheduling -/

public section

namespace Silmaril.SSA.HoareTransport.FairFrontend

open _root_.SSA _root_.SSA.Nom _root_.SSA.Ref
open Logic.Hoare.Typed Logic.Hoare.Transport TypedHoare

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {W : Type} [NomSepAlg A W]
  {I : Ref.Model A S W} {T : ThrModel I} (F : Frontend (Concurrent.Region T))
  (m : FairPools.Mode)
  (he : I.mach.Equivariant)

variable {i : F.program.Input} {o : F.program.Output}
  {p : Set (I.env (F.context i) × W)} {r : F.program.Code i o}
  {q : I.env (F.context i) → Set (I.lab (F.exits o) × W)}

open _root_.SSA.SepAlg
open scoped Pointwise ProdAlg

section Validity

include he

theorem partial_unrestricted :
    PartialCorrectness (logic F m) p r q ↔ PartialCorrectness (Concurrent.logic F) p r q :=
  (partial_iff F m).trans ((forall_congr' fun _ =>
    (fair_partial_iff (I.mt_equivariant he)).trans (unrestricted_partial (I.mt_equivariant he))).trans
    (Concurrent.partial_iff F).symm)

/-- To recover unrestricted total correctness, rule out raw divergence at
every admitted input and frame. The fair proof already excludes deadlock. -/
theorem total_unrestricted_iff (ht : TotalCorrectness (logic F m) p r q) :
    TotalCorrectness (Concurrent.logic F) p r q ↔
      ∀ γ h, (γ, h) ∈ p → ∀ g w, Join h g w → ¬ I.Mt.PoolDiverges (start F r γ) w :=
  (Concurrent.total_iff F).trans (forall_congr' fun γ =>
    (unrestricted_total (I.mt_equivariant he)).symm.trans
      (unrestricted_total_iff_of_fair (I.mt_equivariant he) ((total_iff F m).mp ht γ)))

/-- Restricting to fair schedules leaves the liberal transformer unchanged. -/
theorem wlp_eq : wlp (logic F m) r q = wlp (Concurrent.logic F) r q :=
  Set.Subset.antisymm (partial_iff_le_wlp.mp ((partial_unrestricted F m he).mp wlp_valid))
    ((restrict F m he).wlp_le r q)

/-- Stronger fairness can make a total specification easier to meet. -/
theorem wp_chain :
    wp (Concurrent.logic F) r q ≤ wp (logic F .weak) r q ∧
      wp (logic F .weak) r q ≤ wp (logic F .strong) r q :=
  ⟨(restrict F .weak he).wp_le r q, (strengthen F).wp_le r q⟩

end Validity

section Frame

variable {G : I.env (F.context i) → Set W}

/-- Regroup the added owned part with the outside frame. The scheduler
starts at the same whole state, so the progress test is unchanged. -/
theorem must_frame (h : (logic F m).must p r) :
    (logic F m).must (pre (fun γ => star (slice p γ) (G γ))) r := by
  rintro ⟨γ, a⟩ ⟨k, f, hp, _, hk⟩ g w ha
  obtain ⟨fg, _, hj⟩ := join_assoc hk ha
  exact h (γ, k) hp fg w hj

variable {sQ sG : I.env (F.context i) → Finset A}
  (hq : ∀ γ, Supports (↑(sQ γ) : Set A) (q γ)) (hg : ∀ γ, Supports (↑(sG γ) : Set A) (G γ))

include he hq hg

theorem partial_frame (h : PartialCorrectness (logic F m) p r q) :
    PartialCorrectness (logic F m) (pre (fun γ => star (slice p γ) (G γ))) r
      (fun γ => starPost (q γ) (G γ)) :=
  (restrict F m he).mapPartial (Concurrent.partial_frame F hq hg ((partial_unrestricted F m he).mp h))

/-- Frame a fair total judgment without assuming unrestricted termination. -/
theorem total_frame (h : TotalCorrectness (logic F m) p r q) :
    TotalCorrectness (logic F m) (pre (fun γ => star (slice p γ) (G γ))) r
      (fun γ => starPost (q γ) (G γ)) :=
  ⟨partial_frame F m he hq hg h.1, must_frame F m h.2⟩

end Frame

variable [Nonempty T.Fml] (hw : NomSepAlg.W1 A W)
  (t : F.program.Code i o) (L : LTyR T.parts (F.context i) (F.exits o))

include he hw

/-- Open thread safety is sufficient under either fair scheduler. -/
theorem close_wlp :
    Concurrent.entry (Open.wlp (F.lower t) L) ≤ wlp (logic F m) t (Concurrent.exit L) :=
  (Open.close_wlp F he hw t L).trans ((restrict F m he).wlp_le t _)

/-- The root must discharge its obligations before the source total
judgment entails a whole-pool guarantee. Fairness does not replace discharge. -/
theorem close_wp (hd : Concurrent.Discharged L) :
    Concurrent.entry (Open.wp (F.lower t) L) ≤ wp (logic F m) t (Concurrent.exit L) :=
  (Open.close_wp F he hw t L hd).trans ((restrict F m he).wp_le t _)

end Silmaril.SSA.HoareTransport.FairFrontend
