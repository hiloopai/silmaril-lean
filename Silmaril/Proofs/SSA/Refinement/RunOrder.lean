module

public import Silmaril.SSA.Refinement.OpenLock.Correspondence.Thms
public import Silmaril.SSA.Refinement.StopTransfer.Thms

/-! Match the two endpoint tests, then transfer the required run triple. -/

public section

namespace SSA.Refinement.RunOrder.Proofs

open Nom Pool

universe u

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Sp : Finset A → Set (Part A W F)} {D : Finset A} {p : Part A W F}
  {c d : Tree (thrSigF A F S).R X} {P Q : Finset A → Set (X × Part A W F)}

theorem domain (hc : Pool.ValidRuns M sem P Sp D c p) : NoFault.Domain M sem Sp D c p := by
  have h := RunValidity.Bridge.to_event hc
  refine ⟨h.supports, ?_⟩
  exact fun E _ K q t tbl tok hd start stop fit z run =>
    (h.prefixes E K q t tbl tok hd start stop fit z run).1

theorem on_valid (hc : Pool.ValidRuns M sem P Sp D c p) (hd : Pool.ValidRuns M sem Q Sp D d p) :
    (ShowsLeS M sem Sp D c d p ∧ ShowsStuckS M sem Sp D c d p) ↔ NoFault.LeS M sem Sp D c d p :=
  ⟨fun h => OpenLock.Correspondence.on_iff.mpr ⟨domain hc, domain hd, h⟩,
   fun h => (OpenLock.Correspondence.on_iff.mp h).2.2⟩

theorem fixed {R : Set (X × Part A W F)} {T : Set (Part A W F)}
    (hd : Pool.ValidRuns M sem (fun _ => R) (fun _ => T) D d p) :
    (Pool.ValidRuns M sem (fun _ => R) (fun _ => T) D c p ∧
      ShowsLeS M sem (fun _ => T) D c d p ∧ ShowsStuckS M sem (fun _ => T) D c d p) ↔
      NoFault.LeS M sem (fun _ => T) D c d p := by
  refine ⟨fun h => (on_valid h.1 hd).mp h.2, fun h => ?_⟩
  have hc := StopTransfer.fixed_down h hd
  exact ⟨hc, (on_valid hc hd).mpr h⟩

theorem indexed (hw : NomSepAlg.W1 A W) (hp : Outbox.Independent D P)
    (hd : Pool.ValidRuns M sem P Sp D d p) :
    (Pool.ValidRuns M sem P Sp D c p ∧ ShowsLeS M sem Sp D c d p ∧ ShowsStuckS M sem Sp D c d p) ↔
      NoFault.LeS M sem Sp D c d p ∧ NoFault.Stops M sem Sp D c p := by
  constructor
  · rintro ⟨hc, obs⟩
    have h := (on_valid hc hd).mp obs
    exact ⟨h, (RunValidity.Bridge.down_iff_stops hw h hp hd).mp hc⟩
  · rintro ⟨h, stops⟩
    have hc := (RunValidity.Bridge.down_iff_stops hw h hp hd).mpr stops
    exact ⟨hc, (on_valid hc hd).mpr h⟩

end SSA.Refinement.RunOrder.Proofs
