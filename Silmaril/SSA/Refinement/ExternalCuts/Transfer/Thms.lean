module

public import Silmaril.SSA.Refinement.ExternalCuts.Transfer.Defs
public import Silmaril.SSA.Refinement.NoFault.Rigidity.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitNb.Thms
public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuckLaw.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeR.Thms

import Silmaril.Proofs.SSA.Refinement.ExternalCuts.Transfer

/-!
# From nonblocking segments to runs and external cuts

New consequences of Neel Krishnaswami's segment invariant, thread progress
and run order. I0 excludes empty successful sets of *base* outcomes.
-/

public section

universe u

namespace SSA.ExternalCuts

open Nom Pool SepAlg
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {s : Finset 𝔸} {c d : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- Nowhere jointly stuck is downward closed under the fifth clause alone. -/
theorem neverStuck_of_shows (h : ShowsStuckS M sem Sp s c d p) (hn : NeverStuck M sem Sp s d p) :
    NeverStuck M sem Sp s c p :=
  Proofs.neverStuck_of_shows h hn

/-- A joint wait can be observed by halting a named observer. -/
theorem jointWait_not_neverStuck {a : (thrSigF 𝔸 Fml S).Act}
    (h : JointWaitTest M sem Sp s c p a) : ¬ NeverStuck M sem Sp s c p :=
  Proofs.jointWait_not_neverStuck h

/-- A sufficient test for transferring the external `nb` requirement.
No equality of individual executions is assumed. -/
theorem generators_of_exposes (h : ShowsStuckS M sem Sp s c d p)
    (hn : NeverStuck M sem Sp s d p) (hx : ExposesWaits M sem Sp s c p) :
    Generators M sem Sp s .nb c p :=
  Proofs.generators_of_exposes h hn hx

/-- A lone acquire at a half share admits the joint test, independently
of its continuation. This is the stationary-holder experiment of (N1). -/
theorem jointWait_half_acquire {R : Fml} (hR : Precise sem R) (ℓ : 𝔸)
    (s : Finset 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) :
    JointWaitTest M sem (fun _ => ∅) s (acquireN ℓ c)
      (cell W ℓ (halfCell false R)) ⟨.inr .acquire, ℓ⟩ :=
  Proofs.jointWait_half_acquire hR ℓ s c

variable [∀ k, Nominal 𝔸 (S.Arg k)]

/-- Ordinary `nb`-safety implies the external check, without I0. -/
theorem generators_of_piSafe (hs : M.SafeDRev sem (fun _ => Set.univ) Sp s c p)
    (hπ : NbRel M sem Q Sp s c p) : Generators M sem Sp s .nb c p :=
  Proofs.generators_of_piSafe hs hπ

/-- Under I0, ordinary `nb`-safety excludes **every** joint deadlock.
Another successful or divergent run to the same observer state is immaterial. -/
theorem neverStuck_of_piSafe (h0 : ∀ a w, M.step a w ≠ some ∅)
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp s c p)
    (hπ : NbRel M sem Q Sp s c p) : NeverStuck M sem Sp s c p :=
  Proofs.neverStuck_of_piSafe h0 hs hπ

/-- For a run-valid upper tree, external `nb` cuts rule out joint deadlock
provided fully waiting pools have an external waiter. -/
theorem neverStuck_of_visible (hv : ValidRuns M sem Q Sp s c p)
    (hw : VisibleWaits M sem Sp s c p) (hg : Generators M sem Sp s .nb c p) :
    NeverStuck M sem Sp s c p :=
  Proofs.neverStuck_of_visible hv hw hg

/-- Transfer from external cuts to external cuts under one-way run
refinement. Visibility is needed on the upper side and exposure on the lower. -/
theorem generators_of_leR (h : LeR M sem Sp s c d p)
    (hx : ExposesWaits M sem Sp s c p) (hw : VisibleWaits M sem Sp s d p)
    (hg : Generators M sem Sp s .nb d p) : Generators M sem Sp s .nb c p :=
  Proofs.generators_of_leR h hx hw hg

end SSA.ExternalCuts
