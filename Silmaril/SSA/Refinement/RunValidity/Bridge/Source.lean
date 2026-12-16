module

public import Silmaril.SSA.Refinement.RunValidity.Bridge.Names
public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValidSafe.Thms
public import Silmaril.SSA.Refinement.LocalOutcomes.Compatibility.Thms
import Silmaril.Proofs.SSA.Refinement.RunValidity.Bridge.Source

/-! Silmaril proofs for Neel Krishnaswami's *ssa-v2*, decision 67.
See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Refinement.RunValidity.Bridge

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

variable {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Pool.Env A W F X}
  {Sp : Finset A → Set (Part A W F)} {s D : Finset A} {q q' : E.Q} {t i : A}
  {T : Tbl A W F} {o a : Option F} {p r : Part A W F} {x : X}
  {c c' : Tree (thrSigF A F S).R X} {Post : Finset A → Set (X × Part A W F)}

/-- The earlier all-larger-knowledge bound implies the official live-node test. -/
theorem of_outbox (h : Outbox.Valid M sem Post Sp s c p) :
    Pool.ValidRuns M sem Post Sp s c p :=
  Proofs.of_outbox h

/-- The live test implies the historical test *without* any world law
or monotonicity. Replay to the live node with the knowledge of the
suffix in a different, still admissible environment. -/
theorem to_event (h : Pool.ValidRuns M sem Post Sp s c p) :
    RunValidity.ValidRuns M sem Post Sp s c p :=
  Proofs.to_event h

/-- The live test suffices for the stronger stop bound at growing posts. -/
theorem monotone_iff_outbox (hm : Monotone Sp) :
    Pool.ValidRuns M sem Post Sp s c p ↔ Outbox.Valid M sem Post Sp s c p :=
  ⟨Proofs.to_outbox hm, of_outbox⟩

/-- Under W1 all three tests coincide for arbitrary indexed posts. -/
theorem source_iff_event (hw : NomSepAlg.W1 A W) :
    Pool.ValidRuns M sem Post Sp s c p ↔ RunValidity.ValidRuns M sem Post Sp s c p :=
  ⟨to_event, fun h => of_outbox ((event_iff_outbox hw).mp h)⟩

theorem source_iff_outbox (hw : NomSepAlg.W1 A W) :
    Pool.ValidRuns M sem Post Sp s c p ↔ Outbox.Valid M sem Post Sp s c p :=
  (source_iff_event hw).trans (event_iff_outbox hw)

/-- The calculus uses this equivalence, with empty principal stop post.
No W1, monotonicity or equivariance hypothesis is needed. -/
theorem fixed_iff {Q : Set (Part A W F)} :
    Pool.ValidRuns M sem Post (fun _ => Q) s c p ↔
      RunValidity.ValidRuns M sem Post (fun _ => Q) s c p :=
  ⟨to_event, fun h => of_outbox (fixed_stop_iff.mp h)⟩

/-- Use Krishnaswami's H2 proof for the historical test. -/
theorem safety_to_event (hp : Monotone Post) (hs : Monotone Sp)
    (h : M.SafeDRev sem Post Sp s c p) : RunValidity.ValidRuns M sem Post Sp s c p :=
  to_event (Machine.SafeDRev.validRuns (fun _ _ hd => hp hd) (fun _ _ hd => hs hd) h)

end SSA.Refinement.RunValidity.Bridge
