module

public import Silmaril.SSA.Refinement.RunValidity.Bridge.Source
public import Silmaril.SSA.Refinement.NoFault.Posts.Thms
public import Silmaril.SSA.Refinement.RunValidity.ReadOnly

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

/-- H3 on the released order. Fixed exit, growing stop predicate. -/
theorem fixed_down {P : Set (X × Part A W F)} (hle : LeSRev M sem Sp s c c' p)
    (hm : Monotone Sp) (hv : Pool.ValidRuns M sem (fun _ => P) Sp s c' p) :
    Pool.ValidRuns M sem (fun _ => P) Sp s c p :=
  of_outbox (Outbox.valid_constant hle hm ((monotone_iff_outbox hm).mp hv))

/-- H3 for posts insensitive to extra known names. -/
theorem independent_down (hw : NomSepAlg.W1 A W) (hle : LeSRev M sem Sp s c c' p)
    (hm : Monotone Sp) (hi : Outbox.Independent s Post) (hv : Pool.ValidRuns M sem Post Sp s c' p) :
    Pool.ValidRuns M sem Post Sp s c p :=
  of_outbox (Outbox.valid_down hw hle hm hi ((source_iff_outbox hw).mp hv))

/-- No-fault order, any family of observations. With W1 the only
remaining lower obligation is the stop bound, even for nonmonotone Sp. -/
theorem down_iff_stops {tests : Set (Observations.Test A S W F X)}
    (hw : NomSepAlg.W1 A W) (hle : NoFault.Order M sem tests Sp s c c' p)
    (hi : Outbox.Independent s Post) (hv : Pool.ValidRuns M sem Post Sp s c' p) :
    Pool.ValidRuns M sem Post Sp s c p ↔ NoFault.Stops M sem Sp s c p :=
  (source_iff_outbox hw).trans
    (NoFault.Order.valid_iff_stops hw hle hi ((source_iff_outbox hw).mp hv))

/-- The same characterization without W1 for fixed exits and a growing stop post. -/
theorem fixed_down_iff_stops {tests : Set (Observations.Test A S W F X)}
    {P : Set (X × Part A W F)} (hle : NoFault.Order M sem tests Sp s c c' p)
    (hm : Monotone Sp) (hv : Pool.ValidRuns M sem (fun _ => P) Sp s c' p) :
    Pool.ValidRuns M sem (fun _ => P) Sp s c p ↔ NoFault.Stops M sem Sp s c p :=
  (monotone_iff_outbox hm).trans
    (NoFault.Order.constant_iff_stops hle ((monotone_iff_outbox hm).mp hv))

/-- Read-only preserves the part at every return of a live-post triple
with a fixed stop predicate, including calculus triples. -/
theorem ro_inv {Q : Set (Part A W F)} (hv : Pool.ValidRuns M sem Post (fun _ => Q) s c p)
    (hro : RoU M sem (fun _ => Q) s c p) :
    Pool.ValidRuns M sem (fun K => {y | y ∈ Post K ∧ y.2 = p}) (fun _ => Q) s c p :=
  fixed_iff.mpr ((to_event hv).ro_inv hro monotone_const)

end SSA.Refinement.RunValidity.Bridge
