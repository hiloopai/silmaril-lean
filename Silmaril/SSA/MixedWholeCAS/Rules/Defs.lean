module

public import Silmaril.SSA.MixedWholeCAS.Runs.Thms
public import Silmaril.SSA.KrishnaswamiStageClauses.RA.Atomic.StageSafety.Thms

/-!
# A specification family for whole-token CAS

This is an independent instance of Neel Krishnaswami's operation interface.
No change to his terms, effects, typing rules or machines is needed.
-/

@[expose] public section

namespace SSA.MixedWholeCAS

open Nom SepAlg RAV RAV.Atomic Designated.RAV.Atomic
open scoped ProdAlg

variable {A F : Type} [DecidableEq A] [Infinite A] [Nominal A F]
  {N : sig.ThrDes} (T : Designated.Ref.ThrModel (interp A F) N) (app : F → Val A → T.Fml)
  (he : ∀ (π : FinPerm A) (q : F) (v : Val A), app (π • q) (π • v) = π • app q v)

/-- The sole change to the CAS specification is the rational share in its annotation. -/
noncomputable def wholeSpec : Designated.Ref.OpSpec T (.inr Op.cas : sig.EOp) :=
  { casSpec T app he with side := fun a => a.q = 1, side_smul := fun _ _ h => h }

/-- All other specifications, including fractional exchange, are unchanged. -/
noncomputable def specs : Specified.Ref.OpSpecs T where
  sp
    | .inr .cas => wholeSpec T app he
    | k => (aSpecs T app he).sp k
  fresh := (aSpecs T app he).fresh

/-- Interpret a stage derivation using the strengthened local CAS clause. -/
noncomputable def relation : Designated.Ref.SafeRel T :=
  Designated.Ref.xPart (erasure A F) (machWC A F) T
    (Silmaril.SSA.MixedSafety.ghostFamily (SSA.Ref.TyDen (Std.base A)) (StW A F)
      (clauses ((erasure A F).semUp T.sem) app))

end SSA.MixedWholeCAS
