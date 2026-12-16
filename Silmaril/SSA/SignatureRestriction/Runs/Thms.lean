module

public import Silmaril.SSA.SignatureRestriction.Order.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeR.Thms
import Silmaril.Proofs.SSA.SignatureRestriction.Runs

/-! Local faults, joint deadlock and the order on runs. -/

public section

namespace SSA.SignatureRestriction

open Nom SepAlg Pool
open scoped ProdAlg

universe u

variable {𝔸 W F X : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 F] {S U : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (U.Arg k)] [∀ k, Nominal 𝔸 (U.Ret k)]
  {f : ActSig.Hom 𝔸 S U} (hf : f.RetBij)
  {M : Machine 𝔸 U W} {sem : F → Set (Part 𝔸 W F)}

variable {E : Pool.Env 𝔸 W F X} {D : Finset 𝔸} {σ δ : Cfg 𝔸 S W F X}
  {τ : Cfg 𝔸 U W F X} {q r : E.Q}
variable {c d : Tree (thrSigF 𝔸 F S).R X} {p : Part 𝔸 W F} {o : Option F}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W F)} {Sp : Finset 𝔸 → Set (Part 𝔸 W F)}

theorem thrFault_iff : ThrFault M sem D (Tree.relabel f hf c) p o ↔
    ThrFault (M.restrict f) sem D c p o :=
  Proofs.thrFault_iff hf

theorem localFault_iff : LFault M sem D (pool hf σ) ↔ LFault (M.restrict f) sem D σ :=
  Proofs.localFault_iff hf

theorem okAt_iff {t : 𝔸} :
    OkAt M sem Q Sp t D (pool hf σ) ↔ OkAt (M.restrict f) sem Q Sp t D σ :=
  Proofs.okAt_iff hf

/-- Deadlock of the entire system, including possible observer moves. -/
theorem stuckAt_iff : StuckAt M sem E D (pool hf σ) q r ↔ StuckAt (M.restrict f) sem E D σ q r :=
  Proofs.stuckAt_iff hf

variable [Nominal 𝔸 X]

theorem showsStuck_iff :
    ShowsStuckS M sem Sp D (Tree.relabel f hf c) (Tree.relabel f hf d) p ↔
      ShowsStuckS (M.restrict f) sem Sp D c d p :=
  Proofs.showsStuck_iff hf

theorem validRuns_iff : ValidRuns (M.restrict f) sem Q Sp D c p ↔
    Supports (↑D : Set 𝔸) c ∧ ValidRuns M sem Q Sp D (Tree.relabel f hf c) p :=
  Proofs.validRuns_iff hf

/-- The run order includes joint deadlock and does not assume coinductive safety. -/
theorem leR_iff : LeR (M.restrict f) sem Sp D c d p ↔
    Supports (↑D : Set 𝔸) c ∧ Supports (↑D : Set 𝔸) d ∧
    LeR M sem Sp D (Tree.relabel f hf c) (Tree.relabel f hf d) p :=
  Proofs.leR_iff hf

end SSA.SignatureRestriction
