module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Hist.Part1.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.RA.Hist.Part2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Hist.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom

namespace RAV

namespace Hist

variable {𝔸 : Type}

variable [DecidableEq 𝔸]

variable [Infinite 𝔸]

/-- The names of a history with one entry are those of the entry. -/
theorem supp_one (t : ℕ) (ht : 0 < t) (e : Val 𝔸 × RA.View 𝔸) :
    supp (𝔸 := 𝔸) (one t ht e) = supp e :=
  proof_supp_one t ht e

end Hist

end RAV

end SSA
