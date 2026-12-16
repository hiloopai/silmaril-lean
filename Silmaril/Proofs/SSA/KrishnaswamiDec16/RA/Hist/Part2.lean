module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Hist.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Hist.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom

namespace RAV

namespace Hist

variable {𝔸 : Type}

variable [DecidableEq 𝔸]

variable [Infinite 𝔸]

theorem proof_supp_one (t : ℕ) (ht : 0 < t) (e : Val 𝔸 × RA.View 𝔸) :
    supp (𝔸 := 𝔸) (one t ht e) = supp e := by
  refine Finset.Subset.antisymm (supp_map_subset (one t ht) (fun π e => (smul_one π t ht e).symm) e)
    ?_
  have := supp_last_subset (one t ht e)
  rwa [last_one] at this

end Hist

end RAV

end SSA
