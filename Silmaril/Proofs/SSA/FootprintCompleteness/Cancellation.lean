module

public import Silmaril.SSA.LocalOutcomes.Framing.Thms

/- New proofs for Neel Krishnaswami’s ssa-v2, lab-assertions.md §6.4 (C2).
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.FootprintCompleteness

open Nom SepAlg Machine LocalOutcomes

universe u

variable {N : Type*} [DecidableEq N] [Infinite N] {S : ActSig.{u}} {W X : Type u}
  [∀ k, Nominal N (S.Arg k)] [∀ k, Nominal N (S.Ret k)] [NomSepAlg N W] [Nominal N X]
  {M : Machine N S W} {c d : Tree S.R X} {p g k w v : W}

private theorem transfer_exits (hW : NomSepAlg.W1 N W)
    (hc : LocalAt M c p) (hd : LocalAt M d p) (hw : Join p g w) (hv : Join p k v)
    (h : ∀ o, M.ExitsTo c w o → M.ExitsTo d w o) {o : Res N (X × W)} (he : M.ExitsTo c v o) :
    M.ExitsTo d v o := by
  obtain ⟨B, x, p', v', w', rfl, hf, jv, jw, hex⟩ := hc.exits hv hw he
  rw [Finset.union_comm] at hf
  obtain ⟨q, u, hq, hu, hret⟩ := move hW hd hw hv (h _ hex) hf
  rw [join_cancel hq jw] at hu
  rwa [join_func hu jv] at hret

/-- For two local computations, equality at any one compatible extension
is equivalent to equality at any other. This includes the empty frame,
empty exit sets and possible divergence. -/
theorem Proofs.frame_iff (hW : NomSepAlg.W1 N W)
    (hc : LocalAt M c p) (hd : LocalAt M d p) (hw : Join p g w) (hv : Join p k v) :
    M.out c w = M.out d w ↔ M.out c v = M.out d v := by
  have go : ∀ {g k w v}, Join p g w → Join p k v → M.out c w = M.out d w → M.out c v = M.out d v := by
    intro g k w v hw hv eq
    obtain ⟨hex, hdiv⟩ := (out_eq_iff.mp eq).2 (hc.safe hw)
    refine out_eq_iff.mpr ⟨iff_of_false (hc.safe hv) (hd.safe hv), fun _ => ⟨?_, ?_⟩⟩
    · exact fun _ => ⟨transfer_exits hW hc hd hw hv (fun o => (hex o).mp),
        transfer_exits hW hd hc hw hv (fun o => (hex o).mpr)⟩
    · exact ⟨fun t => hd.div hw hv (hdiv.mp (hc.div hv hw t)),
        fun t => hc.div hw hv (hdiv.mpr (hd.div hv hw t))⟩
  exact ⟨go hw hv, go hv hw⟩

end SSA.FootprintCompleteness
