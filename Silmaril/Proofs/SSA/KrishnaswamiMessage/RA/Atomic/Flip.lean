module

public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Flip.Thms
public import Silmaril.SSA.KrishnaswamiMessage.RA.Atomic.Triple.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Flip.lean
   Revision a2ebf544f396e3308a97fe978015623e04822480. See docs/ssa/ssa-v2/krishnaswami-message.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

variable {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml} {s : Finset 𝔸}

theorem proof_ptsTo_read {c : 𝔸} {v : Val 𝔸} {F : VAssn 𝔸 Fam Fml} (hF : F.Mono) (hc : c ∈ s) :
    Protocols.ATriple semR app s (vstar F (ptsTo Fam Fml c v)) (opA Fml (.inl SEOpD16.read) c) fun x V =>
      {p | x = v ∧ p ∈ vstar F (ptsTo Fam Fml c v) V} := by
  refine ((Protocols.ATriple.read hc).frame_left hF).conseq subset_rfl (fun _ => subset_rfl) ?_
  rintro x V p ⟨f, j, hj, hf, e, g, hjg, ⟨hx, rfl⟩, hg⟩
  have e' := join_func (join_comm (join_emp g)) hjg
  exact ⟨hx, f, j, hj, hf, by rw [← e']; exact hg⟩

end Atomic

end RAV

end SSA
