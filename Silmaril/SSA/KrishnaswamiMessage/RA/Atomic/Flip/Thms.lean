module

public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Flip.Thms
public import Silmaril.SSA.KrishnaswamiMessage.RA.Atomic.Triple.Thms
import Silmaril.Proofs.SSA.KrishnaswamiMessage.RA.Atomic.Flip

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Flip.lean
   Revision a2ebf544f396e3308a97fe978015623e04822480. See docs/ssa/ssa-v2/krishnaswami-message.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

/-! ## The triples -/

variable {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml} {s : Finset 𝔸}

/-- `read(c)` beside a frame: the value read is the value of `c`. -/
theorem ptsTo_read {c : 𝔸} {v : Val 𝔸} {F : VAssn 𝔸 Fam Fml} (hF : F.Mono) (hc : c ∈ s) :
    Protocols.ATriple semR app s (vstar F (ptsTo Fam Fml c v)) (opA Fml (.inl SEOpD16.read) c) fun x V =>
      {p | x = v ∧ p ∈ vstar F (ptsTo Fam Fml c v) V} :=
  proof_ptsTo_read hF hc

end Atomic

end RAV

end SSA
