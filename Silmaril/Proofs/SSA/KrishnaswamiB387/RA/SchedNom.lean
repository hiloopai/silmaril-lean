module

public import Silmaril.SSA.KrishnaswamiB387.RA.SchedNom.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SchedNom.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

public section

namespace SSA

open Nom SepAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

namespace RAV

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {Mem : Type} [NomSepAlg 𝔸 Mem] {MR : Machine 𝔸 (S.withView 𝔸) Mem} {X : Type} [Nominal 𝔸 X]

theorem RPoolExits.proof_exitsN {c : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸} {x : X}
    (h : RPoolExits MR c m B x m') : ∃ n, RPoolExitsN MR n c m B x m' := by
  induction h with
  | done hx => exact ⟨0, .done hx⟩
  | step hs _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .step hs hn⟩

theorem RPoolExitsN.proof_smul (hE : MR.Equivariant) {n : ℕ} {c : St 𝔸 S X × Views 𝔸} {m m' : Mem}
    {B : Finset 𝔸} {x : X} (h : RPoolExitsN MR n c m B x m') (π : FinPerm 𝔸) :
    RPoolExitsN MR n (π • c) (π • m) (B.map π.toEmbedding) (π • x) (π • m') := by
  induction h with
  | done hx =>
    rw [Finset.map_empty]
    exact .done (St.done_smul.2 hx)
  | step hs _ ih =>
    rw [Finset.map_union]
    exact .step (hs.smul hE π) ih

end RAV

end SSA
