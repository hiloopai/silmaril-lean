module

public import Silmaril.SSA.KrishnaswamiDec16.RA.SchedNom.Thms
public import Silmaril.SSA.KrishnaswamiB387.RA.Mem.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SchedNom.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

namespace RAV

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {Mem : Type} [NomSepAlg 𝔸 Mem] {MR : Machine 𝔸 (S.withView 𝔸) Mem} {X : Type} [Nominal 𝔸 X]

variable (MR) in
/-- A run of the RA pool that exits, with the number of its steps. -/
inductive RPoolExitsN : ℕ → St 𝔸 S X × Views 𝔸 → Mem → Finset 𝔸 → X → Mem → Prop
  | done {c : St 𝔸 S X × Views 𝔸} {m : Mem} {x : X} : c.1.Done x → RPoolExitsN 0 c m ∅ x m
  | step {n : ℕ} {c c' : St 𝔸 S X × Views 𝔸} {m m' m'' : Mem} {B B' : Finset 𝔸} {x : X} :
      RPoolStep MR c m B c' m' → RPoolExitsN n c' m' B' x m'' →
      RPoolExitsN (n + 1) c m (B ∪ B') x m''

end RAV

end SSA
