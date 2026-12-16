module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Forward.Thms
public import Silmaril.SSA.KrishnaswamiB387.RA.CurStep.Thms
import Silmaril.Proofs.SSA.KrishnaswamiB387.RA.Forward

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Forward.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped ProdAlg

namespace RAV

open Pool

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {Fml : Type} [Nominal 𝔸 Fml] {X : Type}
  [Nominal 𝔸 X] {R : Over M Mem} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}

/-- **A step of the RA pool keeps the frame as a memory.**  A part of the memory over a part of
the part `g` of the environment is a part of the memory after the step: an action of a thread
is at a view that is current for the part of the thread, and the part of the environment is in
its frame; the other steps leave the memory as it is. -/
theorem RInv.step_sub {c c' : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸}
    (hI : RInv R sem t₀ g D c m σ) (hs : RPoolStep R.MR c m B c' m') {q : Mem} (hq : Sub q m)
    (hg : Sub (R.erase q) g.1) : Sub q m' :=
  RInv.proof_step_sub hI hs hq hg

end RAV

end SSA
