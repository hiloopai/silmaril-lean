module

public import Silmaril.SSA.Krishnaswami.Seg.NamesWait.Part1.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Seg.NamesWait.Part2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/NamesWait.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe a u p l

namespace SSA.Seg

open Nom

variable {𝔸 : Type a} [DecidableEq 𝔸] [Infinite 𝔸]
  {P : Type p} [Nominal 𝔸 P] {L : Type l} [Nominal 𝔸 L]

variable {E : NEnv 𝔸 P L}

variable (E)

variable {E}

variable (E)

/-- Waiting twice is waiting. -/
theorem waitS_waitS : NSeg.bind (waitS.{a, u} E) (fun _ => waitS E) = waitS E :=
  proof_waitS_waitS E

/-- The segments beside an environment with names: the families over the positions that are
unchanged by waiting on each side.  They are a complete Elgot monad ((G1), (G2)); the admissible
Kleisli maps are those with a finite support. -/
noncomputable def segN (𝔸 : Type a) [DecidableEq 𝔸] [Infinite 𝔸] {P : Type p} [Nominal 𝔸 P]
    {L : Type l} [Nominal 𝔸 L] (E : NEnv 𝔸 P L) : ElgotMonad.{a, u, max a u p l} 𝔸 :=
  (nseg 𝔸 E.div).fix (waitS E) (waitS_waitS E)

end SSA.Seg
