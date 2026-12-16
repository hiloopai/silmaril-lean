module

public import Silmaril.SSA.Krishnaswami.Par.Interleave.Thms

/-! A test of scheduler effects for **Neel Krishnaswami**'s *ssa-v2*
(two-thread note §10.1 and thread note §9.4). -/

@[expose] public section

universe u

namespace SSA.Machine

open Nom SepAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} (s : M.Sched)

/-- Both replies to the binary choice start another round. -/
noncomputable def Sched.repeatChoice : Tree S.R 𝔸 :=
  Tree.dagger (fun _ : S.Ret s.ch.kind => Tree.node s.ch (fun _ => Tree.ret (Sum.inr s.l))) s.l

end SSA.Machine
