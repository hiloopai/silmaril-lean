module

public import Silmaril.SSA.Krishnaswami.Thread.Sig.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.Sig

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Sig.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

theorem pickSet_equivariant (π : FinPerm 𝔸) (E : ThrSet 𝔸) (w : W) :
    (π • ·) '' pickSet E w = pickSet (π • E) (π • w) :=
  proof_pickSet_equivariant π E w

theorem withSched_equivariant {M : Machine 𝔸 S W} (h : M.Equivariant) :
    M.withSched.Equivariant :=
  proof_withSched_equivariant h

end Machine

/-- The id of a thread of a set is a name of the set. -/
theorem ThrSet.mem_supp {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {E : ThrSet 𝔸} {a : 𝔸}
    (h : Sum.inl a ∈ E.set) : a ∈ supp (𝔸 := 𝔸) E :=
  ThrSet.proof_mem_supp h

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

/-- The machine with the actions of a scheduler invents no name, if the machine does not. -/
theorem withSched_noInvent {M : Machine 𝔸 S W} (h : M.NoInvent) : M.withSched.NoInvent :=
  proof_withSched_noInvent h

end Machine

end SSA
