module

public import Silmaril.SSA.KrishnaswamiCAS.RA.Atomic.Triple.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Clauses.Thms
public import Silmaril.SSA.KrishnaswamiCAS.RA.Atomic.SafeLoop.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Triple.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

variable (semR : RSem 𝔸 (CMem 𝔸 Fam) Fml) (app : Fam → Val 𝔸 → Fml) {X : Type} [Nominal 𝔸 X]

/-- **A triple of the model.**  From each part of `A` at a view, with the names of `s` and of the
view known, the tree is RA-safe for `B` at `ret`.  It does not stop. -/
def Protocols.ATriple (s : Finset 𝔸) (A : VAssn 𝔸 Fam Fml) (c : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X)
    (B : X → VAssn 𝔸 Fam Fml) : Prop :=
  ∀ (D : Finset 𝔸) (V : RA.View 𝔸) (p : APart 𝔸 Fam Fml), s ⊆ D → supp (𝔸 := 𝔸) V ⊆ D →
    p ∈ A V → Protocols.ASafe semR app (retPost B) (fun _ => ∅) D V c p

end Atomic

end RAV

end SSA
