module

public import Silmaril.SSA.ParallelAudit.Select.Thms
public import Silmaril.SSA.ParallelAudit.Witness.Thms
public import Silmaril.SSA.Krishnaswami.Par.GhostAlong.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeCut.Thms
import Silmaril.Proofs.SSA.ParallelAudit.Observe

/-! **Neel Krishnaswami**, *ssa-v2*, `notes/lab-assertions-threads.md` §10.5.
New Silmaril proofs for the observable cases using his functional ghost action.
See NOTICES/KrishnaswamiSSA for provenance. -/

public section

universe u

namespace SSA

open Nom SepAlg Machine
open scoped Pointwise ProdAlg

variable {𝔸 W Fml : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Srt : Type u} {El : Srt → Type u} [∀ t, Nominal 𝔸 (El t)] {t : Srt}

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- A heap can contain parts witnessing at most one reply exactly when the
fibers remain disjoint after extending each by arbitrary frames. -/
theorem Fam.functional_iff_disjoint_frames {X : Type u} [Nominal 𝔸 X] (F : Fam 𝔸 X W) :
    F.Functional ↔ ∀ a b, a ≠ b → Disjoint (star (F.sat a) Set.univ) (star (F.sat b) Set.univ) :=
  Pool.ParallelProofs.functional_iff_disjoint_frames F

namespace Pool

variable {F : Fam 𝔸 (El t) W} {D : Finset 𝔸} {p : Part 𝔸 W Fml} {a : El t}

/-- The pinned ghost observation selects the unique owned witness in
every frame. It preserves the entire part including tokens, introduces
no unknown witness names, and is invisible to open pool tests. -/
theorem observe_selects (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (q : Part 𝔸 W Fml), q ∈ sem φ → π • q ∈ sem (π • φ))
    (hf : F.Functional) (hF : supp F ⊆ D) (hp : supp p ⊆ D) (ha : p.1 ∈ star (F.sat a) Set.univ) :
    supp a ⊆ D ∧
      (M.withGhostT El).SafeD sem (fun _ => {(a, p)}) (fun _ => ∅) D (Tree.thrF (observeT S t F)) p ∧
      Equiv (M.withGhostT El) sem D (Tree.thrF (observeT S t F)) (Tree.ret a) p :=
  ParallelProofs.observe_selects hW hE hI hsem hf hF hp ha

end Pool

end SSA
