module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqPoolBridgeFin.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.EqPoolBridgeFin

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolBridgeFin.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

/-- **(P7) for the finite runs holds.** -/
theorem poolBridgeTFinRev (T : ThrModel I) (hL : ∀ a, I.mach.LocalAct a)
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) :
    PoolBridgeTFinRev T :=
  proof_poolBridgeTFinRev T hL hE hI hW1

/-- **(P7), from the infinite runs.** -/
theorem PoolBridgeTRev.of_inf (hL : ∀ a, I.mach.LocalAct a) (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) (h : PoolBridgeTInfRev T) : PoolBridgeTRev T :=
  fun ht =>
    ht.equivS_of_inf hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) T.sem_smul monotone_const monotone_const (h ht) (h ht.symm)

/-- **(P7) for trees of a bounded depth of thread nodes holds**, in the four clauses. -/
theorem poolBridgeT_of_depthRev (T : ThrModel I) (hL : ∀ a, I.mach.LocalAct a)
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) {X : Type}
    [Nominal 𝔸 X] {D : Finset 𝔸} {c c' : T.Tr X} {p : Part 𝔸 W T.Fml} {k : ℕ}
    (hc : Tree.trunc k c = c) (hc' : Tree.trunc k c' = c')
    (h : I.Mt.TEqRev T.sem (fun _ => Set.univ) (fun _ => ∅) D c c' p) :
    Pool.EquivRev I.Mt T.sem D c c' p :=
  h.equivS_of_depth hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
    (Model.mt_noInvent hI hW1) T.sem_smul monotone_const monotone_const hc hc'

theorem PoolBridgeTRev.fin (h : PoolBridgeTRev T) : PoolBridgeTFinRev T :=
  fun ht => ⟨(h ht).1.shows.finRev, (h ht).2.shows.finRev⟩

theorem PoolBridgeTRev.inf (h : PoolBridgeTRev T) : PoolBridgeTInfRev T :=
  fun ht => (h ht).1.shows.inf

end Ref

end SSA
