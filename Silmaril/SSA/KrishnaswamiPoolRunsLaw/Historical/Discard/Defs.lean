module

public import Silmaril.SSA.KrishnaswamiPoolRunsLaw.Conc.EqPoolRunsLaw.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolRunsLaw.lean
   Revision 3e4adae77e3afa317270ccc6437a6a327a5cf402.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-pool-runs-law.md. -/

@[expose] public section

namespace SSA.Designated.Ref

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

/-- **The goals for the laws by the effect `ro`, on trees, with `ro` on the order**: the three
theorems `Pool.EquivR.discard_ro_runs`, `duplicate_ro_runs`, `commute_ro_runs` at no part to stop
with, where the tree that is left out, doubled or moved has `RoR` at the part, for `RoSeg` of its
first segment at the state of the part.  For `discard` the first segment of the tree does not
diverge. -/
structure _root_.SSA.V3e4adae.Ref.PoolRoLawsTrees (T : ThrModel I.toInterpretation 𝒩) : Prop where
  /-- `discard` -/
  discard : ∀ {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    {c : T.Tr X} {r : T.Tr Y}, supp p ⊆ D → Supports (↑D : Set 𝔸) c →
    Pool.RoR I.Mt T.sem D c p → ¬ I.Mt.Diverges (Tree.cut c) p.1 →
    Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c fun _ => r) p →
    Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D r p →
    Pool.EquivRet I.Mt T.sem D (Tree.bind c fun _ => r) r p
  /-- `duplicate` -/
  duplicate : ∀ {X Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z] {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    {c : T.Tr X} {r : X → X → T.Tr Z}, supp p ⊆ D → Supports (↑D : Set 𝔸) c →
    FunSupports (↑D : Set 𝔸) (fun z : X × X => r z.1 z.2) → Pool.RoR I.Mt T.sem D c p →
    Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind c fun x => Tree.bind c fun y => r x y) p →
    Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c fun x => r x x) p →
    Pool.EquivRet I.Mt T.sem D (Tree.bind c fun x => Tree.bind c fun y => r x y)
      (Tree.bind c fun x => r x x) p
  /-- `commute-ro` -/
  commuteRo : ∀ {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z] {D : Finset 𝔸}
    {p : Part 𝔸 W T.Fml} {c₁ : T.Tr X} {c₂ : T.Tr Y} {r : X → Y → T.Tr Z}, supp p ⊆ D →
    Supports (↑D : Set 𝔸) c₁ → Supports (↑D : Set 𝔸) c₂ →
    FunSupports (↑D : Set 𝔸) (fun z : X × Y => r z.1 z.2) → Pool.RoR I.Mt T.sem D c₁ p →
    Pool.RoR I.Mt T.sem D c₂ p →
    Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind c₁ fun x => Tree.bind c₂ fun y => r x y) p →
    Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind c₂ fun y => Tree.bind c₁ fun x => r x y) p →
    Pool.EquivRet I.Mt T.sem D (Tree.bind c₁ fun x => Tree.bind c₂ fun y => r x y)
      (Tree.bind c₂ fun y => Tree.bind c₁ fun x => r x y) p

end SSA.Designated.Ref
