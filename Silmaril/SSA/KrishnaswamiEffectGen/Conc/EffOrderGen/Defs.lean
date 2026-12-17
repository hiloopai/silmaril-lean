module

public import Silmaril.SSA.KrishnaswamiRunEffects.Conc.EffOrderRules.Thms
public import Silmaril.SSA.KrishnaswamiEffectGen.Thread.EffRBind.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.EffStd.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.ThreadRuns.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EffOrderGen.lean
   Revisions d3fc7e26a9140566dfc09284fab29b798806d60e
   and 85c8a51549491e30ec0193ed6b5333229ba071b8.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-effect-gen.md. -/

/-! Effect rules for sequencing, base actions, hiding, locks and forks. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ}

variable (T) in
/-- Determinacy of a valid bind from a determinate prefix and tails at all admitted returns. -/
def _root_.SSA.Designated.SC.DetSeq : Prop :=
  ∀ {Z Y : Type} [Nominal 𝔸 Z] [Nominal 𝔸 Y] {D sd : Finset 𝔸} {c : T.Tr Z} {d : Z → T.Tr Y}
    {p : Part 𝔸 W T.Fml} {Mid : Finset 𝔸 → Set (Z × Part 𝔸 W T.Fml)},
    FunSupports (↑sd : Set 𝔸) d → sd ⊆ D → supp p ⊆ D →
    _root_.SSA.Pool.ValidRuns I.Mt T.sem Mid (fun _ => ∅) D c p → _root_.SSA.Pool.DetR I.Mt T.sem D c p →
    (∀ D' z r, D ⊆ D' → Supports (↑D' : Set 𝔸) (Tree.ret z : T.Tr Z) → supp r ⊆ D' →
      (∃ D'', D' ⊆ D'' ∧ (z, r) ∈ Mid D'') → _root_.SSA.Pool.DetR I.Mt T.sem D' (d z) r) →
    _root_.SSA.Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c d) p →
    _root_.SSA.Pool.DetR I.Mt T.sem D (Tree.bind c d) p

end Ref

end SSA.Designated
