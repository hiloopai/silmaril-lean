module

public import Silmaril.SSA.KrishnaswamiEffectGen.Conc.EffOrderGen.Thms
public import Silmaril.SSA.KrishnaswamiEffectGen.Thread.EffRLoop.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EffOrderFix.lean
   Revision 85c8a51549491e30ec0193ed6b5333229ba071b8.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-effect-gen.md. -/

/-! Partial and total feedback for effects on SC runs. -/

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
/-- Closure of determinacy under feedback through a supported body and growing run invariant. -/
def _root_.SSA.Designated.SC.DetLoop : Prop :=
  ∀ {A Y : Type} [Nominal 𝔸 A] [Nominal 𝔸 Y] {sd : Finset 𝔸} {c : A → T.Tr (Y ⊕ A)}
    {J : Finset 𝔸 → Set (A × Part 𝔸 W T.Fml)}, (∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂) →
    FunSupports (↑sd : Set 𝔸) c →
    (∀ D a p, sd ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret a : T.Tr A) → (a, p) ∈ J D →
      _root_.SSA.Pool.ValidRuns I.Mt T.sem
        (fun D => sumPost (Set.univ : Set (Y × Part 𝔸 W T.Fml)) (J D)) (fun _ => ∅) D (c a) p) →
    (∀ D a p, sd ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret a : T.Tr A) → (a, p) ∈ J D →
      _root_.SSA.Pool.DetR I.Mt T.sem D (c a) p) →
    ∀ {D : Finset 𝔸} {a : A} {p : Part 𝔸 W T.Fml}, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : T.Tr A) → (a, p) ∈ J D →
      _root_.SSA.Pool.DetR I.Mt T.sem D (Tree.dagger c a) p

end Ref

end SSA.Designated
