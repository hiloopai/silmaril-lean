module

import Silmaril.SSA.KrishnaswamiClosedRuns.Conc.EffOrderGen.Thms
import Silmaril.SSA.KrishnaswamiDetRuns.Compatibility.Thms
import Silmaril.SSA.KrishnaswamiRunEffects.Compatibility.Thms

/-!
# Clients of Neel Krishnaswami's whole-lock rule

Check the specialization in ssa-v2 at `990f4482` against the earlier
node theorem. The share comparison is a Silmaril application of
Krishnaswami's rule and the historical blocking observer.
See `NOTICES/KrishnaswamiSSA`.
-/

namespace SSA.V4b3f8f5b.SC

open Designated Designated.Ref Designated.SC Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

example {k : ThrKind.{0}} {v : ThrKind.ArgF 𝔸 T.Fml k}
    (hk : k ≠ .fork) (hk' : k ≠ .stop) (hj : k ≠ .join) (ha : k ≠ .acquire)
    {κ : (thrSigF 𝔸 T.Fml I.sig).R ⟨.inr k, v⟩ → T.Tr (I.lab l)} {D sd : Finset 𝔸}
    {q : LPart 𝔸 W T.Fml} (hκ : FunSupports (↑sd : Set 𝔸) κ) (hsd : sd ⊆ D)
    (hs : I.Mt.SafeDRev T.sem (fun D' => {y | EffAtR .nb L D' (κ y.1) (y.2, q.2)}) (fun _ => ∅) D
      (Tree.op (⟨.inr k, v⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)) q.1) :
    Ref.effAtR_thrNode hE hI hW1 hL hk hk' hj ha hκ hsd hs =
      Ref.effAtR_thrNodeOf hE hI hW1 hL hκ hsd hs
        (fun _ hv => SSA.Pool.NbR.thrOp hW1 hk hk' hj ha hv) := rfl

end SSA.V4b3f8f5b.SC

namespace SSA.V4b3f8f5b.SC

open Nom SepAlg Designated Designated.Ref Designated.SC.Std RunEffects.Example
open scoped ProdAlg

noncomputable section

variable {A : Type} [DecidableEq A] [Infinite A]

-- Acquiring the whole share and jumping to the exit gives its nonblocking effect.
private theorem whole : CEffRegR (after (A := A) 1 one_pos (le_refl 1))
    takeLock (before 1 one_pos (le_refl 1)) Fx.nbOnly := by
  let L := LTyR.arr .unit (held (A := A) 1 one_pos (le_refl 1)).wk Fx.one
  have jump : CEffRegR L (.app .stoup .unit : CTm (thr A) context (Comp.all _) (.arr .unit) .reg)
      (held 1 one_pos (le_refl 1)) Fx.one :=
    CEffRegR.app (CEffLabR.stoup (ξ := Comp.all _) L) .unit
  have h := CEffRegR.acquire1 (T := thr A) (ξ := Comp.all context) (v := .var .z)
    (R := lockR.wk) (m := 1) (O := ∅) (F := Assn.emp)
    SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 jump
  exact h.subEff (Fx.le_iff.mpr fun π hπ => Fx.has_both.mpr ⟨hπ, Fx.has_one π⟩)

-- At any smaller share the earlier blocking observer remains a counterexample.
example (x : ℚ) (hx : 0 < x) (hu : x ≤ 1) :
    CEffRegR (after (A := A) x hx hu) takeLock (before x hx hu) Fx.nbOnly ↔ x = 1 := by
  constructor
  · intro h
    exact (RunEffects.Reserved.Example.author_nb_iff x hx hu).1
      ((CEffRegR.iff_single RunEffects.DetSeq.standard RunEffects.DetLoop.standard).1 h)
  · rintro rfl
    exact whole

end
end SSA.V4b3f8f5b.SC

#print axioms SSA.V4b3f8f5b.Ref.effAtR_thrNodeOf
#print axioms SSA.V4b3f8f5b.SC.CEffRegR.acquire1
