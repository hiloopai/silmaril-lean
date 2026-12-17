module

public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.EffOrderGen.Thms
import Silmaril.Proofs.SSA.KrishnaswamiClosedRuns.Conc.EffOrderGen

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EffOrderGen.lean
   Revision 990f4482dfe327f5a27021e26ae4f34469b577f9. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V4b3f8f5b.SC

open Designated Designated.Ref Designated.SC Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

/-- Supply a proof that the bare operation is nonblocking whenever it is run-valid.
Segment safety must hand the continuation its nonblocking effect at every return. -/
theorem _root_.SSA.V4b3f8f5b.Ref.effAtR_thrNodeOf {k : ThrKind.{0}} {v : ThrKind.ArgF 𝔸 T.Fml k}
    {κ : (thrSigF 𝔸 T.Fml I.sig).R ⟨.inr k, v⟩ → T.Tr (I.lab l)} {D sd : Finset 𝔸}
    {q : LPart 𝔸 W T.Fml} (hκ : FunSupports (↑sd : Set 𝔸) κ) (hsd : sd ⊆ D)
    (hs : I.Mt.SafeDRev T.sem (fun D' => {y | EffAtR .nb L D' (κ y.1) (y.2, q.2)}) (fun _ => ∅) D
      (Tree.op (⟨.inr k, v⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)) q.1)
    (hop : ∀ Post : Finset 𝔸 → Set ((thrSigF 𝔸 T.Fml I.sig).R ⟨.inr k, v⟩ × Part 𝔸 W T.Fml),
      SSA.Pool.ValidRuns I.Mt T.sem Post (fun _ => ∅) D
        (Tree.op (⟨.inr k, v⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)) q.1 →
      SSA.Pool.NbR I.Mt T.sem (fun _ => ∅) D
        (Tree.op (⟨.inr k, v⟩ : (thrSigF 𝔸 T.Fml I.sig).Act)) q.1) :
    EffAtR .nb L D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ) q :=
  ClosedRunsProofs.effAtR_thrNodeOf hE hI hW1 hL hκ hsd hs hop

/-- Acquiring a whole lock preserves the continuation's nonblocking promise.
The continuation receives the invariant, the held cell and the updated observation. -/
theorem CEffRegR.acquire1 {R : FmlIn T Γ} {F : CAssn T Γ}
    {v : Tm S .pure ξ.ctx (.base T.lck)}
    {r : CTm T Γ ξ l .reg} {m : WithTop ℕ} {O : Finset ℕ} {δ : Fx}
    (hr : CEffRegR L r ((((Designated.Ref.obsA T Γ m (insert R.lv O)).star R.assn).star
      (heldA 1 one_pos (le_refl 1) v.lg R)).star F) δ) :
    CEffRegR L (.acquire v r)
      (((Designated.Ref.obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v.lg R)).star F) (Fx.nbOnly.both δ) :=
  ClosedRunsProofs.acquire1 hE hI hW1 hL hr

end SSA.V4b3f8f5b.SC
