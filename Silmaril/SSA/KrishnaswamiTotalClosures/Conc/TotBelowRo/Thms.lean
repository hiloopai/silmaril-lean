module

public import Silmaril.SSA.KrishnaswamiTotalClosures.Conc.TotBelow.Thms
public import Silmaril.SSA.KrishnaswamiErasure.Conc.RoRuns.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.EffOrder.Thms
public import Silmaril.SSA.KrishnaswamiPoolRunsTot.Thread.PoolTotDiv.Thms
public import Silmaril.SSA.KrishnaswamiPoolRunsRo.Thread.EffRConv.Thms
public import Silmaril.SSA.KrishnaswamiFixUnifRuns.Thread.PoolValidStart.Thms
import Silmaril.Proofs.SSA.KrishnaswamiTotalClosures.Conc.TotBelowRo

/- Neel Krishnaswami, ssa-v2, lean/SSA/SC/Conc/TotBelowRo.lean
   Revision 60339516e2b6f1faa0aac140207081adfca4c53e. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}
  {Q : PostT 𝔸 W Fml X} {D : Finset 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}

/-- A tree of (T↓) is not below `⊥` on runs, at a part with a start. -/
theorem TotBelow.not_le_bot (hst : HasStart S X sem D p) (h : TotBelow M sem lvl Q D c p m O) :
    ¬ LeRet M sem D c ⊥ p :=
  TotBelow.proof_not_le_bot hst h

/-- Read-only refinement at a part with a start supplies a return bound. -/
theorem TotBelow.ends_of_ro (hst : HasStart S X sem D p) (h : TotBelow M sem lvl Q D c p m O)
    (hro : RoR M sem D c p) : ∃ e : X, LeRet M sem D c (Tree.ret e) p :=
  TotBelow.proof_ends_of_ro hst h hro

end SC.Pool

namespace Designated.Ref

open _root_.SSA.Ref _root_.SSA.Designated.SC

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
  {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P F F' : CAssn T Γ}

/-- Recover the entry lockset from a return bound when the exit assertion ignores
the lockset. The invariant and separating frame may both inspect it. -/
theorem _root_.SSA.Ref.roInv_mem_post {γ : I.env Γ} {D : Finset 𝔸} {q₁ f q : LPart 𝔸 W T.Fml} {x : I.lab l}
    (hL : NoLockset (L.at γ x)) (hst : Pool.HasStart I.sig (I.lab l) T.sem D q₁.1)
    (hv : ValidP (L.at γ) D (r.den γ) q₁)
    (hx : Pool.LeRet I.Mt T.sem D (r.den γ) (Tree.ret x) q₁.1)
    (hF' : q₁ ∈ F'.sat γ) (hf : f ∈ F.sat γ) (hj : Join q₁ f q) (φ : Fx) :
    q ∈ (((L.and F').star F).seq φ).at γ x :=
  proof_roInv_mem_post hL hst hv hx hF' hf hj φ

/-- Pointwise read-only strengthening under W1. Require fitting starts and
lockset-insensitive exits. The total witness for the conclusion is a return. -/
theorem _root_.SSA.Ref.scTotBelow_roInv (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ γ e, NoLockset (L.at γ e))
    (hst : ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸,
      Pool.HasStart I.sig (I.lab l) T.sem D q.1)
    (hv : (scTotBelow T).ValidReg L r P)
    (hro : ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      (∃ x : I.lab l, Pool.LeRet I.Mt T.sem D (r.den γ) (Tree.ret x) q.1) ∨
      Pool.LeRet I.Mt T.sem D (r.den γ) ⊥ q.1)
    (φ : Fx) : (scTotBelow T).ValidReg (((L.and F').star F).seq φ) r ((P.and F').star F) :=
  proof_scTotBelow_roInv hW1 hL hst hv hro φ

/-- Read-only strengthening from the effect on the order of runs. -/
theorem _root_.SSA.Ref.scTotBelow_roInvAtR (hW1 : NomSepAlg.W1 𝔸 W) {δ : Fx}
    (hL : ∀ γ e, NoLockset (L.at γ e))
    (hst : ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸,
      Pool.HasStart I.sig (I.lab l) T.sem D q.1)
    (hv : (scTotBelow T).ValidReg L r P) (he : V4b3f8f5b.SC.CEffRegR L r P δ) (hro : δ.ro) (φ : Fx) :
    (scTotBelow T).ValidReg (((L.and F').star F).seq φ) r ((P.and F').star F) :=
  proof_scTotBelow_roInvAtR hW1 hL hst hv he hro φ

/-- Hereditary read-only strengthening when a return bound is given at every
admitted input. This premise excludes the bottom alternative of `RoR`. -/
theorem _root_.SSA.Ref.scTotCl_roInv_of_ends (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ γ e, NoLockset (L.at γ e))
    (hst : ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸,
      Pool.HasStart I.sig (I.lab l) T.sem D q.1)
    (hv : (scTotCl T).ValidReg L r P)
    (hro : ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      ∃ x : I.lab l, Pool.LeRet I.Mt T.sem D (r.den γ) (Tree.ret x) q.1)
    (φ : Fx) : (scTotCl T).ValidReg (((L.and F').star F).seq φ) r ((P.and F').star F) :=
  proof_scTotCl_roInv_of_ends hW1 hL hst hv hro φ

end Designated.Ref

end SSA
