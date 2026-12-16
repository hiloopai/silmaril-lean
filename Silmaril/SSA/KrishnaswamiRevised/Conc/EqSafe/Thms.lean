module

public import Silmaril.SSA.Krishnaswami.Conc.EqSafe.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqLaw.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.EqSafe

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqSafe.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

/-- The equality in which two trees are equal at a part if both are safe at it. -/
def EqSemRev.ofSafe (T : ThrModel I) (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) :
    EqSemRev T where
  Rel Q Sp D c c' p := I.Mt.SafeDRev T.sem Q Sp D c p ∧ I.Mt.SafeDRev T.sem Q Sp D c' p
  safe h := h.1
  refl _ _ _ h := ⟨h, h⟩
  symm h := ⟨h.2, h.1⟩
  trans h h' := ⟨h.1, h'.2⟩
  bind _ _ _ hd hd' hsd _ hc hk := by
    exact ⟨proof_safe_bindRev hd hsd hc.1 fun D' x p' hDD hx hm => (hk D' x p' hDD hx hm).1,
      proof_safe_bindRev hd' hsd hc.2 fun D' x p' hDD hx hm => (hk D' x p' hDD hx hm).2⟩
  dagger _ _ hc hc' h _ _ _ hsc hx _ hm :=
    ⟨Machine.SafeDRev.dagger hc (fun D x p h1 h2 h3 => (h D x p h1 h2 h3).1) hsc hx hm,
      Machine.SafeDRev.dagger hc' (fun D x p h1 h2 h3 => (h D x p h1 h2 h3).2) hsc hx hm⟩
  fork _ _ _ hs hs' _ _ := ⟨hs, hs'⟩
  frame _ _ h hj := by exact ⟨proof_safe_frameRev h.1 hj, proof_safe_frameRev h.2 hj⟩
  forget hQ hc hc' hp h := by
    exact ⟨proof_safe_forgetRev hE hW1 hQ hc hp h.1, proof_safe_forgetRev hE hW1 hQ hc' hp h.2⟩

variable {T : ThrModel I} {𝓔 : CEffAlgRev T} {Ax : CAx T}

/-- The coarsest equality satisfies every law: the two sides of a law are compared only where
both are valid. -/
theorem EqSemRev.ofSafe_sat (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) (Es : EffSem I)
    (b : Bool) : (EqSemRev.ofSafe T hE hW1).Sat Es 𝓔 Ax b :=
  fun _ h h' γ q hq D hD hqD =>
    ⟨(h γ q hq D hD hqD).names hE hW1 hD hqD, (h' γ q hq D hD hqD).names hE hW1 hD hqD⟩

end Ref

end SSA
