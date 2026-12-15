module

public import Silmaril.SSA.Krishnaswami.Conc.EqLaw.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Conc.EqSafe

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqSafe.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The coarsest equality: both trees are safe

`EqSem.ofSafe`: two thread trees are equal at a part if both are safe at it.  It has every property
asked of an equality of thread trees at a part, by the laws of safety, and it satisfies every
law.  So:

* the fields of `EqSem` can be had together, and the half of each of them that is about safety is
  a law of safety that is proved;
* so a derivation without `eq-effect` is sound with no hypothesis on a model of equality or on the
  laws (`CDerOn.valid`, `Conc/Sound.lean`): the two sides of a derived equation are valid, which is
  the first half of (T2).  An axiom of `Ax` is used with the typings of its two sides, as every law
  is.

The relation does not keep the predicates of effects (`EqSem.KeepsEff`, `Conc/EqEff.lean`), so it is
not a model of `eq-effect`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

/-- The equality in which two trees are equal at a part if both are safe at it. -/
def EqSem.ofSafe (T : ThrModel I) (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) :
    EqSem T where
  Rel Q Sp D c c' p := I.Mt.SafeD T.sem Q Sp D c p ∧ I.Mt.SafeD T.sem Q Sp D c' p
  safe h := h.1
  refl _ _ _ h := ⟨h, h⟩
  symm h := ⟨h.2, h.1⟩
  trans h h' := ⟨h.1, h'.2⟩
  bind _ _ _ hd hd' hsd _ hc hk := by
    exact ⟨proof_safe_bind hd hsd hc.1 fun D' x p' hDD hx hm => (hk D' x p' hDD hx hm).1,
      proof_safe_bind hd' hsd hc.2 fun D' x p' hDD hx hm => (hk D' x p' hDD hx hm).2⟩
  dagger _ _ hc hc' h _ _ _ hsc hx _ hm :=
    ⟨Machine.SafeD.dagger hc (fun D x p h1 h2 h3 => (h D x p h1 h2 h3).1) hsc hx hm,
      Machine.SafeD.dagger hc' (fun D x p h1 h2 h3 => (h D x p h1 h2 h3).2) hsc hx hm⟩
  fork _ _ _ hs hs' _ _ := ⟨hs, hs'⟩
  frame _ _ h hj := by exact ⟨proof_safe_frame h.1 hj, proof_safe_frame h.2 hj⟩
  forget hQ hc hc' hp h := by
    exact ⟨proof_safe_forget hE hW1 hQ hc hp h.1, proof_safe_forget hE hW1 hQ hc' hp h.2⟩

variable {T : ThrModel I} {𝓔 : CEffAlg T} {Ax : CAx T}

/-- The coarsest equality satisfies every law: the two sides of a law are compared only where
both are valid. -/
theorem EqSem.ofSafe_sat (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) (Es : EffSem I)
    (b : Bool) : (EqSem.ofSafe T hE hW1).Sat Es 𝓔 Ax b :=
  fun _ h h' γ q hq D hD hqD =>
    ⟨(h γ q hq D hD hqD).names hE hW1 hD hqD, (h' γ q hq D hD hqD).names hE hW1 hD hqD⟩

end Ref

end SSA
