module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqSafe.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqLaw.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqSafe.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

/-- The equality in which two trees are equal at a part if both are safe at it. -/
def EqSemD16.ofSafe (T : ThrModelD16 I) (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) :
    EqSemD16 T where
  Rel Q Sp D c c' p := I.Mt.SafeDRev T.sem Q Sp D c p ∧ I.Mt.SafeDRev T.sem Q Sp D c' p
  safe h := h.1
  refl _ _ _ h := ⟨h, h⟩
  symm h := ⟨h.2, h.1⟩
  trans h h' := ⟨h.1, h'.2⟩
  bind _ _ _ hd hd' hsd _ hc hk :=
    ⟨Machine.SafeDRev.bind hd hsd
        (hc.1.conseq (fun _ => subset_rfl) fun _ => Set.empty_subset _)
        fun D' x p' hDD hx hm => (hk D' x p' hDD hx hm).1,
      Machine.SafeDRev.bind hd' hsd
        (hc.2.conseq (fun _ => subset_rfl) fun _ => Set.empty_subset _)
        fun D' x p' hDD hx hm => (hk D' x p' hDD hx hm).2⟩
  dagger _ _ hc hc' h _ _ _ hsc hx _ hm :=
    ⟨Machine.SafeDRev.dagger hc (fun D x p h1 h2 h3 => (h D x p h1 h2 h3).1) hsc hx hm,
      Machine.SafeDRev.dagger hc' (fun D x p h1 h2 h3 => (h D x p h1 h2 h3).2) hsc hx hm⟩
  fork _ _ _ hs hs' _ _ := ⟨hs, hs'⟩
  frame _ _ h hj :=
    ⟨(h.1.frame hj).conseq (fun _ => subset_rfl) fun _ _ hy => by
        obtain ⟨_, _, hp⟩ := hy
        exact hp.elim,
      (h.2.frame hj).conseq (fun _ => subset_rfl) fun _ _ hy => by
        obtain ⟨_, _, hp⟩ := hy
        exact hp.elim⟩
  forget hQ hc hc' hp h :=
    ⟨(Machine.SafeDRev.forget_names (ModelD16.mt_equivariant hE) hW1 T.sem_smul hQ
        (supports_emptyPartsD16 _) hc hp h.1).conseq (fun _ => subset_rfl) fun _ _ hy => hy.1,
      (Machine.SafeDRev.forget_names (ModelD16.mt_equivariant hE) hW1 T.sem_smul hQ
        (supports_emptyPartsD16 _) hc' hp h.2).conseq (fun _ => subset_rfl) fun _ _ hy => hy.1⟩

variable {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T} {Ax : CAxD16 T}

/-- The coarsest equality satisfies every law: the two sides of a law are compared only where
both are valid. -/
theorem EqSemD16.ofSafe_sat (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) (Es : EffSemD16 I)
    (b : Bool) : (EqSemD16.ofSafe T hE hW1).Sat Es 𝓔 Ax b :=
  fun _ h h' γ q hq D hD hqD =>
    ⟨(h γ q hq D hD hqD).names hE hW1 hD hqD, (h' γ q hq D hD hqD).names hE hW1 hD hqD⟩

end Ref

end SSA
