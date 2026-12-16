module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqPoolBridge.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.LawAgree.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolBridgeCut.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolBridge.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

theorem proof_poolBridgeD16 (T : ThrModelD16 I) (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) : PoolBridgeD16 T :=
  fun hp hc hc' hs hs' hag =>
    Pool.EquivRev.of_agreeNom hW1 (ModelD16.mt_equivariant hE) (ModelD16.mt_noInvent hI hW1) T.sem_smul
      hp hc hc' hs hs' hag

variable {T : ThrModelD16 I} {Γ : Ctx S} {l : S.LTy}

theorem AgreeAtD16.proof_poolEqAt (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {L : LTyRD16 T.parts Γ l}
    {s s' : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} (h : AgreeAtD16 s s' P) (hv : CValidRegD16 L s P)
    (hv' : CValidRegD16 L s' P) : PoolEqAtD16 s s' P := fun γ q hq D hD hqD => by
  obtain ⟨X, _, a, a', k, e, e', ha, ha', hk, hag⟩ := h γ q hq D hD hqD
  have s1 : I.Mt.SafeDRev T.sem (fun _ => Set.univ) (fun _ => ∅) D (s.den γ) q.1 :=
    safeD_univD16 (hv γ q hq D hD hqD)
  have s2 : I.Mt.SafeDRev T.sem (fun _ => Set.univ) (fun _ => ∅) D (s'.den γ) q.1 :=
    safeD_univD16 (hv' γ q hq D hD hqD)
  rw [e] at s1 ⊢
  rw [e'] at s2 ⊢
  have t1 := Machine.SafeDRev.thrF_of_bind ha s1
  have t2 := Machine.SafeDRev.thrF_of_bind ha' s2
  have eq := proof_poolBridgeD16 T hE hI hW1 hqD ha ha' t1 t2 (hag t1 t2)
  have r := Pool.EquivRev.bind_left hW1 (ModelD16.mt_persAct hL hW1) (ModelD16.mt_equivariant hE)
    (ModelD16.mt_noInvent hI hW1) T.sem_smul hk (Finset.Subset.refl D) eq s1 s2
  exact ⟨r.1.shows, r.2.shows⟩

end Ref

end SSA
