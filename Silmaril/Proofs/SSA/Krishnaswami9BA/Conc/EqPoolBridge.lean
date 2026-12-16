module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPoolBridge.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.LawAgree.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolBridge.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

variable {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

theorem AgreeAt9BA.proof_poolEqAt (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {L : LTyRD16 T.parts Γ l}
    {s s' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} (h : AgreeAt9BA s s' P) (hv : CValidReg9BA L s P)
    (hv' : CValidReg9BA L s' P) : PoolEqAt9BA s s' P := fun γ q hq D hD hqD => by
  obtain ⟨X, _, a, a', k, e, e', ha, ha', hk, hag⟩ := h γ q hq D hD hqD
  have s1 : I.Mt.SafeDRev T.sem (fun _ => Set.univ) (fun _ => ∅) D (s.den γ) q.1 :=
    safeD_univD16 (hv γ q hq D hD hqD)
  have s2 : I.Mt.SafeDRev T.sem (fun _ => Set.univ) (fun _ => ∅) D (s'.den γ) q.1 :=
    safeD_univD16 (hv' γ q hq D hD hqD)
  rw [e] at s1 ⊢
  rw [e'] at s2 ⊢
  have t1 := Machine.SafeDRev.thrF_of_bind ha s1
  have t2 := Machine.SafeDRev.thrF_of_bind ha' s2
  have eq := poolBridgeD16 T hE hI hW1 hqD ha ha' t1 t2 (hag t1 t2)
  have r := Pool.EquivRev.bind_left hW1 (ModelD16.mt_persAct hL hW1) (ModelD16.mt_equivariant hE)
    (ModelD16.mt_noInvent hI hW1) T.sem_smul hk (Finset.Subset.refl D) eq s1 s2
  exact ⟨r.1.shows, r.2.shows⟩

end Ref

end SSA
