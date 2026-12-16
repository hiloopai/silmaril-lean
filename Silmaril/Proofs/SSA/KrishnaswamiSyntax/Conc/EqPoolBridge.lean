module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqPoolBridge.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Conc.LawAgree.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolBridge.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

theorem proof_poolBridge (T : ThrModel I.toInterpretation) (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) : PoolBridge T :=
  fun hp hc hc' hs hs' hag =>
    Pool.EquivRev.of_agreeNom hW1 (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) T.sem_smul
      hp hc hc' hs hs' hag

variable {T : ThrModel I.toInterpretation} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

theorem _root_.SSA.Interpreted.SC.AgreeAt.proof_poolEqAt (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {L : LTyR T.parts Γ l}
    {s s' : CTm T Γ ξ l .reg} {P : CAssn T Γ} (h : AgreeAt s s' P) (hv : CValidReg L s P)
    (hv' : CValidReg L s' P) : PoolEqAt s s' P := fun γ q hq D hD hqD => by
  obtain ⟨X, _, a, a', k, e, e', ha, ha', hk, hag⟩ := h γ q hq D hD hqD
  have s1 : I.Mt.SafeDRev T.sem (fun _ => Set.univ) (fun _ => ∅) D (s.den γ) q.1 :=
    safeD_univ (hv γ q hq D hD hqD)
  have s2 : I.Mt.SafeDRev T.sem (fun _ => Set.univ) (fun _ => ∅) D (s'.den γ) q.1 :=
    safeD_univ (hv' γ q hq D hD hqD)
  rw [e] at s1 ⊢
  rw [e'] at s2 ⊢
  have t1 := Machine.SafeDRev.thrF_of_bind ha s1
  have t2 := Machine.SafeDRev.thrF_of_bind ha' s2
  have eq := proof_poolBridge T hE hI hW1 hqD ha ha' t1 t2 (hag t1 t2)
  have r := Pool.EquivRev.bind_left hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
    (Model.mt_noInvent hI hW1) T.sem_smul hk (Finset.Subset.refl D) eq s1 s2
  exact ⟨r.1.shows, r.2.shows⟩

end Ref

end SSA.Interpreted
