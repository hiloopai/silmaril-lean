module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqLaw.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqSafe.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

variable {T : ThrModel I} {X : Type} [Nominal 𝔸 X]
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c : T.Tr X} {p : Part 𝔸 W T.Fml}

theorem proof_safe_bindRev {Y : Type} [Nominal 𝔸 Y]
    {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W T.Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)}
    {sd : Finset 𝔸} {d : X → T.Tr Y} (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D)
    (hc : I.Mt.SafeDRev T.sem Q (fun _ => ∅) D c p)
    (hk : ∀ D' x p', D ⊆ D' → Supports (↑D' : Set 𝔸) (Tree.ret x : T.Tr X) → (x, p') ∈ Q D' →
      I.Mt.SafeDRev T.sem Q' Sp D' (d x) p') :
    I.Mt.SafeDRev T.sem Q' Sp D (Tree.bind c d) p :=
  Machine.SafeDRev.bind hd hsd (hc.conseq (fun _ => subset_rfl) fun _ => Set.empty_subset _) hk

theorem proof_safe_frameRev {f pf : Part 𝔸 W T.Fml}
    (h : I.Mt.SafeDRev T.sem Q (fun _ => ∅) D c p) (hj : Join p f pf) :
    I.Mt.SafeDRev T.sem (Machine.framePostD Q f) (fun _ => ∅) D c pf :=
  (h.frame hj).conseq (fun _ => subset_rfl) fun _ _ ⟨_, _, hp⟩ => hp.elim

theorem proof_safe_forgetRev (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    {Q₀ : Set (X × Part 𝔸 W T.Fml)} {s : Finset 𝔸} (hQ : Supports (↑D : Set 𝔸) Q₀)
    (hc : Supports (↑D : Set 𝔸) c) (hp : supp p ⊆ D)
    (h : I.Mt.SafeDRev T.sem (fun _ => Q₀) (fun _ => ∅) (D ∪ s) c p) :
    I.Mt.SafeDRev T.sem (Machine.namesPost Q₀) (fun _ => ∅) D c p :=
  (Machine.SafeDRev.forget_names (Model.mt_equivariant hE) hW1 T.sem_smul hQ
    (supports_emptyParts _) hc hp h).conseq (fun _ => subset_rfl) fun _ _ hy => hy.1

end Ref

end SSA
