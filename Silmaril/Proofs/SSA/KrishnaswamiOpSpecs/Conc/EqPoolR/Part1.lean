module

public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.EqPoolR.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolR.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

variable {T : ThrModel I.toInterpretation 𝒩}

section Fields

variable {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c c' c'' : T.Tr X}
  {p : Part 𝔸 W T.Fml}

variable (hW1 : NomSepAlg.W1 𝔸 W) (hM : ∀ a, I.Mt.PersAct a) (hEt : I.Mt.Equivariant)
  (hIt : I.Mt.NoInvent)

include hW1 hM hEt hIt

theorem _root_.SSA.Designated.SC.PoolRelR.proof_bind {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W T.Fml)} {sd : Finset 𝔸}
    {d d' : X → T.Tr Y} (hQ : Monotone Q) (hSp : Monotone Sp)
    (hd : FunSupports (↑sd : Set 𝔸) d) (hd' : FunSupports (↑sd : Set 𝔸) d') (hsd : sd ⊆ D)
    (hc : PoolRelR T Q (fun _ => ∅) D c c' p)
    (hk : ∀ D' x p', D ⊆ D' → Supports (↑D' : Set 𝔸) (Tree.ret x : T.Tr X) → (x, p') ∈ Q D' →
      PoolRelR T Q' Sp D' (d x) (d' x) p') :
    PoolRelR T Q' Sp D (Tree.bind c d) (Tree.bind c' d') p := by
  have hcS : I.Mt.SafeDRev T.sem Q Sp D c p :=
    hc.1.conseq (fun _ => subset_rfl) fun _ => Set.empty_subset _
  have hcS' : I.Mt.SafeDRev T.sem Q Sp D c' p :=
    hc.2.1.conseq (fun _ => subset_rfl) fun _ => Set.empty_subset _
  have s11 : I.Mt.SafeDRev T.sem Q' Sp D (Tree.bind c d) p :=
    Machine.SafeDRev.bind hd hsd hcS fun D' x p' h1 h2 h3 => (hk D' x p' h1 h2 h3).1
  have s12 : I.Mt.SafeDRev T.sem Q' Sp D (Tree.bind c d') p :=
    Machine.SafeDRev.bind hd' hsd hcS fun D' x p' h1 h2 h3 => (hk D' x p' h1 h2 h3).2.1
  have s21 : I.Mt.SafeDRev T.sem Q' Sp D (Tree.bind c' d) p :=
    Machine.SafeDRev.bind hd hsd hcS' fun D' x p' h1 h2 h3 => (hk D' x p' h1 h2 h3).1
  have s22 : I.Mt.SafeDRev T.sem Q' Sp D (Tree.bind c' d') p :=
    Machine.SafeDRev.bind hd' hsd hcS' fun D' x p' h1 h2 h3 => (hk D' x p' h1 h2 h3).2.1
  refine ⟨s11, s22, ?_, ?_⟩
  · exact (Pool.LeR.bind_right hW1 hM hEt hIt T.sem_smul (fun _ _ h => hQ h) (fun _ _ h => hSp h)
      hd hd' hsd hcS fun D' x p' h1 h2 h3 => (hk D' x p' h1 h2 h3).2.2.1).trans
      (Pool.LeRet.bind_left hW1 hM hEt hIt T.sem_smul hd' hsd hc.2.2.1 (validRuns_univ hSp s12)
        (validRuns_univ hSp s22))
  · exact (Pool.LeR.bind_right hW1 hM hEt hIt T.sem_smul (fun _ _ h => hQ h) (fun _ _ h => hSp h)
      hd' hd hsd hcS' fun D' x p' h1 h2 h3 => (hk D' x p' h1 h2 h3).2.2.2).trans
      (Pool.LeRet.bind_left hW1 hM hEt hIt T.sem_smul hd hsd hc.2.2.2 (validRuns_univ hSp s21)
        (validRuns_univ hSp s11))

theorem _root_.SSA.Designated.SC.PoolRelR.proof_dagger
    {Q : Finset 𝔸 → Set (Y × Part 𝔸 W T.Fml)} {J : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    {sc : Finset 𝔸} {c c' : X → T.Tr (Y ⊕ X)} (hJ : Monotone J)
    (hc : FunSupports (↑sc : Set 𝔸) c) (hc' : FunSupports (↑sc : Set 𝔸) c')
    (h : ∀ D x p, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X) → (x, p) ∈ J D →
      PoolRelR T (fun D => sumPost (Q D) (J D)) (fun _ => ∅) D (c x) (c' x) p)
    {D : Finset 𝔸} {x : X} {p : Part 𝔸 W T.Fml} (hsc : sc ⊆ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X)) (hm : (x, p) ∈ J D) :
    PoolRelR T Q (fun _ => ∅) D (Tree.dagger c x) (Tree.dagger c' x) p := by
  have hu : ∀ {e : X → T.Tr (Y ⊕ X)} {D x p},
      I.Mt.SafeDRev T.sem (fun D => sumPost (Q D) (J D)) (fun _ => ∅) D (e x) p →
      I.Mt.SafeDRev T.sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (e x) p :=
    fun hs => hs.conseq (fun _ y hy => by
      obtain ⟨y | x, p'⟩ := y
      · exact trivial
      · exact hy) fun _ => subset_rfl
  exact ⟨Machine.SafeDRev.dagger hc (fun D x p h1 h2 h3 => (h D x p h1 h2 h3).1) hsc hx hm,
    Machine.SafeDRev.dagger hc' (fun D x p h1 h2 h3 => (h D x p h1 h2 h3).2.1) hsc hx hm,
    Pool.LeRet.dagger hW1 hM hEt hIt T.sem_smul (fun _ _ hD => hJ hD) hc hc'
      (fun D x p h1 h2 h3 => hu (h D x p h1 h2 h3).1)
      (fun D x p h1 h2 h3 => hu (h D x p h1 h2 h3).2.1)
      (fun D x p h1 h2 h3 => (h D x p h1 h2 h3).2.2.1) hsc hx hm,
    Pool.LeRet.dagger hW1 hM hEt hIt T.sem_smul (fun _ _ hD => hJ hD) hc' hc
      (fun D x p h1 h2 h3 => hu (h D x p h1 h2 h3).2.1)
      (fun D x p h1 h2 h3 => hu (h D x p h1 h2 h3).1)
      (fun D x p h1 h2 h3 => (h D x p h1 h2 h3).2.2.2) hsc hx hm⟩

theorem _root_.SSA.Designated.SC.PoolRelR.proof_fork {P Qf : T.Fml}
    {κ κ' : (thrSigF 𝔸 T.Fml I.sig).R ⟨.inr .fork, (P, Qf)⟩ → T.Tr X} (hSp : Monotone Sp)
    (hs : I.Mt.SafeDRev T.sem Q Sp D
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ) p)
    (hs' : I.Mt.SafeDRev T.sem Q Sp D
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ') p)
    (hchild : ∀ a ∉ D, ∀ pc pp, pc ∈ T.sem P → Join pc pp p →
      PoolRelR T (fun _ => ∅) (fun _ => T.sem Qf) (insert a D) (κ (Sum.inr PUnit.unit))
        (κ' (Sum.inr PUnit.unit)) pc)
    (hparent : ∀ a ∉ D, ∀ pc pp pp', pc ∈ T.sem P → Join pc pp p → Join pp (hdl W a Qf) pp' →
      PoolRelR T Q Sp (insert a D) (κ (Sum.inl a)) (κ' (Sum.inl a)) pp') :
    PoolRelR T Q Sp D (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ)
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ') p :=
  ⟨hs, hs',
    Pool.LeR.fork hW1 hM hEt hIt T.sem_smul (validRuns_univ hSp hs) (validRuns_univ hSp hs')
      (fun a ha pc pp h1 h2 => (hchild a ha pc pp h1 h2).2.2.1)
      (fun a ha pc pp pp' h1 h2 h3 => (hparent a ha pc pp pp' h1 h2 h3).2.2.1),
    Pool.LeR.fork hW1 hM hEt hIt T.sem_smul (validRuns_univ hSp hs') (validRuns_univ hSp hs)
      (fun a ha pc pp h1 h2 => (hchild a ha pc pp h1 h2).2.2.2)
      (fun a ha pc pp pp' h1 h2 h3 => (hparent a ha pc pp pp' h1 h2 h3).2.2.2)⟩

omit hM hEt hIt in
theorem _root_.SSA.Designated.SC.PoolRelR.proof_frame {f pf : Part 𝔸 W T.Fml}
    (h : PoolRelR T Q (fun _ => ∅) D c c' p) (hj : Join p f pf) :
    PoolRelR T (Machine.framePostD Q f) (fun _ => ∅) D c c' pf :=
  ⟨(h.1.frame hj).conseq (fun _ => subset_rfl) fun _ _ hy => by
      obtain ⟨_, _, hp⟩ := hy
      exact hp.elim,
    (h.2.1.frame hj).conseq (fun _ => subset_rfl) fun _ _ hy => by
      obtain ⟨_, _, hp⟩ := hy
      exact hp.elim,
    Pool.EquivRet.frame hW1 T.sem_smul (safeD_univ h.1) (safeD_univ h.2.1) h.2.2 hj⟩

omit hM hIt in
theorem _root_.SSA.Designated.SC.PoolRelR.proof_forget {Q₀ : Set (X × Part 𝔸 W T.Fml)} {s : Finset 𝔸}
    (hQ : Supports (↑D : Set 𝔸) Q₀) (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c') (hp : supp p ⊆ D)
    (h : PoolRelR T (fun _ => Q₀) (fun _ => ∅) (D ∪ s) c c' p) :
    PoolRelR T (Machine.namesPost Q₀) (fun _ => ∅) D c c' p := by
  have s1 : I.Mt.SafeDRev T.sem (Machine.namesPost Q₀) (fun _ => ∅) D c p :=
    (Machine.SafeDRev.forget_names hEt hW1 T.sem_smul hQ (supports_emptyParts _) hc hp h.1).conseq
      (fun _ => subset_rfl) fun _ _ hy => hy.1
  have s2 : I.Mt.SafeDRev T.sem (Machine.namesPost Q₀) (fun _ => ∅) D c' p :=
    (Machine.SafeDRev.forget_names hEt hW1 T.sem_smul hQ (supports_emptyParts _) hc' hp
      h.2.1).conseq (fun _ => subset_rfl) fun _ _ hy => hy.1
  exact ⟨s1, s2, Pool.EquivR.forget hW1 hEt T.sem_smul
    (validRuns_univ (fun _ _ _ => subset_rfl) s1) (validRuns_univ (fun _ _ _ => subset_rfl) s2)
    h.2.2⟩

end Fields

end Ref

end SSA.Designated
