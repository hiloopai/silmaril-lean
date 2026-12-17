module

public import Silmaril.SSA.RunCong.Interface.EqPoolRuns.Defs
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.EqPoolR.Thms
public import Silmaril.SSA.RunCong.Interface.PoolLeRLoopRuns.Thms
public import Silmaril.SSA.RunCong.Frame.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidForget.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolValidNames.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolRuns.lean
   Revision 19b93989c0e5fa834f9d6f55e99d1fc3b8feda3f.
   See docs/ssa/ssa-v2/comparisons/run-cong-interface.md. -/

public section
namespace SSA.Designated.SC
open Nom SepAlg SSA.Designated.Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

namespace RunCong.Proofs

variable {T : ThrModel I.toInterpretation 𝒩}

section Fields

variable {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c c' c'' : T.Tr X}
  {p : Part 𝔸 W T.Fml}

/-- A tree that is valid on runs is so for any result. -/
theorem validRuns_any (h : Pool.ValidRuns I.Mt T.sem Q Sp D c p) :
    Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) Sp D c p :=
  h.conseq (fun _ _ _ => trivial) fun _ => subset_rfl

variable (hW1 : NomSepAlg.W1 𝔸 W) (hM : ∀ a, I.Mt.PersAct a) (hEt : I.Mt.Equivariant)
  (hIt : I.Mt.NoInvent)
include hW1 hM hEt hIt

/-- (D9), sequencing: `Pool.LeR.bind_right_runs`, then `Pool.LeRet.bind_left`. -/
theorem bind {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W T.Fml)}
    {sd : Finset 𝔸} {d d' : X → T.Tr Y}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hd' : FunSupports (↑sd : Set 𝔸) d') (hsd : sd ⊆ D)
    (hc : PoolRelRuns T Q (fun _ => ∅) D c c' p)
    (hk : ∀ D' x p', D ⊆ D' → Supports (↑D' : Set 𝔸) (Tree.ret x : T.Tr X) → (x, p') ∈ Q D' →
      PoolRelRuns T Q' Sp D' (d x) (d' x) p') :
    PoolRelRuns T Q' Sp D (Tree.bind c d) (Tree.bind c' d') p := by
  have hcS : Pool.ValidRuns I.Mt T.sem Q Sp D c p :=
    hc.1.conseq (fun _ => subset_rfl) fun _ => Set.empty_subset _
  have hcS' : Pool.ValidRuns I.Mt T.sem Q Sp D c' p :=
    hc.2.1.conseq (fun _ => subset_rfl) fun _ => Set.empty_subset _
  have s11 : Pool.ValidRuns I.Mt T.sem Q' Sp D (Tree.bind c d) p :=
    Pool.ValidRuns.bind hW1 hM hEt hIt T.sem_smul hd hsd hcS
      fun D' x p' h1 h2 h3 => (hk D' x p' h1 h2 h3).1
  have s12 : Pool.ValidRuns I.Mt T.sem Q' Sp D (Tree.bind c d') p :=
    Pool.ValidRuns.bind hW1 hM hEt hIt T.sem_smul hd' hsd hcS
      fun D' x p' h1 h2 h3 => (hk D' x p' h1 h2 h3).2.1
  have s21 : Pool.ValidRuns I.Mt T.sem Q' Sp D (Tree.bind c' d) p :=
    Pool.ValidRuns.bind hW1 hM hEt hIt T.sem_smul hd hsd hcS'
      fun D' x p' h1 h2 h3 => (hk D' x p' h1 h2 h3).1
  have s22 : Pool.ValidRuns I.Mt T.sem Q' Sp D (Tree.bind c' d') p :=
    Pool.ValidRuns.bind hW1 hM hEt hIt T.sem_smul hd' hsd hcS'
      fun D' x p' h1 h2 h3 => (hk D' x p' h1 h2 h3).2.1
  refine ⟨s11, s22, ?_, ?_⟩
  · exact (Pool.LeR.bind_right_runs hW1 hM hEt hIt T.sem_smul hd hd' hsd hcS
      fun D' x p' h1 h2 h3 => (hk D' x p' h1 h2 h3).2.2.1).trans
      (Pool.LeRet.bind_left hW1 hM hEt hIt T.sem_smul hd' hsd hc.2.2.1 (validRuns_any s12)
        (validRuns_any s22))
  · exact (Pool.LeR.bind_right_runs hW1 hM hEt hIt T.sem_smul hd' hd hsd hcS'
      fun D' x p' h1 h2 h3 => (hk D' x p' h1 h2 h3).2.2.2).trans
      (Pool.LeRet.bind_left hW1 hM hEt hIt T.sem_smul hd hsd hc.2.2.2 (validRuns_any s21)
        (validRuns_any s11))

/-- (D9), loops: `Pool.LeRet.dagger_runs_of`, from the two infinite clauses. -/
theorem dagger (hdag : PoolDaggerInf T)
    {Q : Finset 𝔸 → Set (Y × Part 𝔸 W T.Fml)} {J : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    {sc : Finset 𝔸} {c c' : X → T.Tr (Y ⊕ X)} (hQ : Monotone Q) (hJ : Monotone J)
    (hc : FunSupports (↑sc : Set 𝔸) c) (hc' : FunSupports (↑sc : Set 𝔸) c')
    (h : ∀ D x p, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X) → (x, p) ∈ J D →
      PoolRelRuns T (fun D => sumPost (Q D) (J D)) (fun _ => ∅) D (c x) (c' x) p)
    {D : Finset 𝔸} {x : X} {p : Part 𝔸 W T.Fml} (hsc : sc ⊆ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X)) (hm : (x, p) ∈ J D) :
    PoolRelRuns T Q (fun _ => ∅) D (Tree.dagger c x) (Tree.dagger c' x) p := by
  have hu : ∀ {e : X → T.Tr (Y ⊕ X)} {D x p},
      Pool.ValidRuns I.Mt T.sem (fun D => sumPost (Q D) (J D)) (fun _ => ∅) D (e x) p →
      Pool.ValidRuns I.Mt T.sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (e x) p :=
    fun hs => hs.conseq (fun _ y hy => by
      obtain ⟨y | x, p'⟩ := y
      · exact trivial
      · exact hy) fun _ => subset_rfl
  have hJ' : ∀ D₁ D₂ : Finset 𝔸, D₁ ⊆ D₂ → J D₁ ⊆ J D₂ := fun _ _ hD => hJ hD
  have b1 := fun D x p h1 h2 h3 => hu (h D x p h1 h2 h3).1
  have b2 := fun D x p h1 h2 h3 => hu (h D x p h1 h2 h3).2.1
  exact ⟨Pool.ValidRuns.dagger hW1 hM hEt hIt T.sem_smul (fun _ _ hD => hQ hD) hc
      (fun D x p h1 h2 h3 => (h D x p h1 h2 h3).1) hsc hx hm,
    Pool.ValidRuns.dagger hW1 hM hEt hIt T.sem_smul (fun _ _ hD => hQ hD) hc'
      (fun D x p h1 h2 h3 => (h D x p h1 h2 h3).2.1) hsc hx hm,
    Pool.LeRet.dagger_runs_of hW1 hM hEt hIt T.sem_smul hJ' hc hc' b1 b2
      (fun D x p h1 h2 h3 => (h D x p h1 h2 h3).2.2.1) hsc hx hm
      (hdag hJ hc hc' b1 b2 (fun D x p h1 h2 h3 => (h D x p h1 h2 h3).2.2.1) hsc hx hm),
    Pool.LeRet.dagger_runs_of hW1 hM hEt hIt T.sem_smul hJ' hc' hc b2 b1
      (fun D x p h1 h2 h3 => (h D x p h1 h2 h3).2.2.2) hsc hx hm
      (hdag hJ hc' hc b2 b1 (fun D x p h1 h2 h3 => (h D x p h1 h2 h3).2.2.2) hsc hx hm)⟩

/-- (D9), the node `fork`: `Pool.LeR.fork`. -/
theorem fork {P Qf : T.Fml}
    {κ κ' : (thrSigF 𝔸 T.Fml I.sig).R ⟨.inr .fork, (P, Qf)⟩ → T.Tr X}
    (hs : Pool.ValidRuns I.Mt T.sem Q Sp D
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ) p)
    (hs' : Pool.ValidRuns I.Mt T.sem Q Sp D
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ') p)
    (hchild : ∀ a ∉ D, ∀ pc pp, pc ∈ T.sem P → Join pc pp p →
      PoolRelRuns T (fun _ => ∅) (fun _ => T.sem Qf) (insert a D) (κ (Sum.inr PUnit.unit))
        (κ' (Sum.inr PUnit.unit)) pc)
    (hparent : ∀ a ∉ D, ∀ pc pp pp', pc ∈ T.sem P → Join pc pp p → Join pp (hdl W a Qf) pp' →
      PoolRelRuns T Q Sp (insert a D) (κ (Sum.inl a)) (κ' (Sum.inl a)) pp') :
    PoolRelRuns T Q Sp D (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ)
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ') p :=
  ⟨hs, hs',
    Pool.LeR.fork hW1 hM hEt hIt T.sem_smul (validRuns_any hs) (validRuns_any hs')
      (fun a ha pc pp h1 h2 => (hchild a ha pc pp h1 h2).2.2.1)
      (fun a ha pc pp pp' h1 h2 h3 => (hparent a ha pc pp pp' h1 h2 h3).2.2.1),
    Pool.LeR.fork hW1 hM hEt hIt T.sem_smul (validRuns_any hs') (validRuns_any hs)
      (fun a ha pc pp h1 h2 => (hchild a ha pc pp h1 h2).2.2.2)
      (fun a ha pc pp pp' h1 h2 h3 => (hparent a ha pc pp pp' h1 h2 h3).2.2.2)⟩

omit hM hIt in
/-- Names that the trees, the part and the postcondition do not have are forgotten:
`Pool.ValidRuns.forget_const`, `Pool.ValidRuns.names` and `Pool.EquivR.forget`. -/
theorem forget {Q₀ : Set (X × Part 𝔸 W T.Fml)} {s : Finset 𝔸}
    (hQ : Supports (↑D : Set 𝔸) Q₀) (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c')
    (h : PoolRelRuns T (fun _ => Q₀) (fun _ => ∅) (D ∪ s) c c' p) :
    PoolRelRuns T (Machine.namesPost Q₀) (fun _ => ∅) D c c' p := by
  have s1 : Pool.ValidRuns I.Mt T.sem (Machine.namesPost Q₀) (fun _ => ∅) D c p :=
    (Pool.ValidRuns.forget_const hW1 hEt T.sem_smul hc hQ (supports_emptyParts _) h.1).names hW1
  have s2 : Pool.ValidRuns I.Mt T.sem (Machine.namesPost Q₀) (fun _ => ∅) D c' p :=
    (Pool.ValidRuns.forget_const hW1 hEt T.sem_smul hc' hQ (supports_emptyParts _) h.2.1).names hW1
  exact ⟨s1, s2, Pool.EquivR.forget hW1 hEt T.sem_smul (validRuns_any s1) (validRuns_any s2)
    h.2.2⟩

end Fields

end RunCong.Proofs

end SSA.Designated.SC
