module

public import Silmaril.SSA.Refinement.Guarded.Model.Defs
import Silmaril.SSA.Refinement.Context.Resume.Thms
import Silmaril.SSA.Refinement.Context.Loop.Thms
import Silmaril.SSA.Refinement.NoFault.Bridge.Fork.Thms
import Silmaril.SSA.Refinement.Reorder.Structural.Thms

/-!
Adapted from Krishnaswami’s `SC/Conc/EqPool` at `146c6de8`.

**Neel Krishnaswami**, *ssa-v2*, concurrent refinement §§4.3, 4.12 at
`865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Interpreted

open _root_.SSA.Ref
open _root_.SSA.Interpreted.SC Nom SepAlg Refinement
open scoped Pointwise ProdAlg

namespace Ref.Guarded

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation}

namespace Proofs

section Fields

variable {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c c' c'' : T.Tr X}
  {p : Part 𝔸 W T.Fml}

variable (hW1 : NomSepAlg.W1 𝔸 W) (hM : ∀ a, I.Mt.PersAct a) (hEt : I.Mt.Equivariant)
  (hIt : I.Mt.NoInvent)

include hW1 hM hEt hIt

theorem bind {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W T.Fml)} {sd : Finset 𝔸}
    {d d' : X → T.Tr Y} (hQ : Monotone Q) (hSp : Monotone Sp)
    (hd : FunSupports (↑sd : Set 𝔸) d) (hd' : FunSupports (↑sd : Set 𝔸) d') (hsd : sd ⊆ D)
    (hc : Rel T Q (fun _ => ∅) D c c' p)
    (hk : ∀ D' x p', D ⊆ D' → Supports (↑D' : Set 𝔸) (Tree.ret x : T.Tr X) → (x, p') ∈ Q D' →
      Rel T Q' Sp D' (d x) (d' x) p') :
    Rel T Q' Sp D (Tree.bind c d) (Tree.bind c' d') p := by
  have hcS : I.Mt.SafeDRev T.sem Q Sp D c p :=
    hc.1.conseq (fun _ => subset_rfl) fun _ => Set.empty_subset _
  have hcS' : I.Mt.SafeDRev T.sem Q Sp D c' p :=
    hc.2.1.conseq (fun _ => subset_rfl) fun _ => Set.empty_subset _
  have s11 : I.Mt.SafeDRev T.sem Q' Sp D (Tree.bind c d) p :=
    Machine.SafeDRev.bind hd hsd hcS fun D' x p' h1 h2 h3 => (hk D' x p' h1 h2 h3).1
  have s12 : I.Mt.SafeDRev T.sem Q' Sp D (Tree.bind c d') p :=
    Machine.SafeDRev.bind hd' hsd hcS fun D' x p' h1 h2 h3 => (hk D' x p' h1 h2 h3).2.1
  have s22 : I.Mt.SafeDRev T.sem Q' Sp D (Tree.bind c' d') p :=
    Machine.SafeDRev.bind hd' hsd hcS' fun D' x p' h1 h2 h3 => (hk D' x p' h1 h2 h3).2.1
  -- Change the continuation first. Both orders use the same typed
  -- intermediate pool, so composition requires no inference of safety
  -- from the equality of observable endpoints.
  have a := NoFault.Domain.of_safe (safeD_univ s11)
  have b := NoFault.Domain.of_safe (safeD_univ s12)
  have e := NoFault.Domain.of_safe (safeD_univ s22)
  have pre : NoFault.EquivS I.Mt T.sem Sp D c c' p :=
    ⟨NoFault.Order.weaken hc.2.2.1 subset_rfl (Finset.Subset.refl _) (fun _ => Set.empty_subset _),
      NoFault.Order.weaken hc.2.2.2 subset_rfl (Finset.Subset.refl _) (fun _ => Set.empty_subset _)⟩
  have k : NoFault.EquivS I.Mt T.sem Sp D (Tree.bind c d) (Tree.bind c d') p :=
    ⟨Context.bind_right hW1 hM hEt hIt T.sem_smul (fun _ _ h => hQ h) (fun _ _ h => hSp h)
        hcS a b (fun D' x p' h1 h2 h3 => (hk D' x p' h1 h2 h3).2.2.1),
      Context.bind_right hW1 hM hEt hIt T.sem_smul (fun _ _ h => hQ h) (fun _ _ h => hSp h)
        hcS b a (fun D' x p' h1 h2 h3 => (hk D' x p' h1 h2 h3).2.2.2)⟩
  exact ⟨s11, s22, k.trans
    ⟨Context.bind_left hW1 hM hEt hIt T.sem_smul hd' hsd pre.1 b e,
      Context.bind_left hW1 hM hEt hIt T.sem_smul hd' hsd pre.2 e b⟩⟩

theorem fork {P Qf : T.Fml}
    {κ κ' : (thrSigF 𝔸 T.Fml I.sig).R ⟨.inr .fork, (P, Qf)⟩ → T.Tr X}
    (hs : I.Mt.SafeDRev T.sem Q Sp D
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ) p)
    (hs' : I.Mt.SafeDRev T.sem Q Sp D
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ') p)
    (hchild : ∀ a ∉ D, ∀ pc pp, pc ∈ T.sem P → Join pc pp p →
      Rel T (fun _ => ∅) (fun _ => T.sem Qf) (insert a D) (κ (Sum.inr PUnit.unit))
        (κ' (Sum.inr PUnit.unit)) pc)
    (hparent : ∀ a ∉ D, ∀ pc pp pp', pc ∈ T.sem P → Join pc pp p → Join pp (hdl W a Qf) pp' →
      Rel T Q Sp (insert a D) (κ (Sum.inl a)) (κ' (Sum.inl a)) pp') :
    Rel T Q Sp D (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ)
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) κ') p :=
  ⟨hs, hs',
    NoFault.LeS.fork hW1 hM hEt hIt T.sem_smul
      (NoFault.Domain.of_safe (safeD_univ hs)) (NoFault.Domain.of_safe (safeD_univ hs'))
      (fun a ha pc pp h1 h2 => (hchild a ha pc pp h1 h2).2.2.1)
      (fun a ha pc pp pp' h1 h2 h3 => (hparent a ha pc pp pp' h1 h2 h3).2.2.1),
    NoFault.LeS.fork hW1 hM hEt hIt T.sem_smul
      (NoFault.Domain.of_safe (safeD_univ hs')) (NoFault.Domain.of_safe (safeD_univ hs))
      (fun a ha pc pp h1 h2 => (hchild a ha pc pp h1 h2).2.2.2)
      (fun a ha pc pp pp' h1 h2 h3 => (hparent a ha pc pp pp' h1 h2 h3).2.2.2)⟩

omit hM hEt hIt in
theorem frame {f pf : Part 𝔸 W T.Fml} (h : Rel T Q (fun _ => ∅) D c c' p)
    (hj : Join p f pf) : Rel T (Machine.framePostD Q f) (fun _ => ∅) D c c' pf :=
  ⟨(h.1.frame hj).conseq (fun _ => subset_rfl) fun _ _ hy => by
      obtain ⟨_, _, hp⟩ := hy
      exact hp.elim,
    (h.2.1.frame hj).conseq (fun _ => subset_rfl) fun _ _ hy => by
      obtain ⟨_, _, hp⟩ := hy
      exact hp.elim,
    Reorder.frame hW1 T.sem_smul h.2.2.1 hj,
    Reorder.frame hW1 T.sem_smul h.2.2.2 hj⟩

omit hM hIt in
theorem forget {Q₀ : Set (X × Part 𝔸 W T.Fml)} {s : Finset 𝔸}
    (hQ : Supports (↑D : Set 𝔸) Q₀) (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c') (hp : supp p ⊆ D)
    (h : Rel T (fun _ => Q₀) (fun _ => ∅) (D ∪ s) c c' p) :
    Rel T (Machine.namesPost Q₀) (fun _ => ∅) D c c' p := by
  have s1 : I.Mt.SafeDRev T.sem (Machine.namesPost Q₀) (fun _ => ∅) D c p :=
    (Machine.SafeDRev.forget_names hEt hW1 T.sem_smul hQ (supports_emptyParts _) hc hp h.1).conseq
      (fun _ => subset_rfl) fun _ _ hy => hy.1
  have s2 : I.Mt.SafeDRev T.sem (Machine.namesPost Q₀) (fun _ => ∅) D c' p :=
    (Machine.SafeDRev.forget_names hEt hW1 T.sem_smul hQ (supports_emptyParts _) hc' hp
      h.2.1).conseq (fun _ => subset_rfl) fun _ _ hy => hy.1
  exact ⟨s1, s2, Reorder.forget hW1 hEt T.sem_smul hc hc' h.2.2.1,
    Reorder.forget hW1 hEt T.sem_smul hc' hc h.2.2.2⟩

end Fields

theorem dagger (hW1 : NomSepAlg.W1 𝔸 W) (hM : ∀ a, I.Mt.PersAct a)
    (hEt : I.Mt.Equivariant) (hIt : I.Mt.NoInvent) {X Y : Type} [Nominal 𝔸 X]
    [Nominal 𝔸 Y]
    {Q : Finset 𝔸 → Set (Y × Part 𝔸 W T.Fml)} {J : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    {sc : Finset 𝔸} {c c' : X → T.Tr (Y ⊕ X)} (hJ : Monotone J)
    (hc : FunSupports (↑sc : Set 𝔸) c) (hc' : FunSupports (↑sc : Set 𝔸) c')
    (h : ∀ D x p, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X) → (x, p) ∈ J D →
      Rel T (fun D => sumPost (Q D) (J D)) (fun _ => ∅) D (c x) (c' x) p)
    {D : Finset 𝔸} {x : X} {p : Part 𝔸 W T.Fml} (hsc : sc ⊆ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X)) (hm : (x, p) ∈ J D) :
    Rel T Q (fun _ => ∅) D (Tree.dagger c x) (Tree.dagger c' x) p := by
  have hu : ∀ {e : X → T.Tr (Y ⊕ X)} {D x p},
      I.Mt.SafeDRev T.sem (fun D => sumPost (Q D) (J D)) (fun _ => ∅) D (e x) p →
      I.Mt.SafeDRev T.sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (e x) p :=
    fun hs => hs.conseq (fun _ y hy => by
      obtain ⟨y | x, p'⟩ := y
      · exact trivial
      · exact hy) fun _ => subset_rfl
  exact ⟨Machine.SafeDRev.dagger hc (fun D x p h1 h2 h3 => (h D x p h1 h2 h3).1) hsc hx hm,
    Machine.SafeDRev.dagger hc' (fun D x p h1 h2 h3 => (h D x p h1 h2 h3).2.1) hsc hx hm,
    Context.dagger_equiv hW1 hM hEt hIt T.sem_smul hJ hc hc'
      (fun D x p h1 h2 h3 => hu (h D x p h1 h2 h3).1)
      (fun D x p h1 h2 h3 => hu (h D x p h1 h2 h3).2.1)
      (fun D x p h1 h2 h3 => (h D x p h1 h2 h3).2.2) hsc hx hm⟩

end Proofs

end Ref.Guarded

end SSA.Interpreted
