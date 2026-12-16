module

public import Silmaril.SSA.Refinement.Guarded.Model.Defs
import Silmaril.Proofs.SSA.Refinement.Guarded.Contexts

/-!
# Five observations form a typed SC equality semantics

**Neel Krishnaswami**, *ssa-v2*, concurrent refinement §§4.3, 4.12 at
`865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Interpreted

open _root_.SSA.Ref
open _root_.SSA.Interpreted.SC Nom SepAlg Refinement
open scoped Pointwise ProdAlg

namespace Ref.Guarded

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation}

section Fields

variable {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c c' c'' : T.Tr X}
  {p : Part 𝔸 W T.Fml}

variable (hW1 : NomSepAlg.W1 𝔸 W) (hM : ∀ a, I.Mt.PersAct a) (hEt : I.Mt.Equivariant)
  (hIt : I.Mt.NoInvent)

include hW1 hM hEt hIt

theorem Rel.bind {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W T.Fml)} {sd : Finset 𝔸}
    {d d' : X → T.Tr Y} (hQ : Monotone Q) (hSp : Monotone Sp)
    (hd : FunSupports (↑sd : Set 𝔸) d) (hd' : FunSupports (↑sd : Set 𝔸) d') (hsd : sd ⊆ D)
    (hc : Rel T Q (fun _ => ∅) D c c' p)
    (hk : ∀ D' x p', D ⊆ D' → Supports (↑D' : Set 𝔸) (Tree.ret x : T.Tr X) → (x, p') ∈ Q D' →
      Rel T Q' Sp D' (d x) (d' x) p') :
    Rel T Q' Sp D (Tree.bind c d) (Tree.bind c' d') p :=
  Proofs.bind hW1 hM hEt hIt hQ hSp hd hd' hsd hc hk

theorem Rel.fork {P Qf : T.Fml}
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
  Proofs.fork hW1 hM hEt hIt hs hs' hchild hparent

omit hM hEt hIt in
theorem Rel.frame {f pf : Part 𝔸 W T.Fml} (h : Rel T Q (fun _ => ∅) D c c' p)
    (hj : Join p f pf) : Rel T (Machine.framePostD Q f) (fun _ => ∅) D c c' pf :=
  Proofs.frame hW1 h hj

omit hM hIt in
theorem Rel.forget {Q₀ : Set (X × Part 𝔸 W T.Fml)} {s : Finset 𝔸}
    (hQ : Supports (↑D : Set 𝔸) Q₀) (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c') (hp : supp p ⊆ D)
    (h : Rel T (fun _ => Q₀) (fun _ => ∅) (D ∪ s) c c' p) :
    Rel T (Machine.namesPost Q₀) (fun _ => ∅) D c c' p :=
  Proofs.forget hW1 hEt hQ hc hc' hp h

end Fields

theorem Rel.dagger (hW1 : NomSepAlg.W1 𝔸 W) (hM : ∀ a, I.Mt.PersAct a)
    (hEt : I.Mt.Equivariant) (hIt : I.Mt.NoInvent) {X Y : Type} [Nominal 𝔸 X]
    [Nominal 𝔸 Y]
    {Q : Finset 𝔸 → Set (Y × Part 𝔸 W T.Fml)} {J : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    {sc : Finset 𝔸} {c c' : X → T.Tr (Y ⊕ X)} (hJ : Monotone J)
    (hc : FunSupports (↑sc : Set 𝔸) c) (hc' : FunSupports (↑sc : Set 𝔸) c')
    (h : ∀ D x p, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X) → (x, p) ∈ J D →
      Rel T (fun D => sumPost (Q D) (J D)) (fun _ => ∅) D (c x) (c' x) p)
    {D : Finset 𝔸} {x : X} {p : Part 𝔸 W T.Fml} (hsc : sc ⊆ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : T.Tr X)) (hm : (x, p) ∈ J D) :
    Rel T Q (fun _ => ∅) D (Tree.dagger c x) (Tree.dagger c' x) p :=
  Proofs.dagger hW1 hM hEt hIt hJ hc hc' h hsc hx hm

/-- A concrete instance of Krishnaswami's equality semantics. The
safety fields carry the posts through sequencing, fork and iteration.
No progress assumption is needed for congruence. -/
def model (T : ThrModel I.toInterpretation) (he : I.mach.Equivariant)
    (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 𝔸 W) (act : ∀ a, I.mach.LocalAct a) :
    EqSem T where
  Rel := Rel T
  safe h := h.1
  refl _ _ _ h := ⟨h, h, NoFault.equiv_refl_iff.mpr (NoFault.Domain.of_safe (safeD_univ h))⟩
  symm h := ⟨h.2.1, h.1, h.2.2.symm⟩
  trans h k := ⟨h.1, k.2.1, h.2.2.trans k.2.2⟩
  bind hQ _ hSp hd hd' hsd _ hc hk :=
    Rel.bind hw (Model.mt_persAct act hw) (Model.mt_equivariant he)
      (Model.mt_noInvent hi hw) hQ hSp hd hd' hsd hc hk
  dagger _ hJ hc hc' h _ _ _ hsc hx _ hm :=
    Rel.dagger hw (Model.mt_persAct act hw) (Model.mt_equivariant he)
      (Model.mt_noInvent hi hw) hJ hc hc' h hsc hx hm
  fork _ _ _ hs hs' child parent :=
    Rel.fork hw (Model.mt_persAct act hw) (Model.mt_equivariant he)
      (Model.mt_noInvent hi hw) hs hs' child parent
  frame _ _ h hj := Rel.frame hw h hj
  forget hQ hc hc' hp h := Rel.forget hw (Model.mt_equivariant he) hQ hc hc' hp h

end Ref.Guarded

end SSA.Interpreted
