module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEq.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Conc.EqSem.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqTEq.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

@[expose] public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

/-- Equality at a type, at postconditions that are monotone in the names known. -/
def _root_.SSA.Interpreted.SC.TEqMono (T : ThrModel I.toInterpretation) {X : Type} [Nominal 𝔸 X]
    (Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml))
    (Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)) (D : Finset 𝔸) (c c' : T.Tr X)
    (p : Part 𝔸 W T.Fml) : Prop :=
  Monotone Q ∧ Monotone Sp ∧ I.Mt.TEqRev T.sem Q Sp D c c' p

variable {T : ThrModel I.toInterpretation}

section Fields

variable {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c c' c'' : T.Tr X}
  {p : Part 𝔸 W T.Fml}

theorem _root_.SSA.Interpreted.SC.TEqMono.safe (h : TEqMono T Q Sp D c c' p) : I.Mt.SafeDRev T.sem Q Sp D c p :=
  h.2.2.unfold.safe

/-- (D8) -/
theorem _root_.SSA.Interpreted.SC.TEqMono.symm (h : TEqMono T Q Sp D c c' p) : TEqMono T Q Sp D c' c p :=
  ⟨h.1, h.2.1, h.2.2.symm⟩

variable (hEt : I.Mt.Equivariant) (hIt : I.Mt.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hIt hW1 in
/-- (D8), `TEq.refl` -/
theorem _root_.SSA.Interpreted.SC.TEqMono.refl (hQ : Monotone Q) (hSp : Monotone Sp) (hp : supp p ⊆ D)
    (h : I.Mt.SafeDRev T.sem Q Sp D c p) : TEqMono T Q Sp D c c p :=
  ⟨hQ, hSp, Machine.TEqRev.refl hIt hW1 hQ hSp hp h⟩

include hEt hIt hW1 in
/-- (D8), `TEq.trans` -/
theorem _root_.SSA.Interpreted.SC.TEqMono.trans (h : TEqMono T Q Sp D c c' p) (h' : TEqMono T Q Sp D c' c'' p) :
    TEqMono T Q Sp D c c'' p :=
  ⟨h.1, h.2.1, Machine.TEqRev.trans hEt hIt hW1 T.sem_smul h.1 h.2.1
    h.2.2 h'.2.2⟩

include hEt hIt hW1 in
/-- (D9), sequencing: `TEq.bind`. -/
theorem _root_.SSA.Interpreted.SC.TEqMono.bind {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W T.Fml)} {sd : Finset 𝔸}
    {d d' : X → T.Tr Y} (hQ' : Monotone Q') (hSp : Monotone Sp)
    (hd : FunSupports (↑sd : Set 𝔸) d) (hd' : FunSupports (↑sd : Set 𝔸) d') (hsd : sd ⊆ D)
    (hc : TEqMono T Q (fun _ => ∅) D c c' p)
    (hk : ∀ D' x p', D ⊆ D' → Supports (↑D' : Set 𝔸) (Tree.ret x : T.Tr X) → (x, p') ∈ Q D' →
      TEqMono T Q' Sp D' (d x) (d' x) p') :
    TEqMono T Q' Sp D (Tree.bind c d) (Tree.bind c' d') p :=
  ⟨hQ', hSp, Machine.TEqRev.bind hEt hIt hW1 hc.1 hQ' hSp hd hd' hsd
    (hc.2.2.weaken subset_rfl (fun _ _ h => hc.1 h) fun _ _ _ _ h => h.elim)
    fun D' x p' h1 h2 _ h3 => (hk D' x p' h1 h2 h3).2.2⟩

end Fields

end Ref

end SSA.Interpreted
