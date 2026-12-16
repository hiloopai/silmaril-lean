module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.Valid.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Term.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Safety.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Valid.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

noncomputable section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ}

/-- `Γ | k : L ⊨ r : P`, in the partial mode and with the effect left out.  The names known have
those of the environment and of the part. -/
def CValidReg9BA {l : S.LTy} (L : LTyRD16 T.parts Γ l) (r : CTm9BA T Γ ξ l .reg) (P : CAssnD16 T Γ) : Prop :=
  ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    SafeAtD16 L γ D (r.den γ) q

/-- `Γ | k : L ⊨ t : M`, in the partial mode and with the effects left out.  The names known have
those of the environment, of the exit and of the part. -/
def CValidLab9BA {l k : S.LTy} (L : LTyRD16 T.parts Γ l) (t : CTm9BA T Γ ξ l (.lab k))
    (M : LTyRD16 T.parts Γ k) : Prop :=
  ∀ (γ : I.env Γ) (e : I.lab k), ∀ q ∈ M.at γ e, ∀ D : Finset 𝔸, supp γ ∪ supp e ⊆ D →
    supp q.1 ⊆ D → SafeAtD16 L γ D (t.den γ e) q

/-! ## SC safety in the partial mode, as a safety relation (notes/concurrent/safety.md 4.1) -/

section Rel

variable {l k k' : S.LTy}

/-- The postcondition of a tree whose part has the obligation token `o`, for any family of sets
of parts of the calculus.  `postD L γ o` is `postP (L.at γ) o`. -/
def postP (Post : PostL T l) (o : Obs) : Set (I.lab l × Part 𝔸 W T.Fml) :=
  {y | ∃ O' : Finset ℕ, ((y.2, o.set O') : LPart 𝔸 W T.Fml) ∈ Post y.1}

theorem postP_set (Post : PostL T l) (o : Obs) (O : Finset ℕ) :
    postP Post (o.set O) = postP Post o := by
  ext y
  show (∃ O', _) ↔ ∃ O', _
  simp only [Obs.set_set]

theorem supports_postP {s : Finset 𝔸} {Post : PostL T l} (h : PostSupp s Post) (o : Obs) :
    Supports (↑s : Set 𝔸) (postP Post o) :=
  supports_set fun π hπ y ⟨O', hy⟩ => ⟨O', h π hπ y.1 _ hy⟩

/-- SC safety in the partial mode, for any postcondition: `SafeAt L γ D c q` is
`SafeP (L.at γ) D c q`. -/
def SafeP (Post : PostL T l) (D : Finset 𝔸) (c : T.Tr (I.lab l)) (q : LPart 𝔸 W T.Fml) : Prop :=
  I.Mt.SafeDRev T.sem (fun _ => postP Post q.2) (fun _ => ∅) D c q.1

variable (T) in
/-- **The safety relation of SC in the partial mode**: a holding is a part of the calculus. -/
def scPart : SafeRel T where
  Rs := LPart 𝔸 W T.Fml
  er := id
  Kn D q := supp q.1 ⊆ D
  safe := SafeP

end Rel

end Ref

end SSA
