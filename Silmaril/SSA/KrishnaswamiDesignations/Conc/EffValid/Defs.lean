module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EffValid.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Valid.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EffValid.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ}

/-- The predicates on segments of the three predicates of effects, with their laws. -/
structure _root_.SSA.Designated.SC.EffSem (I : Model 𝔸 𝒟 W) where
  /-- `Ψ_π` -/
  Ψ : Pred → I.Mt.SegPred
  /-- each has the laws -/
  laws : ∀ π, I.Mt.SegLaws (Ψ π)
  /-- each is equivariant, and names can be forgotten -/
  names : ∀ π, I.Mt.SegNames (Ψ π)
  /-- an end of a read-only segment is at the state of the entry -/
  ro_end : ∀ {Z : Type} [Nominal 𝔸 Z] {D D' : Finset 𝔸} {c : Tree I.sig.R Z} {h h' : W} {z : Z},
    Ψ .ro Z D c h → Supports (↑D : Set 𝔸) c → supp h ⊆ D → I.Mt.SegEnd D c h D' z h' → h' = h

/-- The postcondition of the effect clause: the exits at the labels whose effect has `π`.  For
`ro` the obligation token at the exit is the one at the entry: a read-only region ends with the
part that it started with, and the token is a component of the part. -/
def postE {l : S.LTy} (L : LTyR T.parts Γ l) (γ : I.env Γ) (o : Obs) (π : Pred) :
    Set (I.lab l × Part 𝔸 W T.Fml) :=
  {y | (∃ O' : Finset ℕ, ((y.2, o.set O') : LPart 𝔸 W T.Fml) ∈ L.at γ y.1 ∧
    (π = .ro → o.set O' = o)) ∧ (L.fx y.1).has π}

variable (Es : EffSem I)

/-- The tree `c` is `π`-safe with the part of `q`, knowing `D`, for the exits of `L` at the labels
whose effect has `π`. -/
def _root_.SSA.Designated.SC.EffAt (π : Pred) {l : S.LTy} (L : LTyR T.parts Γ l) (γ : I.env Γ) (D : Finset 𝔸)
    (c : T.Tr (I.lab l)) (q : LPart 𝔸 W T.Fml) : Prop :=
  I.Mt.PiSafeRev T.sem (Es.Ψ π) (thrGen π) (fun _ => postE L γ q.2 π) (fun _ => ∅) D c q.1

/-- The effect clause of `Γ | k : L ⊨ r : P ! δ`. -/
def _root_.SSA.Designated.SC.CEffReg {l : S.LTy} (L : LTyR T.parts Γ l) (r : CTm T Γ ξ l .reg) (P : CAssn T Γ)
    (δ : Fx) :
    Prop :=
  ∀ π : Pred, δ.has π → ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D →
    supp q.1 ⊆ D → EffAt Es π L γ D (r.den γ) q

/-- The effect clause of `Γ | k : L ⊨ t : M`: at each exit of `M`, with the effect of the exit. -/
def _root_.SSA.Designated.SC.CEffLab {l k : S.LTy} (L : LTyR T.parts Γ l) (t : CTm T Γ ξ l (.lab k))
    (M : LTyR T.parts Γ k) : Prop :=
  ∀ (π : Pred) (γ : I.env Γ) (e : I.lab k), (M.fx e).has π → ∀ q ∈ M.at γ e, ∀ D : Finset 𝔸,
    supp γ ∪ supp e ⊆ D → supp q.1 ⊆ D → EffAt Es π L γ D (t.den γ e) q

end Ref

end SSA.Designated
