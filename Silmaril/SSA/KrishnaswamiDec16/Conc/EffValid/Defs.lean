module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EffValid.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Valid.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EffValid.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S}

/-- The predicates on segments of the three predicates of effects, with their laws. -/
structure EffSemD16 (I : ModelD16 𝔸 S W) where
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
def postED16 {l : S.LTy} (L : LTyRD16 T.parts Γ l) (γ : I.env Γ) (o : Obs) (π : Pred) :
    Set (I.lab l × Part 𝔸 W T.Fml) :=
  {y | (∃ O' : Finset ℕ, ((y.2, o.set O') : LPart 𝔸 W T.Fml) ∈ L.at γ y.1 ∧
    (π = .ro → o.set O' = o)) ∧ (L.fx y.1).has π}

variable (Es : EffSemD16 I)

/-- The tree `c` is `π`-safe with the part of `q`, knowing `D`, for the exits of `L` at the labels
whose effect has `π`. -/
def EffAtD16 (π : Pred) {l : S.LTy} (L : LTyRD16 T.parts Γ l) (γ : I.env Γ) (D : Finset 𝔸)
    (c : T.Tr (I.lab l)) (q : LPart 𝔸 W T.Fml) : Prop :=
  I.Mt.PiSafeRev T.sem (Es.Ψ π) (thrGen π) (fun _ => postED16 L γ q.2 π) (fun _ => ∅) D c q.1

/-- The effect clause of `Γ | k : L ⊨ r : P ! δ`. -/
def CEffRegD16 {l : S.LTy} (L : LTyRD16 T.parts Γ l) (r : CTmD16 T Γ l .reg) (P : CAssnD16 T Γ) (δ : Fx) :
    Prop :=
  ∀ π : Pred, δ.has π → ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D →
    supp q.1 ⊆ D → EffAtD16 Es π L γ D (r.den γ) q

/-- The effect clause of `Γ | k : L ⊨ t : M`: at each exit of `M`, with the effect of the exit. -/
def CEffLabD16 {l k : S.LTy} (L : LTyRD16 T.parts Γ l) (t : CTmD16 T Γ l (.lab k))
    (M : LTyRD16 T.parts Γ k) : Prop :=
  ∀ (π : Pred) (γ : I.env Γ) (e : I.lab k), (M.fx e).has π → ∀ q ∈ M.at γ e, ∀ D : Finset 𝔸,
    supp γ ∪ supp e ⊆ D → supp q.1 ⊆ D → EffAtD16 Es π L γ D (t.den γ e) q

end Ref

end SSA
