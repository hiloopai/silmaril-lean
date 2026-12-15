module

public import Silmaril.SSA.Krishnaswami.Conc.Valid.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Gen.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PiSafeNames.Thms
public import Silmaril.SSA.Krishnaswami.Thread.SegNames.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EffValid.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The effect clause of the typings with threads (notes/concurrent/model.md 5.12)

The effect clause of `Γ | k : L ⊨ r : P ! δ`: for each predicate `π` of `δ`, the tree of `r` is
`π`-safe with each part of `P`, for the exits of `L` at the labels whose effect has `π`.  It is the
same clause in the two modes.

* `EffSem I`: the three predicates on segments, each with the laws of `Thread/PiSafe.lean`; an end
  of a read-only segment is at the state of the entry.
* `postE L γ o π`: the postcondition of the effect clause: the exits of `postD L γ o` at the labels
  whose effect has `π`.
* `EffAt Es π L γ D c q`: the tree `c` is `π`-safe with the part of `q`, knowing `D`.
* `CEffReg Es L r P δ`, `CEffLab Es L t M`: the effect clause for a region and for a label term.
* `EffAt.names`, `EffAt.bind`, `EffAt.narrow`, `EffAt.frame`.
* The rules that do not step: `CEffLab.stoup`, `fst`, `snd`, `pair`, `top`, `lam`, `sub`, `meet`,
  `narrow`, `frame`, `slet`, `fix`; `CEffReg.app`, `let_`, `letpair`, `case`, `abort`, `conseq`,
  `narrow`, `or`, `bot`, `frame`, `slet`, `subEff`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S}

/-- The predicates on segments of the three predicates of effects, with their laws. -/
structure EffSem (I : Model 𝔸 S W) where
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
def EffAt (π : Pred) {l : S.LTy} (L : LTyR T.parts Γ l) (γ : I.env Γ) (D : Finset 𝔸)
    (c : T.Tr (I.lab l)) (q : LPart 𝔸 W T.Fml) : Prop :=
  I.Mt.PiSafe T.sem (Es.Ψ π) (thrGen π) (fun _ => postE L γ q.2 π) (fun _ => ∅) D c q.1

/-- The effect clause of `Γ | k : L ⊨ r : P ! δ`. -/
def CEffReg {l : S.LTy} (L : LTyR T.parts Γ l) (r : CTm T Γ l .reg) (P : CAssn T Γ) (δ : Fx) :
    Prop :=
  ∀ π : Pred, δ.has π → ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D →
    supp q.1 ⊆ D → EffAt Es π L γ D (r.den γ) q

/-- The effect clause of `Γ | k : L ⊨ t : M`: at each exit of `M`, with the effect of the exit. -/
def CEffLab {l k : S.LTy} (L : LTyR T.parts Γ l) (t : CTm T Γ l (.lab k))
    (M : LTyR T.parts Γ k) : Prop :=
  ∀ (π : Pred) (γ : I.env Γ) (e : I.lab k), (M.fx e).has π → ∀ q ∈ M.at γ e, ∀ D : Finset 𝔸,
    supp γ ∪ supp e ⊆ D → supp q.1 ⊆ D → EffAt Es π L γ D (t.den γ e) q

end Ref

end SSA
