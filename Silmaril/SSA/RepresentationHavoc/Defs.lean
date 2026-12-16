module

public import Silmaril.SSA.Krishnaswami.Ref.Judge.Thms
public import Silmaril.SSA.Krishnaswami.Ref.GhostLaws.Thms

/-!
# Representation havoc in Neel Krishnaswami's λ_lab

New semantic transport for private extensions of an owned heap. See
[the source notice](../../../NOTICES/KrishnaswamiSSA/README.md) and
`notes/lab-assertions.md` §§4.9 and 7 of the pinned development.
-/

@[expose] public section

namespace SSA.Ref.RepresentationHavoc

open Nom SepAlg
noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
    {I : Model 𝔸 S W} {Γ : Ctx S} {A : S.Ty}

variable {l k : S.LTy}

/-- Add an exit-dependent private footprint to a public postcondition.
The effects in the layout descriptor are ignored. -/
def represented : {l : S.LTy} → LTyR I Γ l → LTyR I Γ l → LTyR I Γ l
  | _, .arr A P φ, .arr _ Q _ => .arr A (P.star Q) φ
  | _, .prod L M, .prod D E => .prod (represented L D) (represented M E)
  | _, .top, .top => .top

/-- The ghost family selected by the exit tag and its argument. -/
def family : {l : S.LTy} → LTyR I Γ l → I.env Γ → I.lab l → Fam 𝔸 (I.ty .unit) W
  | _, .arr _ Q _, γ, x => Q.wk.fam (γ, x)
  | _, .prod D _, γ, .inl x => family D γ x
  | _, .prod _ E, γ, .inr x => family E γ x
  | _, .top, _, x => x.elim

/-- An exhale must identify the remainder uniquely, even in a larger heap.
This permits many different private heaps at the same exit. -/
def Precise (D : LTyR I Γ l) : Prop := ∀ γ x, (family D γ x).Determinate

/-- Install an exhale (false) or inhale (true) before each branch of a label. -/
def gate (add : Bool) : {l : S.LTy} → LTyR I Γ l → RTm I Γ k (.lab l) → RTm I Γ k (.lab l)
  | _, .arr _ Q _, t =>
    let r := RTm.app t.wk.wk (.var (.s .z))
    .lam (if add then .inhale .unit Q.wk r else .exhale .unit Q.wk r)
  | _, .prod D E, t => .pair (gate add D (.fst t)) (gate add E (.snd t))
  | _, .top, _ => .top

/-- Havoc of the representation at every exit. Both steps preserve the tag and argument. -/
def eta (D : LTyR I Γ l) : RTm I Γ l (.lab l) :=
  .slet (gate true D .stoup) (gate false D .stoup)

/-- One framed call. Compare raw exits before adding any ghost code.
Forward matching projects each fresh representative. Backward matching covers
every source outcome with some target representative. Bound names may survive. -/
structure Matches (D : LTyR I Γ l) (γ : I.env Γ) (src tgt : I.T (I.lab l)) (u v : W) : Prop where
  safe : ¬ I.M.Faults tgt v
  diverges : I.M.Diverges tgt v ↔ I.M.Diverges src u
  project : ∀ B x v', I.M.ExitsTo tgt v (Res.mk B (x, v')) → Disjoint B (supp γ) →
    ∃ u' b', Join u' b' v' ∧ b' ∈ D.at γ x ∧ I.M.ExitsTo src u (Res.mk B (x, u'))
  cover : ∀ o, I.M.ExitsTo src u o →
    ∃ B x u' b' v', o = Res.mk B (x, u') ∧ Disjoint B (supp γ) ∧ Join u' b' v' ∧
      b' ∈ D.at γ x ∧ I.M.ExitsTo tgt v (Res.mk B (x, v'))

/-- Simulation for one program on every split into public ownership, frame and private heap. -/
def Simulates (P Q : Set W) (D : LTyR I Γ l) (γ : I.env Γ)
    (src tgt : I.T (I.lab l)) : Prop :=
  ∀ h ∈ P, ∀ b ∈ Q, ∀ f u v, Join h f u → Join u b v → Matches D γ src tgt u v

/-- The region obligation, pointwise in environments. -/
def Implements (P Q : Assn I Γ) (D : LTyR I Γ l) (src tgt : RTm I Γ l .reg) : Prop :=
  ∀ γ, Simulates (P.sat γ) (Q.sat γ) D γ (src.den γ) (tgt.den γ)

/-- The label obligation, pointwise in environments and incoming exits. -/
def ImplementsLab (M N : LTyR I Γ k) (D : LTyR I Γ l)
    (src tgt : RTm I Γ l (.lab k)) : Prop :=
  ∀ γ x, Simulates (M.at γ x) (N.at γ x) D γ (src.den γ x) (tgt.den γ x)

/-- A fault-free, nondivergent prefix with one nominal outcome, representable
without private names. This does not assert absence of blocked branches. -/
def Returns {X : Type} [Nominal 𝔸 X] (I : Model 𝔸 S W) (r : I.T X) (u : W)
    (x : X) (v : W) : Prop :=
  I.M.OutIs r u {Res.mk ∅ (x, v)}

/-- Composable sufficient condition for simulation of deterministic prefixes.
The same arbitrary frame survives in both runs. -/
def Tracks {X : Type} [Nominal 𝔸 X] (I : Model 𝔸 S W) (P Q : Set W) (R D : X → Set W)
    (src tgt : I.T X) : Prop :=
  ∀ h ∈ P, ∀ b ∈ Q, ∀ f u v, Join h f u → Join u b v →
    ∃ x h' b' u' v', h' ∈ R x ∧ b' ∈ D x ∧ Join h' f u' ∧ Join u' b' v' ∧
      Returns I src u x u' ∧ Returns I tgt v x v'

end
end SSA.Ref.RepresentationHavoc
