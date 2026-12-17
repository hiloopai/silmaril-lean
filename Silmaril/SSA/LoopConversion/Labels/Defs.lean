module

public import Silmaril.SSA.LoopConversion.Finite
public import Silmaril.SSA.KrishnaswamiPoolOrders.Compatibility.Orders.Thms
public import Silmaril.SSA.Refinement.UniformDer.Local.Thms

/-!
# Changing a label by a silent model computation

Neel Krishnaswami, *ssa-v2*, `notes/concurrent/ghost.md` lines 237–265
and 315–331 at `40205948d21147ae5b2b42aff969102051e0c930`.
New sufficient conditions for the designated calculus. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section
namespace SSA.LoopConversion.Labels

open Nom SepAlg Machine Designated.SC Designated.Ref
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

/-- The base denotation of a label. For a local label its thread lift
recovers the entire label, even when the computation is infinite. -/
noncomputable def base (t : CTm T Γ ξ l (.lab k)) (γ : I.env Γ) (x : I.lab k) : I.T (I.lab l) :=
  Tree.exits (t.den γ x)

/-- Project an admitted input to the base state. Tokens and obligations
at an actual entry can be arbitrary. -/
def Owned (J : LTyR T.parts Γ k) (γ : I.env Γ) (x : I.lab k) (w : W) : Prop :=
  ∃ τ o, ((w, τ), o) ∈ J.at γ x

/-- No thread formers. All model actions preserve the footprint. -/
def Private (t : CTm T Γ ξ l (.lab k)) : Prop :=
  t.Local ∧ ∀ γ x, Acts (StableAct I.Mt) (base t γ x)

/-- The full nominal outcome, including the owned state, is unique.
For a body the unique outcome is allowed to be divergence. -/
def Single (J : LTyR T.parts Γ k) (t : CTm T Γ ξ l (.lab k)) : Prop :=
  ∀ γ x w, Owned J γ x w → I.Mt.OneOut (base t γ x) w

/-- At each admitted entry there are only finitely many pairs of results
and final states with empty binders. A private label binds no names. -/
def FiniteResults (J : LTyR T.parts Γ k) (t : CTm T Γ ξ l (.lab k)) : Prop :=
  ∀ γ x w, Owned J γ x w → {p : I.lab l × W | I.Mt.Exits (base t γ x) w ∅ p.1 p.2}.Finite

end SSA.LoopConversion.Labels
