module

public import Silmaril.SSA.SpawnLaws.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Spawn.Thms

@[expose] public section

namespace Silmaril.SSA.SpawnLaws

universe u

open _root_.SSA Nom Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X X' Y Y' : Type u}

attribute [local instance] Machine.instNominalPUnit

/-- Binary choice between return and a silent back edge. -/
noncomputable def chooseAgain (s : M.Sched) : Tree S.R PUnit.{u+1} :=
  open Classical in
  Tree.dagger (fun _ : PUnit.{u+1} => Tree.node s.ch fun b =>
    Tree.ret (if b = s.l then .inl PUnit.unit else .inr PUnit.unit)) PUnit.unit

/-- One choice with the same return on both sides. -/
noncomputable def chooseOnce (s : M.Sched) : Tree S.R PUnit.{u+1} :=
  Tree.node s.ch fun _ => Tree.ret PUnit.unit

/-- Precision of the shared assertion. A common enclosing part determines
the shared part uniquely. Cancellation then determines the private part. -/
def Precise {V : Type*} [SepAlg V] (J : Set V) : Prop :=
  ∀ ⦃x y a b w⦄, a ∈ J → b ∈ J → SepAlg.Join x a w → SepAlg.Join y b w → a = b

end Silmaril.SSA.SpawnLaws

namespace Silmaril.SSA.SpawnLaws
open _root_.SSA Nom Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}

/-- Refinement of regions up to scheduler choices, including the residual children. -/
def Below (a b : STm I Γ l) : Prop := ∀ γ, I.sch.RLe (a.den γ) (b.den γ)

/-- Semantic equations in the spawn layer. -/
def Equivalent (a b : STm I Γ l) : Prop := Below a b ∧ Below b a

/-- Safety as in Ref.ValidS with a common, possibly nonempty, shared invariant. -/
def Shared (J : Set W) (L : LTyR I Γ l) (s : STm I Γ l) (P : Assn I Γ) : Prop :=
  ∀ γ, ∀ h ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D →
    I.M.Safe J D (s.den γ) h (Machine.spawnPost I.M J fun _ => L.post γ)

end Silmaril.SSA.SpawnLaws
