module

public import Silmaril.SSA.ResumptionModel.Segments.Thms

/-! # The coalgebra comparison for Neel Krishnaswami's *ssa-v2*, (G4) -/

@[expose] public section

namespace Silmaril.SSA.ResumptionModel

open _root_.SSA _root_.SSA.Nom
universe u
variable {𝔸 Fml X Y : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml]
  [Nominal 𝔸 X] [Nominal 𝔸 Y] {S : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {W : Type u} [NomSepAlg 𝔸 W]

/-- A single fitting observation. The type of *all* such tests lies one universe up. -/
structure Test (𝔸 W : Type u) [DecidableEq 𝔸] [NomSepAlg 𝔸 W] where
  env : Env 𝔸 W
  [act : MulAction (FinPerm 𝔸) env.Q]
  names : Finset 𝔸
  named : env.Named names
  pos : W × env.FsQ
  fits : env.Fits pos.1 pos.2.1

attribute [instance] Test.act

abbrev Test.observation (i : Test 𝔸 W) (Y : Type u) [Nominal 𝔸 Y] :=
  Seg.NObs 𝔸 (W × i.env.FsQ) (i.env.FsQ ⊕ i.env.FsQ) Y

noncomputable def cutTree (t : Threads 𝔸 Fml S X) : FsTree 𝔸 S (Tree.End 𝔸 Fml S X) :=
  ⟨Tree.cut t.1, by obtain ⟨s, hs⟩ := t.2; exact ⟨s, Tree.supports_cut hs⟩⟩

/-- One step of the tree coalgebra. -/
noncomputable def first (M : Machine 𝔸 S W) (t : Threads 𝔸 Fml S X) (i : Test 𝔸 W) :
    i.observation (Head 𝔸 Fml X (Threads 𝔸 Fml S X)) :=
  mapObs project (M.segFam i.env i.names (cutTree t) i.pos)

variable {M : Machine 𝔸 S W} (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)

/-- Use the original quotient carrier. The action on representatives descends by equivariance. -/
def Classes (Fml X : Type u) [Nominal 𝔸 Fml] [Nominal 𝔸 X] := (M.res Fml hE hI hW).T X

noncomputable instance : Nominal 𝔸 (Classes hE hI hW Fml X) where
  smul π := Quotient.map (fun t : Threads 𝔸 Fml S X => π • t)
    (fun _ _ h => Machine.Bisim.smul hE π h)
  one_smul q := by
    obtain ⟨t, rfl⟩ := Machine.toRes_surjective q
    exact congrArg (M.toRes Fml hE hI hW).app (one_smul _ t)
  mul_smul π σ q := by
    obtain ⟨t, rfl⟩ := Machine.toRes_surjective q
    exact congrArg (M.toRes Fml hE hI hW).app (mul_smul π σ t)
  exists_supports q := by
    obtain ⟨t, rfl⟩ := Machine.toRes_surjective q
    exact ⟨supp t, fun π hπ => congrArg (M.toRes Fml hE hI hW).app (supp_supports t π hπ)⟩

noncomputable def quotientMap : Arrow 𝔸 (Threads 𝔸 Fml S X) (Classes hE hI hW Fml X) :=
  ⟨(M.toRes Fml hE hI hW).app, fun _ _ => rfl⟩

/-- Read any representative and send every continuation to its class. -/
noncomputable def out (q : Classes hE hI hW Fml X) (i : Test 𝔸 W) :
    i.observation (Head 𝔸 Fml X (Classes hE hI hW Fml X)) :=
  mapObs (Head.map (quotientMap hE hI hW)) (first M (Classical.choose (Machine.toRes_surjective q)) i)

end Silmaril.SSA.ResumptionModel
