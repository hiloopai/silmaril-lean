module

public import Silmaril.SSA.ResumptionModel.Final.Thms

/-! # Small separating families for Krishnaswami's thread trees -/

@[expose] public section

namespace Silmaril.SSA.ResumptionModel

open _root_.SSA _root_.SSA.Nom
universe u
variable {𝔸 Fml X J : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml]
  [Nominal 𝔸 X] {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {W : Type u} [NomSepAlg 𝔸 W]

/-- Separation must survive *every* equivariant identification of continuations. -/
def Separates (M : Machine 𝔸 S W) (Fml X : Type u) [Nominal 𝔸 Fml] [Nominal 𝔸 X]
    (e : J → Test 𝔸 W) : Prop :=
  ∀ (Y : Type u) [Nominal 𝔸 Y] (f : Arrow 𝔸 (Threads 𝔸 Fml S X) Y) (a b : Threads 𝔸 Fml S X),
    (∀ j, mapObs (Head.map f) (first M a (e j)) = mapObs (Head.map f) (first M b (e j))) →
    ∀ i, mapObs (Head.map f) (first M a i) = mapObs (Head.map f) (first M b i)

def testProfile (S : ActSig.{u}) (e : J → Test 𝔸 W) : Profile 𝔸 where
  I := J
  P j := W × (e j).env.FsQ
  L j := (e j).env.FsQ ⊕ (e j).env.FsQ
  K j := ExitCode 𝔸 S (W × (e j).env.FsQ)

variable {M : Machine 𝔸 S W} (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
  (e : J → Test 𝔸 W) (Fml X)

noncomputable def threadSystem (M : Machine 𝔸 S W) : System (unrestricted (testProfile S e) Fml X) where
  Y := Threads 𝔸 Fml S X
  next t j := first M t (e j)
  bound t j := bounded_map _ (bounded_segFam M (e j).env (e j).names (cutTree t) (e j).pos)
  legal _ := trivial

noncomputable def classSystem : System (unrestricted (testProfile S e) Fml X) where
  Y := Classes hE hI hW Fml X
  next q j := out hE hI hW q (e j)
  bound q j := bounded_out hE hI hW q (e j)
  legal _ := trivial

end Silmaril.SSA.ResumptionModel
