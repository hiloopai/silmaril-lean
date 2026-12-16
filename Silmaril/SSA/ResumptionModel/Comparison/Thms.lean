module

public import Silmaril.SSA.ResumptionModel.Comparison.Defs
import Silmaril.Proofs.SSA.ResumptionModel.Comparison

/-! The comparison uses Krishnaswami's lifting and reflection of runs through a pure bind. -/

public section

namespace Silmaril.SSA.ResumptionModel

open _root_.SSA _root_.SSA.Nom
universe u
variable {𝔸 Fml X Y : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml]
  [Nominal 𝔸 X] [Nominal 𝔸 Y] {S : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {W : Type u} [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)

/-- The commuting square for the actual projection of threads onto their classes. -/
theorem out_quotient (t : Threads 𝔸 Fml S X) (i : Test 𝔸 W) :
    out hE hI hW (quotientMap hE hI hW t) i =
      mapObs (Head.map (quotientMap hE hI hW)) (first M t i) :=
  Proofs.out_quotient hE hI hW t i

include hE hI hW in
/-- Every equivariant identification stable under the full family of tests is a bisimulation. -/
theorem bisim_of_kernel (f : Arrow 𝔸 (Threads 𝔸 Fml S X) Y)
    (hf : ∀ s t, f s = f t → ∀ i, mapObs (Head.map f) (first M s i) =
      mapObs (Head.map f) (first M t i)) {s t : Threads 𝔸 Fml S X} (h : f s = f t) :
    M.Bisim s.1 t.1 :=
  Proofs.bisim_of_kernel hE hI hW f hf h

/-- Joint injectivity over the fitting tests. -/
theorem out_injective : Function.Injective (out (X := X) (Fml := Fml) hE hI hW) :=
  Proofs.out_injective hE hI hW

end Silmaril.SSA.ResumptionModel
