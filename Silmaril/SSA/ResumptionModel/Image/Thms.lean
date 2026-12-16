module

public import Silmaril.SSA.ResumptionModel.Image.Defs
import Silmaril.Proofs.SSA.ResumptionModel.Image

public section

namespace Silmaril.SSA.ResumptionModel

open _root_.SSA _root_.SSA.Nom
universe u
variable {𝔸 Fml X Y Z P L J : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
  [Nominal 𝔸 Fml] [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 P] [Nominal 𝔸 L]

variable {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {W : Type u} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W}

/-- Choose a distinguishing test for each pair and kernel that admits one. -/
theorem exists_separating (M : Machine 𝔸 S W) (Fml X : Type u) [Nominal 𝔸 Fml] [Nominal 𝔸 X] :
    ∃ (J : Type u) (e : J → Test 𝔸 W), Separates M Fml X e :=
  Proofs.exists_separating M Fml X

variable (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
  (e : J → Test 𝔸 W)

theorem quotient_commutes : Commutes (threadSystem Fml X e M)
    (classSystem Fml X hE hI hW e) (quotientMap hE hI hW) :=
  Proofs.quotient_commutes hE hI hW e

/-- No homomorphism on the quotient can identify different classes. -/
theorem classSystem_simple (he : Separates M Fml X e)
    (B : System (unrestricted (testProfile S e) Fml X))
    (f : Arrow 𝔸 (Classes hE hI hW Fml X) B.Y)
    (hf : Commutes (classSystem Fml X hE hI hW e) B f) : Function.Injective f :=
  Proofs.classSystem_simple hE hI hW e he B f hf

/-- The thread quotient embeds in a bounded final carrier. The embedding's
range is exactly the denotations of threads, and its kernel there is precisely bisimulation. -/
theorem exists_image (he : Separates M Fml X e) :
    ∃ B : System (unrestricted (testProfile S e) Fml X), IsFinal B ∧
      ∃ f : Arrow 𝔸 (Classes hE hI hW Fml X) B.Y,
        Commutes (classSystem Fml X hE hI hW e) B f ∧ Function.Injective f ∧
        Commutes (threadSystem Fml X e M) B (f.comp (quotientMap hE hI hW)) ∧
        Set.range f = Set.range (f.comp (quotientMap hE hI hW)) ∧
        ∀ a b : Threads 𝔸 Fml S X,
          f (quotientMap hE hI hW a) = f (quotientMap hE hI hW b) ↔ M.Bisim a.1 b.1 :=
  Proofs.exists_image hE hI hW e he

end Silmaril.SSA.ResumptionModel
