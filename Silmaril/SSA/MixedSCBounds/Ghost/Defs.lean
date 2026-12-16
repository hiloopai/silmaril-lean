module

public import Silmaril.SSA.MixedSCBounds.Pool.Thms
public import Silmaril.SSA.MixedSafety.Stage.Thms

/-! Add the same physical observation as in the mixed RA pool.
No action can inspect protocol resources in either pool. -/

noncomputable section
@[expose] public section
namespace Silmaril.SSA.MixedSCBounds
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg Silmaril.SSA.MixedSafety
open scoped ProdAlg

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  (F : Type) [Nominal 𝔸 F] {I : Type} (El : I → Type) [∀ i, Nominal 𝔸 (El i)]
  (M : Machine 𝔸 (Atomic.asig 𝔸) W) (heap : W → Heap 𝔸)

def observing : Machine 𝔸 (signature 𝔸 F El) W where
  step
    | ⟨.inl k, a⟩, m => M.step ⟨k, a⟩ m
    | ⟨.inr g, a⟩, m => emit ((reply El g a (heap m, emp)).map (fun b => (b, m)))

variable (𝔸) in
abbrev sc := observing F El (strong 𝔸) id

end Silmaril.SSA.MixedSCBounds
