module

public import Silmaril.SSA.Refinement.ExternalCuts.Transfer.Defs
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.LePool.Thms

/-! External cut and run predicates at Neel Krishnaswami's standard region interface. -/

@[expose] public section

namespace SSA.ExternalCuts

open Designated.Ref Designated.SC.Std Nom
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx Std.sigD16}
  {ξ : Comp Γ} {k : Std.sigD16.LTy}

/-- Use precisely the valuation, part and known-name quantifiers of `CEqReg`. -/
def OnInputs (r : CTm (thr 𝔸) Γ ξ k .reg) (P : CAssn (thr 𝔸) Γ)
    (H : Finset 𝔸 → (thr 𝔸).Tr ((model 𝔸).lab k) → Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml → Prop) : Prop :=
  ∀ γ q, q ∈ P.sat γ → ∀ s, supp γ ⊆ s → supp q.1 ⊆ s → H s (r.den γ) q.1

/-- Nonblocking read as absence of joint deadlock. -/
def RegionNb (r : CTm (thr 𝔸) Γ ξ k .reg) (P : CAssn (thr 𝔸) Γ) : Prop :=
  OnInputs r P (NeverStuck (model 𝔸).Mt (thr 𝔸).sem (fun _ => ∅))

/-- The generator requirement at every external node of the region. -/
def RegionCuts (π : Pred) (r : CTm (thr 𝔸) Γ ξ k .reg) (P : CAssn (thr 𝔸) Γ) : Prop :=
  OnInputs r P (fun s => Generators (model 𝔸).Mt (thr 𝔸).sem (fun _ => ∅) s π)

/-- Joint wait tests are available for the forbidden cuts at each input. -/
def RegionExposes (r : CTm (thr 𝔸) Γ ξ k .reg) (P : CAssn (thr 𝔸) Γ) : Prop :=
  OnInputs r P (ExposesWaits (model 𝔸).Mt (thr 𝔸).sem (fun _ => ∅))

end SSA.ExternalCuts
