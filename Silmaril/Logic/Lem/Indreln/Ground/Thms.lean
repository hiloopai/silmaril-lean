module

public import Silmaril.Logic.Lem.Indreln.Ground.Defs
public import Silmaril.Logic.Lem.Indreln.Thms
public import Silmaril.Semantics.SOS.Thms
import Silmaril.Proofs.Logic.Lem.Indreln.Ground

/-! # Ground rule derivations characterize the simultaneous least predicates -/

public section

namespace Silmaril.Logic.Lem.Indreln

open Core Silmaril.Semantics

variable {T : TypeModel} {F : Fragment} {n m d : Nat} {σ : Signature n m} {Γ : Ctx n d}
  (M : Model F) (δ : TyEnv n)

theorem Premise.supports_iff (p : Premise F σ Γ) (ρ : Env δ Γ) (X : Relations T σ δ) :
    p.holds M δ X ρ ↔ ∃ js, p.supports M δ ρ js ∧ ∀ j ∈ js, j.holds X :=
  Proofs.supports_iff M δ p ρ X

variable (B : Block F σ)

theorem Block.immediate_iff (X : Relations T σ δ) (j : Fact T σ δ) :
    SOS.immediate (B.ground M δ) (fun a => a.holds X) j ↔
      j.holds (consequences M δ B.ruleSet X) :=
  Proofs.immediate_iff M δ B X j

theorem Block.derives_iff (j : Fact T σ δ) :
    SOS.Derives (B.ground M δ) j ↔ j.holds (B.denotes M δ) :=
  Proofs.derives_iff M δ B j

end Silmaril.Logic.Lem.Indreln
