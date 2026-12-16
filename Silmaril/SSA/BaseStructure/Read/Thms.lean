module

public import Silmaril.SSA.BaseStructure.Read.Defs
import Silmaril.Proofs.SSA.BaseStructure.Read.Domain
import Silmaril.Proofs.SSA.BaseStructure.Read.Failure

/-!
# The standard read counterexample for base regions and labels

Neel Krishnaswami, *ssa-v2*, `notes/lab-assertions-theory.md` §1.6.
This base proof adapts Silmaril's concurrent `StoupRead` argument.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-base-structure.md`.
-/

public section

namespace SSA.BaseStructure.Read

open Nom Ref SepAlg
open scoped Pointwise ProdAlg
open Silmaril.SSA.StoupRead (someZero Arg)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Γ Δ : Ctx Std.sig} {l k : Std.sig.LTy} {P : Std.sig.CTy}

variable {𝓔 : EffAlg (Std.model 𝔸)}

theorem admits_ren (t : RTm (Std.model 𝔸) Γ l P) (ρ : Ren Γ Δ)
    (δ : (Std.model 𝔸).env Δ) (x : Arg 𝔸 P) (D : Finset 𝔸) :
    Admits (t.ren ρ) δ x D ↔ Admits t ((Std.model 𝔸).renEnv ρ δ) x D :=
  Proofs.admits_ren t ρ δ x D

theorem admits_wk (t : RTm (Std.model 𝔸) Γ l P) {B : Std.sig.Ty}
    (γ : (Std.model 𝔸).env Γ) (b : (Std.model 𝔸).ty B) (x : Arg 𝔸 P) (D : Finset 𝔸) :
    Admits (t.wk (A := B)) (γ, b) x D ↔ Admits t γ x D :=
  Proofs.admits_wk t γ b x D

theorem necessary {j : Judg (Std.model 𝔸) 𝓔} (d : Der (Std.specs 𝔸) 𝓔 j) : Bound j :=
  Proofs.necessary d

/-- Under the unchanged standard read contract, unrestricted S4 fails even
from two total typings. Neither typing nor equality can certify the result. -/
theorem region_failure (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] : RegionFailure 𝔸 :=
  Proofs.region_failure 𝔸

/-- Abstracting the first region refutes the label version as well. -/
theorem label_failure (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] : LabelFailure 𝔸 :=
  Proofs.label_failure 𝔸

/-- No alternative typing derivation can move the read-only invariant off the active stoup here. -/
theorem active_invariant_needed (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    ∃ (L : LTyR (Std.model 𝔸) [.base .loc] (.arr .unit)) (ε : Fx),
      Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸)
        (.reg .tot L (readObserve (.var .z)) (Std.pt (.var .z) (Std.numT 0)) ε) ∧
      ∀ μ δ, ¬ Scoped (Std.specs 𝔸) (HeapTypicality.effects 𝔸) True
        (.reg μ L (readObserve (.var .z)) (Std.pt (.var .z) (Std.numT 0)) δ) :=
  Proofs.active_invariant_needed 𝔸

end SSA.BaseStructure.Read
