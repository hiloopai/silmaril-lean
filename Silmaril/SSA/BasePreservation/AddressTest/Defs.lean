module

public import Silmaril.SSA.BasePreservation.CallDomain.Thms
public import Silmaril.SSA.BasePreservation.Endpoints.Thms

/-!
# Local support for base substitution

New S2 results for Neel Krishnaswami's *ssa-v2*. See `NOTICES/KrishnaswamiSSA`.
The signature, five contracts and empty equation table are unchanged.
-/

@[expose] public section
noncomputable section

namespace SSA.BasePreservation.AddressTest
open Nom Ref SSA.Std BaseStructure Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig}

/-- Names visible after reindexing that the old code need not avoid. -/
def extra (σ : Subst Γ Δ) (δ : (model N).env Δ) : Finset N :=
  supp δ \ supp ((model N).substEnv σ δ)

/-- The restriction is an empty frame, enabled only at selected environments. -/
def Within (k : ℕ) (σ : Subst Γ Δ) (U : Assn (model N) Δ) : Prop :=
  U.Entails .emp ∧ ∀ δ, SepAlg.emp ∈ U.sat δ → (extra σ δ).card ≤ k

/-- Transport the terms and assertions, and carry the same test on every entry and exit. -/
def restrict (j : Site.J N) : Subst (ctx j) Δ → Assn (model N) Δ → Site.J N :=
  match j with
  | .reg μ L r P ε => fun σ U => .reg μ ((L.substS σ).star U) (r.subst σ) ((P.substS σ).star U) ε
  | .lab μ L t M => fun σ U => .lab μ ((L.substS σ).star U) (t.subst σ) ((M.substS σ).star U)
  | .eqReg L r t P => fun σ U => .eqReg ((L.substS σ).star U) (r.subst σ) (t.subst σ) ((P.substS σ).star U)
  | .eqLab L t u M => fun σ U => .eqLab ((L.substS σ).star U) (t.subst σ) (u.subst σ) ((M.substS σ).star U)

end SSA.BasePreservation.AddressTest
