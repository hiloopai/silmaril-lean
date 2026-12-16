module

public import Silmaril.SSA.ContextsComparison.Opaque.Defs
import Silmaril.Proofs.SSA.ContextsComparison.Opaque.Failure
import Silmaril.Proofs.SSA.ContextsComparison.Opaque.Parameters

/-!
# Typed contexts need not have pinned representatives even up to scheduler outcomes

Neel Krishnaswami's P4 and P6 apply to programs made by the safe
formers. These new results refute uniform observational representation
of all typed contexts by those programs in the parametric calculus.
See the concurrent context comparison and `NOTICES/KrishnaswamiSSA`.
-/

public section

noncomputable section

namespace SSA.ContextsComparison.Opaque

open Nom Ref SepAlg
open scoped ProdAlg

/-! ## Model and admissible entry -/

theorem joined : Join red blue both := Proofs.joined

theorem names (w : World) : supp (𝔸 := ℤ) w = ∅ := Proofs.names w

/-- The initial environment is empty. The caller owns red and has the
usual top-level obligation with empty lockset. -/
theorem entry : (piece red, on) ∈ (input []).sat () := .inl rfl

theorem w1 : NomSepAlg.W1 ℤ World := Proofs.w1

theorem w2 : NomSepAlg.W2 ℤ World := Proofs.w2

theorem precise (φ : threads.Fml) : Precise threads.sem φ := Proofs.precise φ

theorem local_actions (a : (actSigOf Std.sig I.base).Act) : I.mach.LocalAct a :=
  Proofs.local_actions a

theorem equivariant : I.mach.Equivariant := Proofs.equivariant

theorem noInvent : I.mach.NoInvent := Proofs.noInvent

/-- Reuse the standard effect algebra with conservative base instruction grades. -/
def effects : CEffAlg threads := Proofs.effects

theorem specs_valid (f : Std.sig.EOp) : (specs.sp f).Valid (specs.fresh f) :=
  Proofs.specs_valid f

/-! ## A typed loop, its hole and its closed behavior -/

theorem typed_on (Sg : Specs I) (E : CEffAlg threads) (Ax : CAx threads)
    {R : CRule → Prop} (h : R .stoup) :
    CCtxDer Sg E Ax R label (input args) (.reg done loop (input [])) :=
  Proofs.typed_on Sg E Ax h

/-- Exact coverage when the program is constructed on semantic region
fillings, which cannot consult the obligation. -/
theorem covered : ContextHoles.Covers label (input args) id (.reg done loop (input [])) :=
  Proofs.covered

theorem typed_region (Sg : Specs I) (E : CEffAlg threads) (Ax : CAx threads) (a b : Bool) :
    CDer Sg E Ax (.reg .part label (region a b) (input args) (E.join E.one E.one)) :=
  Proofs.typed_region Sg E Ax a b

theorem valid (a b : Bool) : CValidReg label (region a b) (input args) :=
  Proofs.valid a b

/-- Every reply is allowed with either resource. The pin existentially
quantifies the exit lockset in `postD`. -/
theorem posted (γ : I.env args) (x : I.lab exits) (U : Finset ℕ) :
    (x, piece red) ∈ postD label γ (.obs ⊤ U) ∧
    (x, piece blue) ∈ postD label γ (.obs ⊤ U) :=
  Proofs.posted γ x U

theorem no_common_token (γ : I.env args) :
    ¬ ∃ o, piece red ∈ contract.pre .unit (γ, o) ∧ piece blue ∈ contract.pre .unit (γ, o) :=
  Proofs.no_common_token γ

/-- Exact P6 outcome sets. The inner `none` is divergence. -/
theorem out_loop (a b : Bool) :
    closed ((loop.plug (region a b)).den ()) =
      if a && b then some {some (Res.mk ∅ ((), both))} else some {none} :=
  Proofs.out_loop a b

/-! ## Arbitrary non-stopping pinned programs -/

/-- If a safe program can return with the advancing, exiting region,
one argument at the allowed token suffices to keep a return possible.
Neither the program's result type nor its return postcondition is fixed. -/
theorem one_argument {X : Type} [Nominal ℤ X] {Φ : Fills → threads.Tr X}
    {Q : Finset ℤ → Set (X × Piece)} {D : Finset ℤ}
    (hc : Pool.Holed I.Mt threads.sem contract Φ Q (fun _ => ∅) D (piece red))
    (h : HasExit (Φ (regFill (region true true)))) :
    ∃ γ, ∀ r, Pool.Fill.Has I.Mt threads.sem contract ∅ r →
      regFill (region true true) .unit (γ, on) = r .unit (γ, on) → HasExit (Φ r) :=
  Proofs.one_argument hc h

/-- Each candidate fails on at least one of three syntactic substitutions,
in the same closed state. Arbitrary known names and return postconditions
are allowed. -/
theorem obstruction {Φ : Fills → threads.Tr Unit} {Q : Finset ℤ → Set (Unit × Piece)}
    {D : Finset ℤ} (hc : Pool.Holed I.Mt threads.sem contract Φ Q (fun _ => ∅) D (piece red)) :
    ∃ a b, (a || b) = true ∧
      closed (Φ (regFill (region a b))) ≠ closed ((loop.plug (region a b)).den ()) :=
  Proofs.obstruction hc

/-- No representative even if agreement is required only on valid
syntactic regions with one common partial typing and effect. -/
theorem no_typed_representation (Sg : Specs I) (E : CEffAlg threads) (Ax : CAx threads) :
    ¬ ∃ Φ Q D, Pool.Holed I.Mt threads.sem contract Φ Q (fun _ => ∅) D (piece red) ∧
      ∀ r : CTm threads args exits .reg,
        CDer Sg E Ax (.reg .part label r (input args) (E.join E.one E.one)) →
        CValidReg label r (input args) →
        closed (Φ (regFill r)) = closed ((loop.plug r).den ()) :=
  Proofs.no_typed_representation Sg E Ax

/-- Refutation at the original hole type and one admissible entry,
also for the uniform semantic formulation. -/
theorem no_representative (D : Finset ℤ) :
    ¬ ∃ Φ, Observed.Represents label (input args) loop done () on D red Φ :=
  Proofs.no_representative D

end SSA.ContextsComparison.Opaque
