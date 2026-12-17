module

public import Silmaril.SSA.Refinement.ExternalCuts.Defs
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.UnitPred.Thms

/-!
# A typed half-lock fork

Neel Krishnaswami's ssa-v2 example (N1) supplies the lock formula, obligation,
precondition and child code. The fork and the silent back edges below are new.
-/

@[expose] public section

namespace SSA.ExternalCuts.HalfLock

open Designated.Ref Designated.SC Designated.SC.Std
open SSA.Std (SBase sigD16)
open Nom
open scoped ProdAlg

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- A lock and the location guarded by its invariant. -/
abbrev context : Ctx sigD16 := [Ty.base SBase.lck, Ty.base SBase.loc]

/-- The lock designated by the first variable of the region. -/
def lockName (γ : (model 𝔸).env context) : 𝔸 :=
  (thr 𝔸).lckN.nm ((model 𝔸).val (Tm.var .z) γ)

/-- Regions at the interface of (N1). -/
abbrev Code (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :=
  CTm (thr 𝔸) context (Comp.all9BA _) (.arr .unit) .reg

/-- A label that immediately takes its own back edge. -/
def spin {Γ : Ctx sigD16} {ξ : Comp Γ} : CTm (thr 𝔸) Γ ξ (.arr .unit) (.lab (.arr .unit)) :=
  .fix .stoup (.snd .stoup)

/-- Give the child the half share. It loops after `c`; the parent loops with the handle. -/
def spawn (c : Code 𝔸) : Code 𝔸 :=
  .fork halfF halfF (.slet spin c) (.app spin .unit)

/-- The child acquires and releases the shared lock before looping. -/
def waiting : Code 𝔸 := spawn n1L

/-- Both threads loop immediately. -/
def quiet : Code 𝔸 := spawn n1R

/-- The standard demonic choice, implemented by the flip operation. -/
def mixed : Code 𝔸 := CTm.choice waiting quiet

/-- Partial derivability in the revised calculus, excluding both effect casts. -/
abbrev Typed (c : Code 𝔸) (ε : Fx) : Prop :=
  RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => SSA.Ref.CRuleD16.NoEqEffect)
    (.reg .part n1Ty c n1Pre ε)

/-- External generator check on exactly the inputs of the region equation. -/
def CutEffect (π : Pred) (c : Code 𝔸) : Prop :=
  ∀ γ q, q ∈ (n1Pre (𝔸 := 𝔸)).sat γ → ∀ s, supp γ ⊆ s → supp q.1 ⊆ s →
    Generators (model 𝔸).Mt (thr 𝔸).sem (fun _ => ∅) s π (c.den γ) q.1

end

end SSA.ExternalCuts.HalfLock
