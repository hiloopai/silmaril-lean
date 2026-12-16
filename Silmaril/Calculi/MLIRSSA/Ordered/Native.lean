module

public import Silmaril.Calculi.MLIRSSA.Ordered.Thms
public import Silmaril.Calculi.SSABridge.Relational.Thms
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Native

/-!
# Validation in Neel Krishnaswami's relation model and the earlier λSSA

Both source outcomes are finite native returns. The state is an ordinary
value. The native ambient instruction state is unit.
-/

@[expose] public section

namespace Silmaril.MLIRSSA.Ordered

open Silmaril.Calculi.SSABridge
open Silmaril.SSA.RVSDG (Dialect)
open Isotope (Value)

variable {V : Type} {D : Dialect.{0,0} V PUnit} (M : Model D) {g : Scope V} {b : Row V}

/-- Compare whole relations, even when the returned row is empty. -/
theorem relational_satisfaction (c d : Block D g b) :
    (interpretation M).interp (lower c) = (interpretation M).interp (lower d) ↔ run M c = run M d :=
  Proofs.interp_iff M c d

/-- A proof in the binary equational theory suffices in *every* ordered model. -/
theorem validate {c d : Block D g b} (h : SSA.Eqv (lower c).up (lower d).up) :
    run M c = run M d := by
  have e := (interpretation M).sound h
  erw [SSA.Interp.interp_up, SSA.Interp.interp_up, ← SSA.Interp.interp_pure, ← SSA.Interp.interp_pure] at e
  exact (relational_satisfaction M c d).1 e

def region (c : Block D g b) : Isotope.LambdaSSA.Region (Op (sig D)) := toRegion (lower c)

theorem region_typed (c : Block D g b) :
    (region c).HasType [typeCode (B := (sig D).Base) (frame g)] [typeCode (outcome b)] :=
  toRegion_typed (lower c)

def Returns (env : Env M g) (s : M.State) (r : Isotope.LambdaSSA.Region (Op (sig D)))
    (l : Nat) (v : Value (Relational.Atom (interpretation M))) : Prop :=
  Isotope.LambdaSSA.Semantics.Region.Eval (Relational.step (interpretation M))
    (Isotope.Morphism.SSAIter.envOfBound (Relational.environment (interpretation M) [frame g]
      (.unit, (env, s)))) r () l v ()

/-- Exactly one label and packed outcome are possible. This also excludes
malformed native outputs for any well-typed source input. -/
theorem returns_iff (c : Block D g b) (env : Env M g) (s : M.State)
    (l : Nat) (v : Value (Relational.Atom (interpretation M))) :
    Returns M env s (region c) l v ↔
      l = 0 ∧ Relational.pack (interpretation M) (outcome b) (encode (run M c env s)) = v :=
  Proofs.returns M c env s l v

theorem region_satisfaction (c d : Block D g b) :
    (∀ (env : Env M g) s l v, Returns M env s (region c) l v ↔ Returns M env s (region d) l v) ↔
      run M c = run M d := by
  erw [← relational_satisfaction, Relational.interp_eq_iff]
  exact ⟨fun h ⟨_, env, s⟩ => h env s, fun h env s => h (.unit, (env, s))⟩

end Silmaril.MLIRSSA.Ordered
