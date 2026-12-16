module

public import Silmaril.SSA.RestrictiveExits.Refill.Defs
public import Silmaril.SSA.ContextsComparison.Motion.Thms
import Silmaril.Proofs.SSA.RestrictiveExits.Refill.Separate

/-!
# Which §4.8 response equations follow without thread laws?

New separation results about Neel Krishnaswami's *ssa-v2*.
See [the guide](../../../../docs/projects/compilers/ssa-havoc-independence.md)
for the pinned claims, proof method and limits.
-/

public section
namespace SSA.HavocIndependence

open Ref SSA.Std HavocDerivations
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)

theorem precise (n : Size) :
    ∀ γ, (((part (𝔸 := 𝔸) n).wk (A := .unit)).fam γ).Determinate :=
  Arguments.precise n

theorem entails (a : Instruction) :
    (initial a).Entails (((specs 𝔸).sp a.code).preAt a.arg a.ghost) :=
  Arguments.entails a

theorem inhabited (n : Size) (a : Instruction) :
    ∃ γ, ((entry (𝔸 := 𝔸) n a).sat γ).Nonempty :=
  HeapTest.Refill.Scene.entry_exists n a

theorem typed (n : Size) (a : Instruction) (p : Placement) :
    D (.reg .part (exit n a) (program n a p) (entry n a) Fx.none) :=
  Arguments.typed n a p

/-- The comparisons specified by §4.8 hold for typed trees and open pools. -/
theorem semantics (n : Size) (a : Instruction) (p : Placement)
    (k : p = .both ∨ (p = .before ∧ a ≠ .free)) :
    TEqAt (exit (𝔸 := 𝔸) n a) (program n a p) (program n a .after) (entry n a) ∧
    PoolEqAt (program (𝔸 := 𝔸) n a p) (program n a .after) (entry n a) :=
  Arguments.semantics n a p k

/-- A single cell suffices against exchange, even if the exit assertion is weakened. -/
theorem no_exchange (n : Size) (a : Instruction)
    (L : LTyR (thr 𝔸).parts Γ (.arr (sig.etrg a.code))) :
    ¬ D (.eqReg false L (program n a .before) (program n a .after) (entry n a)) :=
  HeapTest.Refill.Scene.no_inner n a .before (.inl rfl) L

/-- Two cells suffice against absorption. This includes free. -/
theorem no_past (a : Instruction) (L : LTyR (thr 𝔸).parts Γ (.arr (sig.etrg a.code))) :
    ¬ D (.eqReg false L (program .two a .both) (program .two a .after) (entry .two a)) :=
  HeapTest.Refill.Scene.no_inner .two a .both (.inr ⟨rfl, rfl⟩) L

/-- On the two test predicates inner absorption holds exactly in the smaller case. -/
theorem past_iff (n : Size) (a : Instruction) :
    D (.eqReg false (exit n a) (program n a .both) (program n a .after) (entry n a)) ↔ n = .one := by
  cases n
  · exact ⟨fun _ => rfl, fun _ => Arguments.cell_past false a⟩
  · exact ⟨fun d => (no_past a _ d).elim, fun h => by cases h⟩

end SSA.HavocIndependence
