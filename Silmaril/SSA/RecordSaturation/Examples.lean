module

public import Silmaril.SSA.RecordSaturation.Heap.Thms
public import Silmaril.SSA.RecordSaturation.Names.Thms
public import Silmaril.SSA.RecordSaturation.Pure.Thms

/-! # Clients of the three public headers for the base record equations -/

public section

namespace SSA.RecordSaturation

open Ref SSA.Std BaseRuleRepair HeapTypicality
open Silmaril.SSA.AssertionCompleteness (realize)
open Silmaril.SSA.AssertionFlowcharts.Nested (Pure PureEffects)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
    {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k}

-- The standard effect table supports pure control at refined exits.
example {t u : RTm (model N) Γ l (.lab k)} (ht : Pure t) (hu : Pure u)
    (dt : Der (specs N) (effects N) (.lab .part L t (M.set .none)))
    (du : Der (specs N) (effects N) (.lab .part L u (M.set .none))) (eq : EqLab L t u M) :
    Der (specs N) (effects N) (.eqLab L t u M) := by
  have g : PureEffects (effects N) := 
    ⟨fun _ => rfl, fun _ _ => rfl, fun _ => ⟨fun h => ⟨h, h⟩, fun h => ⟨h, h⟩, fun h => ⟨h, h⟩⟩⟩
  exact (pure_complete g ht hu dt du eq.2.2).equation

-- Hide an address in a record with two pointer-bearing arguments.
private abbrev Loc : sig.Ty := .base .loc
private abbrev Entries : sig.LTy := .prod (.arr Loc) (.arr (.base .val))

example {B : LTyR (model N) (Loc :: Γ) Entries} {r s : Lbl sig Γ l Entries}
    (hr : Straight r) (hs : Straight s)
    (d : TypedEquation (specs N) (effects N) L.wk (realize (model N) r).wk (realize (model N) s).wk B) :
    Der (specs N) (effects N) (.eqLab L (realize (model N) r) (realize (model N) s) B.ex) :=
  (heap_ex hr hs d).equation

-- A meet counterexample would also obstruct existential hiding of a stored value.
example (h : MeetFailure N Γ) : SingleFailure N Γ (.base .val) := by
  obtain ⟨_, _, _, _, _, _, _, d, e, f⟩ := h
  by_contra no
  exact f.fails (meet_of_value no d e).equation

end SSA.RecordSaturation
