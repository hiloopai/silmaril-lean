module

public import Silmaril.SSA.RAInterference.Exact.Defs
import Silmaril.Proofs.SSA.RAInterference.Synthesis

/-! Uninterrupted tests for interrupted operational evaluations with
arbitrary alternation. New Silmaril proofs for *ssa-v2* §9.5. -/

@[expose] public section

namespace SSA.RAInterference

open RADKL RARelease.Sequence

variable {n : ℕ} {V X : Type} {t : Trace n V} {x : X} {p q : Prog n V X}

/-- Exact paths are special cases of placements. -/
theorem Executes.placed (r : Executes t.last x p t.first t.steps) :
    Placed t.last x p t.first t.steps := Proofs.executes_placed r

/-- One uninterrupted evaluation suffices to test a particular path
against *any* specification. Its opening history may differ from the
one in the trace. The initial view and returned value are unchanged. -/
theorem exact_test (ok : t.Valid) (r : Executes t.last x p t.first t.steps) :
    ∃ F U W, ValidMem F ∧ Down F t.first ∧ Run p F t.first U W x ∧
      ∀ q, Run q F t.first U W x → Placed t.last x q t.first t.steps :=
  Proofs.exact_test r ok

/-- With exact publication by the implementation, the conclusion holds
even in the concrete model. Interference may affect any key. -/
theorem matches_interrupted (ref : Matches p q) (ok : t.Valid)
    (r : Executes t.last x p t.first t.steps) : q.concrete t x := by
  obtain ⟨F, U, W, vf, down, ev, replay⟩ := exact_test ok r
  exact concrete_iff.mpr ⟨ok, replay q (ref F _ U W x vf down ev)⟩

end SSA.RAInterference
