module

public import Silmaril.SSA.ReplaceFailure.Thms

/-! Public clients for the two directions of base S7 at one hidden name. -/

public section
open SSA SSA.Nom SSA.Ref SSA.SepAlg SSA.ReplaceFailure

/-- Valid contracts, every printed side condition, both separate typings and the
implementation typing. No partial specification typing exists at the same exit. -/
example :
    (∀ f, (sg.sp f).Valid (sg.fresh f)) ∧
    E.pred (Γ := []) .nb Fx.one ∧ HeapTypicality.Exact (Assn.emp : Assn I []) ∧
    NoChoice Q ∧ Function.Surjective I.ofName ∧
    Der sg E (.reg .tot (.arr U (ReplaceEndpoints.hidden Q) .one) done .emp Fx.one) ∧
    Der sg E (.reg .part (K (Γ := [])).wk body ((ReplaceEndpoints.hidden Q).star Assn.emp) Fx.detNb) ∧
    (∃ ε, Der sg E (.reg .part K left (Assn.emp.star .emp) ε)) ∧
    ¬ ∃ ε, Der sg E (.reg .part K right (Assn.emp.star .emp) ε) :=
  ⟨BaseStructure.Weakening.specs_valid ℕ, trivial, fun _ _ h _ k => h.trans k.symm,
    noChoice, fun x => ⟨x, rfl⟩, producer, caller, ⟨_, implementation⟩,
    fun ⟨ε, h⟩ => no_statement .one ε .part h⟩

/-- Agreement survives the syntactic separation, even with the stoup grade left free. -/
example (φ ε : Fx) (m : Mode) :
    AgreeReg left right (Assn.emp.star .emp) ∧
    ¬ Der sg E (.reg m (.arr N .emp φ) right (Assn.emp.star .emp) ε) :=
  ⟨agree, no_statement φ ε m⟩

/-- Weaken below the caller's unit argument. Any single empty input suffices. -/
example (P : Assn I [U, N]) (n : ℕ) (h : (emp : W) ∈ P.sat ((.unit, n), .unit)) (ε : Fx) :
    ¬ Der sg E (.reg .part K ((body (Γ := [U])).ren Ren.wk.lift) P ε) := by
  rw [body_ren]
  exact no_caller (.s .z) _ h .one ε .part
