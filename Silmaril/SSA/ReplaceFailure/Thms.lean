module

public import Silmaril.SSA.ReplaceFailure.Defs
import Silmaril.Proofs.SSA.ReplaceFailure.Failure

/-!
# The specification typing of replacement is independent in the base calculus

New results for Neel Krishnaswami's *ssa-v2* (§§4.1, 4.10 and S7).
The model and grades are standard. The allocation contract is weaker.
See the [appendix](../../../docs/projects/compilers/ssa-v2/comparisons/replace-failure.md).
-/

public section
namespace SSA.ReplaceFailure
open Nom Ref SepAlg BaseStructure

/-- The unit result and the heap are unique at each value of the hidden name. -/
theorem noChoice : NoChoice Q :=
  ⟨fun _ _ _ _ _ h k => h.trans k.symm, fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩

/-- Hiding the extra name leaves exactly the empty heap. -/
theorem hidden_eq : ReplaceEndpoints.hidden Q = .emp := Proofs.hidden

/-- The producer is total, with a nonblocking grade. -/
theorem producer : Der sg E (.reg .tot (.arr U (ReplaceEndpoints.hidden Q) .one) done .emp Fx.one) :=
  Proofs.producer

/-- The separate caller premise of the printed rule, before the name is in scope. -/
theorem caller : Der sg E (.reg .part (K (Γ := [])).wk body
    ((ReplaceEndpoints.hidden Q).star Assn.emp) Fx.detNb) :=
  Proofs.caller

/-- The implementation has the composed grade at the required stoup. -/
theorem implementation : Der sg E (.reg .part K left (Assn.emp.star .emp) (Fx.one.both Fx.detNb)) :=
  ReplaceEndpoints.compose (E := E) (δ := Fx.detNb) producer.forgetReg caller (Fx.le_refl _)

/-- Even changing both grades or the mode cannot type the specification at the empty exit. -/
theorem no_statement (φ ε : Fx) (m : Mode) :
    ¬ Der sg E (.reg m (.arr N .emp φ) right (Assn.emp.star .emp) ε) :=
  Proofs.failure φ ε m

/-- The continuation contains no free variables, even in its assertions. -/
theorem body_ren {Γ Δ : Ctx S} (ρ : Ren Γ Δ) : body.ren ρ = body := Proofs.body_ren ρ

/-- Once a location variable is in scope, even restricting the input to
one environment admitting the empty heap cannot recover the caller typing. -/
theorem no_caller {Γ : Ctx S} (v : Var Γ N) {P : Assn I Γ}
    (γ : I.env Γ) (hp : (emp : W) ∈ P.sat γ) (φ ε : Fx) (m : Mode) :
    ¬ Der sg E (.reg m (.arr N .emp φ) body P ε) := by
  intro d
  obtain ⟨_, _, h, k⟩ := Proofs.necessary d γ emp hp (Proofs.body_hit γ v)
  exact k h

/-- The programs agree on every frame, by the upstream semantic replacement theorem. -/
theorem agree : AgreeReg left right (Assn.emp.star .emp) :=
  AgreeReg.replace Std.equivariant Std.noInvent Heap.w1 (fun x => ⟨x, rfl⟩)
    (Weakening.sound producer) trivial (fun _ _ h _ k => h.trans k.symm) noChoice body

end SSA.ReplaceFailure
