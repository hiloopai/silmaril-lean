module

public import Silmaril.SSA.SSAClosure.Semantics.Defs
import Silmaril.SSA.Krishnaswami.Lab.Sound.Thms
import Silmaril.Proofs.SSA.SSAClosure.Run

/-! # Correct execution of typed higher-order SSA by ordinary SSA -/

public section

namespace SSA.Closure

open Schema

variable {M : Schema} {Γ : Ctx M.sig} {R : M.T} (I : Runtime M)

theorem capture_eval (E : Ctx M.sig) (ρ : Ren E Γ) (γ : I.ctx Γ) :
    I.model.interpP (capture E ρ).tm γ = I.pack E (I.model.ren ρ γ) :=
  Proofs.capture_eval I E ρ γ

/-- The lexical description of a newly created closure, including its
code identity, even when two sites have identical signatures. -/
theorem Runtime.thaw_close {k : M.Kind} {E : Ctx M.sig} (i : M.Site k E)
    (ρ : Ren E Γ) (γ : I.ctx Γ) :
    I.thaw (I.close i ρ γ) = ⟨E, i, I.model.ren ρ γ⟩ :=
  I.thaw_freeze ⟨E, i, I.model.ren ρ γ⟩

/-- The concrete runtime generates exactly the packet used by
`Program.dispatch_beta` for a known literal. -/
theorem Runtime.request_inject {k : M.Kind} {E : Ctx M.sig} (i : M.Site k E)
    (ρ : Ren E Γ) (a : Tm M.sig .pure Γ (M.arg k)) (γ : I.ctx Γ) :
    I.pop (.request k) (I.close i ρ γ, I.model.interpP a γ) =
      I.model.interpP (inject i (.pair (capture E ρ).tm a)) γ :=
  Proofs.request_inject I i ρ a γ

theorem unpack_eval (E : Ctx M.sig) (v : Tm M.sig .pure Γ (frame E)) (γ : I.ctx Γ) :
    I.model.subst (unpack E v) γ = I.locals E (I.model.interpP v γ) :=
  Proofs.unpack_eval I E v γ

theorem Body.step_iff (b : Body M R Γ) (γ : I.ctx Γ) (v : Outcome I R) :
    outcomes I R v ∈ I.model.interp b.step γ ↔ v ∈ b.eval I γ :=
  Proofs.step_iff I b γ v

/-- One step preserves and reflects both returns and dynamic tail calls.
In particular, the result is independent of the ambient caller context Δ. -/
theorem Program.dispatch_iff (P : Program M Γ R) {Δ : Ctx M.sig} (δ : I.ctx Δ)
    (c : Call M I.ground) (z : Outcome I R) :
    outcomes I R z ∈ I.model.interp (dispatch M.sites P.block) (δ, c.encode) ↔ z ∈ P.next I c :=
  Proofs.dispatch_iff I P δ c z

namespace Program

variable (P : Program M Γ R)

/-- The body sees precisely the creating environment and the new argument. -/
theorem next_close {k : M.Kind} {E Δ : Ctx M.sig} (i : M.Site k E)
    (ρ : Ren E Δ) (δ : I.ctx Δ) (a : I.val (M.arg k)) :
    P.next I (resume (I.close i ρ δ) a) = (P.block i).eval I (I.model.ren ρ δ, a) :=
  Proofs.next_close I P i ρ δ a

/-- Invocation at any other context, even after the creator has returned. -/
theorem dispatch_close {k : M.Kind} {E Δ Ξ : Ctx M.sig} (i : M.Site k E)
    (ρ : Ren E Δ) (δ : I.ctx Δ) (caller : I.ctx Ξ) (a : I.val (M.arg k)) (z : Outcome I R) :
    outcomes I R z ∈ I.model.interp (dispatch M.sites P.block)
      (caller, (resume (I.close i ρ δ) a).encode) ↔
      z ∈ (P.block i).eval I (I.model.ren ρ δ, a) := by
  rw [P.dispatch_iff, P.next_close]

theorem runs_unfold {c : Call M I.ground} {v : I.val R} :
    P.Runs I c v ↔ Sum.inl v ∈ P.next I c ∨
      ∃ c', Sum.inr c' ∈ P.next I c ∧ P.Runs I c' v :=
  Proofs.runs_unfold I P

theorem run_iff {Δ : Ctx M.sig} (δ : I.ctx Δ) (c : Call M I.ground) (v : I.val R) :
    TypeModel.Rel.Run (I.model.interp (dispatch M.sites P.block)) δ c.encode v ↔ P.Runs I c v :=
  Proofs.run_iff I P δ c v

/-- Infinite paths correspond at the tail-loop boundary. The relational
denotation itself records only finite returning runs. -/
theorem infinite_iff (γ : I.ctx Γ) : P.InfiniteLoop I γ ↔ P.Infinite I γ :=
  Proofs.infinite_iff I P γ

theorem term_results (γ : I.ctx Γ) : I.model.interp P.term γ = P.results I γ :=
  Proofs.term_results I P γ

/-- The singleton exit context denotes the coproduct of the empty type
and the return type, so its injection is the right summand. -/
theorem lexical_results (γ : I.ctx Γ) :
    I.model.interpL P.lexical.tr γ = Sum.inr '' P.results I γ :=
  Proofs.lexical_results I P γ

/-- End-to-end soundness and completeness for returning behaviors. -/
theorem ordinary_results
    {D : Ord.TLab P.strict.blocksIface.N → Option (Ord.TLab P.strict.blocksIface.N)}
    (hD : Ord.Flow.Rooted D)
    (d : P.strict.blocksIface.Der (fun _ => True) D Γ P.strict.blocksIface.inpName
      [R] P.strict.blocksIface.exitName none) (γ : I.ctx Γ) :
    I.model.interpL (d.reg P.ordinary).tr γ = Sum.inr '' P.results I γ := by
  rw [I.model.sound_lab (P.ordinary_eqv hD d)]
  exact P.lexical_results I γ

theorem dominator_results (γ : I.ctx Γ) :
    I.model.interpL P.strict.domRegion.direct γ = Sum.inr '' P.results I γ := by
  rw [I.model.sound_lab P.dominators]
  exact P.lexical_results I γ

end Program

end SSA.Closure
