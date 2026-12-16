module

public import Silmaril.SSA.AlgebraicSimulation.Institution
import Silmaril.Proofs.SSA.AlgebraicSimulation.Lifting

/-! Local certificates, observation composition and the SSA first-exit
and progress consequences. See docs/ssa/algebraic-simulation.md. -/

public section
namespace Silmaril.SSA.AlgebraicSimulation
open Silmaril.Semantics.Region Silmaril.SSA.ControlFlow

variable {A B C O E L K : Type} {d : Machine A E O} {e : Machine B E O}
  {R : A → B → Prop} {rank : A → Nat} {s : State A E O} {t : State B E O}

/-- Glue independently established local obligations. Each successor may
enter a different part. The rank must be common across part boundaries. -/
theorem Certificate.of_parts {J : Type} (part : J → A → B → Prop)
    (localStep : ∀ j a b, part j a b → ∀ log, ∃ k,
      Related (fun x y => ∃ i, part i x y) (d.tick (.inl (a, log)))
        (e.advance k (.inl (b, log))) ∧
      (0 < k ∨ height rank (d.tick (.inl (a, log))) < rank a)) :
    Certificate d e (fun x y => ∃ j, part j x y) rank :=
  fun a b ⟨j, h⟩ => localStep j a b h

theorem Certificate.align_source (c : Certificate d e R rank) (h : Related R s t) (n : Nat) :
    ∃ k, Related R (d.advance n s) (e.advance k t) :=
  Proofs.SSA.AlgebraicSimulation.align_source c h n

/-- Matched target positions are cofinal, including on infinite runs. -/
theorem Certificate.align_target (c : Certificate d e R rank) (h : Related R s t) (n : Nat) :
    ∃ m k, n ≤ k ∧ Related R (d.advance m s) (e.advance k t) :=
  Proofs.SSA.AlgebraicSimulation.align_target c h n

theorem Certificate.lift (c : Certificate d e R rank) (h : Related R s t) :
    Simulates d e s t :=
  Proofs.SSA.AlgebraicSimulation.lift c h

/-- A common finite exit suffices, even with different step budgets. -/
theorem Simulates.of_exit {z : O × List E} (h : d.observes s (.exit z))
    (j : e.observes t (.exit z)) : Simulates d e s t :=
  Proofs.SSA.AlgebraicSimulation.of_exit h j

/-- Distinct finite results or traces refute simulation. -/

theorem Simulates.exit_eq {z y : O × List E} (same : Simulates d e s t)
    (left : d.observes s (.exit z)) (right : e.observes t (.exit y)) : z = y :=
  Sum.inr.inj ((Proofs.SSA.AlgebraicSimulation.observes_of_exit left (.exit y)).mp
    ((same (.exit y)).mpr right))

theorem Simulates.trans {f : Machine C E O} {u : State C E O}
    (h : Simulates d e s t) (j : Simulates e f t u) : Simulates d f s u :=
  fun q => (h q).trans (j q)

theorem Machine.run_iff (d : Machine A E O) (label : A → L) (n : Nat)
    (p : A × List E) (z : O × List E) :
    (d.driver label).run n p = some z ↔ d.advance n (.inl p) = .inr z :=
  Proofs.SSA.AlgebraicSimulation.run_iff d label n p z

theorem Machine.exit_iff (d : Machine A E O) (label : A → L)
    (p : A × List E) (z : O × List E) :
    FirstExit (d.driver label).system Driver.internal (.inl p) [] (.inr z) ↔
      d.observes (.inl p) (.exit z) :=
  Proofs.SSA.AlgebraicSimulation.exit_iff d label p z

theorem Machine.finishes_iff (d : Machine A E O) (label : A → L) (p : A × List E) :
    Finishes (d.driver label).system Driver.internal (.inl p) ↔
      ∃ z, d.observes (.inl p) (.exit z) :=
  Proofs.SSA.AlgebraicSimulation.finishes_iff d label p

/-- Totality rules out stuck packets. This fails for partial drivers. -/
theorem Machine.diverges_iff (d : Machine A E O) (label : A → L) (p : A × List E) :
    Diverges (d.driver label).system Driver.internal (.inl p) ↔
      ¬ Finishes (d.driver label).system Driver.internal (.inl p) :=
  Proofs.SSA.AlgebraicSimulation.diverges_iff d label p

variable {S : Signature} {I W : Type} {M : Model S W E}
  {φ : Sentence S I W O} {i : I} {w : W}

/-- Discharge the entry obligation only on inputs satisfying the guard. -/
theorem Holds.of_certificate {rel : φ.source.Live → φ.target.Live → Prop}
    {r : φ.source.Live → Nat}
    (c : Certificate (φ.source.machine M) (φ.target.machine M) rel r)
    (entry : ∀ i w, φ.guard i w → rel (φ.source.enter i, w) (φ.target.enter i, w)) :
    Holds M φ :=
  fun i w h => c.lift ⟨entry i w h, rfl⟩

/-- Chain comparisons through the same middle region, under the
intersection of their input guards. -/
theorem Holds.trans {g h k : CFG S I W O} {p q : I → W → Prop}
    (left : Holds M ⟨p, g, h⟩) (right : Holds M ⟨q, h, k⟩) :
    Holds M ⟨fun i w => p i w ∧ q i w, g, k⟩ :=
  fun i w a => (left i w a.1).trans (right i w a.2)

theorem Holds.firstExit (h : Holds M φ) (admit : φ.guard i w) (z : O × List E) :
    FirstExit (φ.source.driver M).system Driver.internal (φ.source.start i w) [] (.inr z) ↔
      FirstExit (φ.target.driver M).system Driver.internal (φ.target.start i w) [] (.inr z) := by
  unfold CFG.driver CFG.start
  rw [Machine.exit_iff, Machine.exit_iff]
  exact h i w admit (.exit z)

theorem Holds.finishes (h : Holds M φ) (admit : φ.guard i w) :
    Finishes (φ.source.driver M).system Driver.internal (φ.source.start i w) ↔
      Finishes (φ.target.driver M).system Driver.internal (φ.target.start i w) := by
  unfold CFG.driver CFG.start
  rw [Machine.finishes_iff, Machine.finishes_iff]
  exact exists_congr fun z => h i w admit (.exit z)

theorem Holds.diverges (h : Holds M φ) (admit : φ.guard i w) :
    Diverges (φ.source.driver M).system Driver.internal (φ.source.start i w) ↔
      Diverges (φ.target.driver M).system Driver.internal (φ.target.start i w) := by
  unfold CFG.driver CFG.start
  rw [Machine.diverges_iff, Machine.diverges_iff]
  exact not_congr (h.finishes admit)

/-- Replace a pure computation under the same continuation, including
when the continuation performs ordered effects. -/
theorem Code.compute_congr {X Y : Type} {a b : Term S.pure I Y}
    (k : Y → Code S.pure S.ordered X) (eq : a.eval M.pure i = b.eval M.pure i) :
    (Code.compute a i k).eval M.pure M.ordered w =
      (Code.compute b i k).eval M.pure M.ordered w := by
  simp [Code.eval, eq]

/-- Lift pointwise body equality through the whole CFG, including loops.
For invariants limited to reachable packets, use `Holds.of_certificate`. -/
theorem Holds.of_block_eq (g : CFG S I W O)
    (body : Jump g.Packet → Code S.pure S.ordered (Jump g.Packet ⊕ g.Boundary))
    (eq : ∀ j w, (g.block j).eval M.pure M.ordered w = (body j).eval M.pure M.ordered w) :
    Holds M ⟨fun _ _ => True, g, g.withBlock body⟩ := by
  have same : g.machine M = (g.withBlock body).machine M := by simp [CFG.machine, CFG.withBlock, eq]
  intro i w _ q
  rw [same]; rfl

/-- Pointwise equalities need only hold in this model on the guarded domain. -/
theorem Holds.of_pointwise {a b : Term S.pure I O} {p : I → W → Prop}
    (eq : ∀ i w, p i w → a.eval M.pure i = b.eval M.pure i) :
    Holds M ⟨p, .returnTerm a, .returnTerm b⟩ := by
  intro i w h
  refine Simulates.of_exit (z := (a.eval M.pure i, [])) ⟨1, rfl⟩ ?_
  rw [eq i w h]; exact ⟨1, rfl⟩

theorem Holds.of_law (law : Equation S.pure) (declared : S.laws law) :
    Holds M ⟨fun i _ => law.guard i, .returnTerm law.lhs, .returnTerm law.rhs⟩ :=
  Holds.of_pointwise fun i _ h => M.lawful law declared i h

end Silmaril.SSA.AlgebraicSimulation
