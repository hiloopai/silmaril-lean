module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.CohProjection.Defs
import Silmaril.Cerberus.Bmc.Cat.Thms
import Silmaril.Cerberus.Bmc.Cat.Program.Cached.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.CohProjection

open Cat (vertices SimpleExpr Matrix)

private theorem vertex_mem (a : V) : a ∈ vertices Branch.Rows := List.mem_ofFn.mpr ⟨a,rfl⟩

theorem cellsProof (q : Comparison) (ok : q.check = true) (a b : V)
    (ha : q.env.active a = true) (hb : q.env.active b = true) :
    q.hb a b = q.sourceHb a b ∧ q.eco a b = q.sourceEco a b := by
  simp only [Comparison.check, Bool.and_eq_true] at ok
  have cells := ok.1
  have h := List.all_eq_true.mp (List.all_eq_true.mp cells a (vertex_mem a)) b (vertex_mem b)
  simpa [ha, hb] using h

private theorem diag (q : Comparison) (ok : q.check = true) (a : V) :
    q.roots a = true ∧ bad q.env q.hb q.eco a = false := by
  simp only [Comparison.check, Bool.and_eq_true] at ok
  have h := List.all_eq_true.mp ok.2 a (vertex_mem a)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have eq := h.2
  rw [h.1] at eq
  refine ⟨h.1, ?_⟩
  cases v : bad q.env q.hb q.eco a
  · rfl
  · rw [v] at eq
    contradiction

private theorem noBad (q : Comparison) (ok : q.check = true) (a : V) :
    bad q.env q.sourceHb q.sourceEco a = false := by
  cases ha : q.env.active a with
  | false => simp [bad, Matrix.guard, ha]
  | true =>
    have h := (diag q ok a).2
    simp only [bad, Matrix.guard, expression, SimpleExpr.eval, id_eq, ha, Bool.true_and] at h ⊢
    rw [← h]
    apply List.any_congr rfl
    intro b
    cases hb : q.env.active b with
    | false => simp
    | true =>
      rw [(cellsProof q ok a b ha hb).1, (cellsProof q ok b a hb ha).2]

private theorem matrixEq (c : CatSource.Capture) (g : Projected.Execution) (t : Table)
    (r : HbProjection.Readouts) (q : Comparison) (h : prepare c g t r = some q) :
    Cat.RC11.matrix q.env "hb" = q.sourceHb ∧ Cat.RC11.matrix q.env "eco" = q.sourceEco := by
  simp only [prepare, bind, Option.bind_eq_some_iff] at h
  obtain ⟨η, _, eco, _, bs, hbs, hhb, hh, heco, he, bits, _, formed⟩ := h
  cases formed
  cases hb : Cat.Cached.evalBindings η Cat.RC11.program with
  | error err => simp [hb, Except.toOption] at hbs
  | ok out =>
    rw [hb] at hbs
    change some out = some bs at hbs
    cases hbs
    simp [Cat.RC11.matrix, ← Cat.Cached.evalBindings_eq, hb, Except.toOption, hh, he]

/-- Truth of the six installed diagonals and accepted source/installed binding
comparisons give the actual source `hb ; eco` irreflexivity condition. -/
theorem coherenceProof (c : CatSource.Capture) (g : Projected.Execution) (t : Table)
    (r : HbProjection.Readouts) (q : Comparison) (built : prepare c g t r = some q)
    (ok : q.check = true) (a : V) : ¬ (Cat.RC11.coherence q.env).Holds a a := by
  have matrices := matrixEq c g t r q built
  have eq := noBad q ok a
  unfold Cat.RC11.coherence
  rw [matrices.1, matrices.2]
  change ¬ bad q.env q.sourceHb q.sourceEco a = true
  rw [eq]
  decide

variable {tc : TypedBranch.Capture} {o : Observations} {first : Nat} {u : Upstream} {es : List Emission}
  {k : Certificate tc o first u es} {d : Dependencies.Capture} {g : GuardBinding.Capture}
  {sa : Dependencies.StaticActivity k d g} {m : MemoryAssertions.Capture} {rf : ExactRf.Capture}

theorem factsProof (l : ExactRf.Linked sa m rf) (c : CatSource.Capture) (en : Enumerator.Capture)
    (it : Enumerator.Iteration) (s : Slice) (i : Inputs) (t : Table) (r : HbProjection.Readouts)
    (q : Comparison) (built : prepare c i.graph t r = some q)
    (ok : check l c en it s i t r = true) :
    HbProjection.check l (CatSource.EcoRows.hbView c) (hbEnumerator c en) it s i t r id = true ∧
    q.check = true := by
  simp only [check, built, Bool.and_eq_true] at ok
  exact ⟨ok.1.2, ok.2⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.CohProjection
