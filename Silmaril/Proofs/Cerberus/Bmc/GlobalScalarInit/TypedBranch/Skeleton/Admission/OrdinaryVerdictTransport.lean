module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Transport.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Thms
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.CohProjection.Transport.Thms
import Silmaril.Cerberus.Bmc.Cat.Program.Cached.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts

open Cat

private theorem vertexMem {n : Nat} (a : Fin n) : a ∈ vertices n := List.mem_ofFn.mpr ⟨a,rfl⟩

private theorem namedCell (o : Operands) (r : HbProjection.Readouts) (η : Env Branch.Rows)
    (ok : bindingCheck o r η = true) (key : String) (m : Matrix Branch.Rows) (mem : (key,m) ∈ o.named r)
    (a b : V) (ha : η.active a = true) (hb : η.active b = true) : m a b = RC11.matrix η key a b := by
  unfold bindingCheck at ok
  rw [Cached.evalBindings_eq] at ok
  cases h : RC11.program.evalBindings η with
  | error err => simp [h, Except.toOption] at ok
  | ok bs =>
    simp only [h, Except.toOption, Option.any] at ok
    have checkKey := List.all_eq_true.mp ok (key,m) mem
    cases hm : bs.lookup (.ordinary key) with
    | none => simp [hm] at checkKey
    | some source =>
      simp only [hm] at checkKey
      have cell := List.all_eq_true.mp (List.all_eq_true.mp checkKey a (vertexMem a)) b (vertexMem b)
      simpa [ha, hb, RC11.matrix, h, Except.toOption, hm] using cell

private theorem atomicObserved (o : Operands) (η : Env Branch.Rows) (v : Readouts)
    (ok : checkAtomic o η v = true) (a : V) : o.atomic1 η a a = false ∧ o.atomic2 η a a = false := by
  have both := List.all_eq_true.mp ok a (vertexMem a)
  have unpack (k : String) (b : Bool)
      (h : (v.find k a.val a.val).any (fun x => x.truth && x.firstBit == b && !x.firstBit) = true) : b = false := by
    cases hx : v.find k a.val a.val with
    | none => simp [hx] at h
    | some x =>
      simp only [hx, Option.any, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      exact h.1.2.symm.trans h.2
  exact ⟨unpack _ _ (Bool.and_eq_true_iff.mp both).1, unpack _ _ (Bool.and_eq_true_iff.mp both).2⟩

private theorem atomic1Agree (o : Operands) (r : HbProjection.Readouts) (η : Env Branch.Rows)
    (ok : bindingCheck o r η = true) (a : V) :
    o.atomic1 η a a = (RC11.matrix η "eco").guard η.active a a := by
  cases ha : η.active a <;> simp [Operands.atomic1, Matrix.guard, ha]
  exact namedCell o r η ok "eco" o.eco (by simp [Operands.named]) a a ha ha

private theorem atomic2Agree (o : Operands) (r : HbProjection.Readouts) (η : Env Branch.Rows)
    (ok : bindingCheck o r η = true) (a : V) : o.atomic2 η a a = RC11.atomicityTwo η a a := by
  cases ha : η.active a <;> simp [Operands.atomic2, RC11.atomicityTwo, Matrix.guard, ha, SimpleExpr.eval]
  apply List.any_congr rfl
  intro j
  cases hj : η.active j
  · simp
  · rw [namedCell o r η ok "fr" o.fr (by simp [Operands.named]) a j ha hj,
      namedCell o r η ok "mo" o.mo (by simp [Operands.named]) j a hj ha]

private theorem sbAgree (o : Operands) (r : HbProjection.Readouts) (q : CohProjection.Comparison)
    (ok : bindingCheck o r q.env = true) (a b : V) : sbRf r q a b = RC11.sbRf q.env a b := by
  cases ha : q.env.active a <;> cases hb : q.env.active b <;>
    simp [sbRf, RC11.sbRf, Matrix.guard, SimpleExpr.eval, Env.baseRel, ha, hb]
  rw [namedCell o r q.env ok "sb" (r.matrix "sb") (by simp [Operands.named]) a b ha hb]

private theorem noSC {n : Nat} {η : Env n} (ok : emptyScFence η = true) (a : Fin n)
    (ha : η.active a = true) : η.set .sc a = false := by
  have h := List.all_eq_true.mp ok a (vertexMem a)
  have bits : (!η.set .sc a && !η.set .f a) = true := by simpa [ha] using h
  simpa using (Bool.and_eq_true_iff.mp bits).1

variable {tc : TypedBranch.Capture} {obs : Observations} {first : Nat} {u : Upstream} {es : List Emission}
  {k : Certificate tc obs first u es} {d : Dependencies.Capture} {g : GuardBinding.Capture}
  {sa : Dependencies.StaticActivity k d g} {m : MemoryAssertions.Capture} {rf : ExactRf.Capture}

theorem transportOrdinary {n : Nat} (l : ExactRf.Linked sa m rf) (c : CatSource.Capture) (en : Enumerator.Capture)
    (it : Enumerator.Iteration) (s : Slice) (i : Inputs) (t : Table) (r : HbProjection.Readouts)
    (v : Readouts) (q : CohProjection.Comparison) (built : CohProjection.prepare (catView c) i.graph t r = some q)
    (ok : check l c en it s i t r v = true) (o : Operands) (read : operands (catView c) t = some o)
    (binds : bindingCheck o r q.env = true) (e : V ≃ Fin n) (η : Env n)
    (agree : RC11.CoherenceSupport e q.env η) (empty : emptyScFence η = true) : RC11.OrdinaryChecks η := by
  have prior := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  have values := values_of_check l c en it s i t r v q built ok
  have hAtoms : checkAtomic o q.env v = true := by
    simp only [checkValues, read, Option.any, Bool.and_eq_true] at values
    exact values.1.1.2
  refine ⟨CohProjection.local_coherence_of_check l (catView c) (enumeratorView en) it s i t r q built
    prior e η agree, ?_, ?_, ?_, ?_⟩
  · intro b
    obtain ⟨a, rfl⟩ := e.surjective b
    rw [Matrix.Holds, ← agree.atomic1_eq a a, ← atomic1Agree o r q.env binds a,
      (atomicObserved o q.env v hAtoms a).1]
    decide
  · intro b
    obtain ⟨a, rfl⟩ := e.surjective b
    rw [Matrix.Holds, ← agree.atomic2_eq a a, ← atomic2Agree o r q.env binds a,
      (atomicObserved o q.env v hAtoms a).2]
    decide
  · intro b path
    have impossible (x y : Fin n) (h : ((RC11.matrix η "psc").guard η.active).Holds x y) : False := by
      simp only [Matrix.Holds, RC11.psc_eq_false η (noSC empty) x y, Bool.false_eq_true] at h
    cases path with
    | single h => exact impossible _ _ h
    | tail _ h => exact impossible _ _ h
  · intro b path
    have step (x y : Fin n) (h : (RC11.sbRf η).Holds x y) : (sbRf r q).Holds (e.symm x) (e.symm y) := by
      simpa only [Matrix.Holds, sbAgree o r q binds, agree.sbRf_eq, e.apply_symm_apply] using h
    exact installedNoThinAir l c en it s i t r v q built ok (e.symm b)
      (path.lift e.symm step)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts
