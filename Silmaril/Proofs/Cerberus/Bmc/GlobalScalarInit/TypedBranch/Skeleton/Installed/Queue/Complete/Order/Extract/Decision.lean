module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Defs
public import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.DecisionTerms

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
open Packet Relations Event WitnessSmt InstalledOrder

variable {s : Bodies} {d : SiteBodies} {fs : Table} {c : Extension} {rs : Rows} {u : View}
variable {v : OperandBodies}
variable {w : DecisionBodies}

private def fits (s : Bodies) (c : Extension) (x : Int) :=
  eval c s.lower ≤ x ∧ x ≤ eval c s.upper

/-- Fetch both integers only after establishing both constructor tests.
The two unused remainder calculations need no numerical constraints. -/
private theorem pairResult (bit : T) {p : CompareBodies} {x y : Int}
    (fetch : eval c (fetchPair p) = true)
    (hx : eval c p.x = .specified x) (hy : eval c p.y = .specified y)
    (rx : fits s c x) (ry : fits s c y) :
    eval c (comparePair s bit p) = .specified (if x = y then 1 else 0) := by
  have nums : eval c p.left.n = x ∧ eval c p.right.n = y := by
    unfold eval Term.eval at *
    simpa [fetchPair,both,isSpec,got,getter,Term.run,hx,hy,Unary.act,Loaded.spec,
      Loaded.payload,Ty.equal] using fetch
  unfold fits at rx ry
  unfold eval Term.eval at *
  simp [comparePair,both,isSpec,Term.run,hx,hy,Unary.act,Loaded.spec,Conversion.narrow,
    nums.1,nums.2,rx.1,rx.2,ry.1,ry.2,Ty.equal]
  split <;> rfl

private theorem testResult {n : Int} (spec : eval c w.tested = .specified n)
    (fetch : eval c (fetchTest w) = true) (test : eval c (branchTest d w) = true) :
    eval c w.number = n ∧ eval c d.branch = (!(n == 1)) := by
  unfold eval Term.eval at *
  have num : w.number.run c e0 e0 {} = n := by
    simpa [fetchTest,isSpec,getter,Term.run,spec,Unary.act,Loaded.spec,Loaded.payload,Ty.equal]
      using fetch
  refine ⟨num,?_⟩
  simpa [branchTest,isSpec,Term.run,spec,num,Unary.act,Loaded.spec,Ty.equal] using test

/-- Two equality comparisons followed by the negated test against one.
Only this arithmetic step abstracts the read and the literal. -/
private theorem computeDecision {z k : Int} (load : eval c v.first = .specified z)
    (low : eval c s.lower ≤ 0) (high : 1 ≤ eval c s.upper)
    (rz : fits s c z) (rk : fits s c k)
    (args : eval c (arguments v w k) = true)
    (innerFetch : eval c (fetchPair w.inner) = true)
    (innerEq : eval c (resultPair s v w) = true)
    (outerFetch : eval c (fetchPair w.outer) = true)
    (outerEq : eval c (.eq (.call₀ w.tested) (comparePair s v.unsigned w.outer)) = true)
    (fetch : eval c (fetchTest w) = true) (test : eval c (branchTest d w) = true) :
    eval c w.outer.x = .specified (if z = k then 1 else 0) ∧
    eval c w.tested = .specified (if z = k then 0 else 1) ∧
    eval c w.number = (if z = k then 0 else 1) ∧ eval c d.branch = decide (z = k) := by
  have hx : eval c w.inner.x = eval c v.first :=
    (Complete.equality .lint _ _).mp (Bool.and_eq_true_iff.mp args).1
  have hy : eval c w.inner.y = .specified k :=
    (Complete.equality .lint _ _).mp (Bool.and_eq_true_iff.mp args).2
  have ox : eval c w.outer.x = eval c (comparePair s v.unsigned w.inner) :=
    (Complete.equality .lint _ _).mp (Bool.and_eq_true_iff.mp innerEq).1
  have oy : eval c w.outer.y = .specified 0 :=
    (Complete.equality .lint _ _).mp (Bool.and_eq_true_iff.mp innerEq).2
  have left := ox.trans (pairResult v.unsigned innerFetch (hx.trans load) hy rz rk)
  have one : fits s c 1 := ⟨Int.le_trans low (by decide),high⟩
  have zero : fits s c 0 := ⟨low,Int.le_trans (by decide) high⟩
  have range : fits s c (if z = k then 1 else 0) := by
    split
    · exact one
    · exact zero
  have res : eval c w.tested = eval c (comparePair s v.unsigned w.outer) :=
    (Complete.equality .lint _ _).mp outerEq
  have spec : eval c w.tested = .specified (if z = k then 0 else 1) := by
    rw [res,pairResult v.unsigned outerFetch left oy range zero]
    split <;> decide
  obtain ⟨num,flag⟩ := testResult spec fetch test
  refine ⟨left,spec,num,?_⟩
  rw [flag]
  by_cases h : z = k <;> simp [h]

theorem comparison (a : DecisionAdmits s d v w fs) (sat : Satisfied fs c decisionRows)
    (lo : eval c s.lower = -2147483648) (hi : eval c s.upper = 2147483647)
    (load : eval c v.first = .specified 18) :
    eval c w.outer.x = .specified 0 ∧ eval c w.tested = .specified 1 ∧
    eval c w.number = 1 ∧ eval c d.branch = false := by
  obtain ⟨fetch,test,outerF,innerF,args,innerEq,outerEq⟩ := decisionTerms s d v w
  exact computeDecision (k := 17) (s := s) load (by rw [lo]; decide) (by rw [hi]; decide)
    (by unfold fits; rw [lo,hi]; decide) (by unfold fits; rw [lo,hi]; decide)
    (decisionTruth a sat args) (decisionTruth a sat innerF) (decisionTruth a sat innerEq)
    (decisionTruth a sat outerF) (decisionTruth a sat outerEq)
    (decisionTruth a sat fetch) (decisionTruth a sat test)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Order.Extract.Proofs
