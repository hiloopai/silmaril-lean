module

public import Silmaril.Logic.Lem.Numeric.Source.Check
public import Silmaril.Logic.Lem.Numeric.Source.Pattern.Thms

/-! # Admission is exact with respect to the named source constraints -/

public section
namespace Silmaril.Logic.Lem.Numeric.Source

variable {ns : List String}

/-- The proposed concatenation domain counts every segment exactly once. -/
theorem totalWidth_eval {k} (ws : List (Core.NumExpr k)) (ν : Assignment k) :
    (totalWidth ws).eval ν = (ws.map (Core.NumExpr.eval ν)).sum := by
  induction ws using totalWidth.induct <;> simp [totalWidth, Core.NumExpr.eval, *]

theorem LengthOf.eval {x : Surface.LengthNode} {a : Core.NumExpr ns.length}
    (h : LengthOf ns x a) (env : String → Nat) :
    a.eval (fun i => env (ns.get i)) = lengthValue env x := by
  induction h <;> simp only [Core.NumExpr.eval, lengthValue, *]

theorem RangesOf.holds_iff {rs : List Surface.RangeConstraint} {cs : List (Constraint ns.length)}
    (h : RangesOf ns rs cs) (env : String → Nat) :
    Satisfies cs (fun i => env (ns.get i)) ↔ ∀ r ∈ rs, rangeHolds env r := by
  induction h <;> simp only [Satisfies, List.forall_mem_cons]
  case nil => simp
  case fixed l r _ ih | bounded l r _ ih =>
    exact and_congr (by simp only [Constraint.holds, rangeHolds, l.eval, r.eval]) ih

theorem SpecifiesIn.admits_iff {v : Elaboration.Namespace} {s : Surface.Scheme} {sig : Signature}
    (h : SpecifiesIn v s sig) (env : String → Nat) :
    (sig.scheme.specialize? (fun i => env (sig.params.sizes.get i))).isSome ↔
      ∀ r ∈ (s.quant.getD ⟨[], [], []⟩).ranges, rangeHolds env r := by
  rw [← h.2.2.2.2.1.holds_iff env]
  simp [Scheme.specialize?]

theorem Specifies.admits_iff {s : Surface.Scheme} {sig : Signature}
    (h : Specifies s sig) (env : String → Nat) :
    (sig.scheme.specialize? (fun i => env (sig.params.sizes.get i))).isSome ↔
      ∀ r ∈ (s.quant.getD ⟨[], [], []⟩).ranges, rangeHolds env r := by
  exact SpecifiesIn.admits_iff h env

end Silmaril.Logic.Lem.Numeric.Source
