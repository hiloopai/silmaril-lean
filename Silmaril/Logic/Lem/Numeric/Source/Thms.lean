module

public import Silmaril.Logic.Lem.Numeric.Source.Check
public import Silmaril.Logic.Lem.Numeric.Source.Pattern.Thms

/-! # Admission is exact with respect to the named source constraints -/

public section
namespace Silmaril.Logic.Lem.Numeric.Source

variable {ns : List String}

/-- The same ordinary substitution works at every width. No assumptions
about ranges or a distinguished assignment are needed. -/
theorem Partial.Instance.erase {v : Elaboration.Namespace} {ps : Params} {t : Surface.Ty} {a : ps.Ty}
    (i : Instance v ps t a) (ν : Assignment ps.sizes.length) :
    (i.template.body.erase ν).subst (fun j => (i.args j).erase ν) = a.erase ν :=
  (Ty.erase_subst i.template.body i.args .var ν).symm.trans (congrArg (·.erase ν) i.same)

/-- Without holes, annotation checking grants no additional type rule. -/
theorem ascribed_complete {v : Elaboration.Namespace} {ps : Params} {t : Surface.Ty} {a : ps.Ty}
    (h : ∀ u k, Elaboration.PartialDomain.numberWith (Elaboration.PartialDomain.written t) t 0 =
      some (u, k) → k = 0) : Ascribed v ps t a ↔ TypeIn v ps t.val a := by
  refine ⟨fun ok => ok.resolve_right ?_, Or.inl⟩
  rintro ⟨i⟩
  exact i.template.positive (h _ _ i.template.numbered)

private theorem singleton {α : Type} (f : Fin 1 → α) : (fun _ => f 0) = f :=
  funext fun i => congrArg f (by omega)

/-- Normalizing the domain offered to a structured parameter preserves
the complete symbolic type, even before any size assignment. -/
theorem captureDomain_eq {n k} (a : Ty n k) : captureDomain a = a := by
  cases a <;> first | rfl | rename_i c ws args
  by_cases h : vectorHead = c <;> simp [captureDomain, Ty.vector?, h]
  cases h; exact ⟨heq_of_eq (singleton ws), heq_of_eq (singleton args)⟩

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
