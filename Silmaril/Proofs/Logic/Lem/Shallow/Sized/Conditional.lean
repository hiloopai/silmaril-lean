module

public import Silmaril.Logic.Lem.Shallow.Sized.Conditional.Meaning

/-! # Exact admission and satisfaction of scoped length conditions -/

public section
namespace Silmaril.Logic.Lem.Shallow.Sized.Conditional.Proofs
open Elaboration Core
open Numeric (Assignment Satisfies)
variable {w : World} {ns : Namespace} {e : Surface.ExprNode} {m : Matrix ns e}
  (q : Body w ns e) {T : TypeModel} {r : Rules} (op : Numeric.Adapter.Operations T w r)

theorem exact_iff (a : Demand w m) (ν : Assignment m.params.sizes.length) :
    Satisfies a.constraints ν ↔ a.Possible ν := by
  rw [Demand.constraints, Numeric.satisfies_subst]
  constructor
  · intro h
    exact ⟨_, _, h, a.inst.agrees ν (unrestricted ν) _ (List.mem_cons_self ..)⟩
  · rintro ⟨μ, τ, h, eq⟩
    rw [← (a.inst.unique ν (unrestricted ν) μ τ eq).1]
    exact h

theorem admits_iff (ν : Assignment q.matrix.params.sizes.length) :
    Satisfies q.sig.scheme.ranges ν ↔ ∀ a ∈ q.demands, a.Possible ν := by
  change Satisfies (q.demands.flatMap Demand.constraints) ν ↔ _
  constructor
  · intro h a mem
    exact (exact_iff a ν).mp (fun c hc => h c (List.mem_flatMap.mpr ⟨a, mem, hc⟩))
  · intro h c hc
    obtain ⟨a, mem, hm⟩ := List.mem_flatMap.mp hc
    exact (exact_iff a ν).mpr (h a mem) c hm

theorem underRanges_iff {k} (ν : Assignment k) (cs : List (Numeric.Constraint k))
    (p : Satisfies cs ν → Prop) : underRanges ν cs p ↔ ∀ ok, p ok := by
  induction cs with
  | nil => exact ⟨fun h _ => h, fun h => h _⟩
  | cons c cs ih =>
    simp only [underRanges, ih]
    exact ⟨fun h ok => h (List.forall_mem_cons.mp ok).1 (List.forall_mem_cons.mp ok).2,
      fun h _ _ => h _⟩

theorem curried_eq : q.curried op = q.Holds op := by
  rw [propext (q.source_iff op)]
  simp only [Body.curried, allArgs_iff, nativeModel_eq, Body.evaluates]
  exact propext ⟨fun h ν => (underRanges_iff _ _ _).mp (h ν.val) ν.property,
    fun h ν => (underRanges_iff _ _ _).mpr (fun ok => h ⟨ν, ok⟩)⟩

theorem ground_iff :
    (∀ ν, (q.ground op ν).holds (Development.runtime w)) ↔ q.Holds op := by
  rw [Claim.runtime_at op.types, q.source_iff op]
  let _ := Numeric.Vector.types T
  exact forall_congr' fun ν => forall_congr' fun δ => forall_congr' fun ρ =>
    iff_of_eq (congrArg (· = true)
      (q.checked.term.eval_lower ⟨w.data, Claim.data_at op.policy op.types⟩ op.vec ν.val ν.property δ ρ))

end Silmaril.Logic.Lem.Shallow.Sized.Conditional.Proofs
