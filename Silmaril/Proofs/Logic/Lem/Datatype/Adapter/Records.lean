module

public import Silmaril.Logic.Lem.Datatype.Adapter.Observation.Defs
public import Silmaril.Logic.Lem.Datatype.Adapter.Patterns
import Silmaril.Proofs.Logic.Lem.Datatype.Adapter.Observe
import Silmaril.Proofs.Logic.Lem.Datatype.Adapter.Selection

/-! # Recover the final record equations from the common lowering judgment -/

namespace Silmaril.Logic.Lem.Datatype.Adapter.Proofs
open Core Elaboration

variable {P : Prepared} {r q : Rules} {v : World} {ns : Namespace} {ps ls : List String}
  {Γ : Ctx ps.length ls.length} {a : Ty ps.length} {e : Surface.ExprNode} {t : Term v.frag Γ a}

public theorem unionRecords (l : GovernsRecords P r) (h : GovernsRecords P q)
    (eq : r.target = q.target) : GovernsRecords P (r.union q eq) := by
  intro w ns ps ls Γ e he a t
  obtain ⟨lx, ls'⟩ := l w ns ps ls Γ e he a t
  obtain ⟨rx, rs⟩ := h w ns ps ls Γ e he a t
  exact ⟨fun x => x.elim lx rx, fun cs x => x.elim (ls' cs) (rs cs)⟩

public theorem patternRecords (p : Pattern.Linker.Profile) (target : Surface.Target) (D : TypeModel) :
    GovernsRecords P (Pattern.Linker.rulesWith p target D) := by
  intro w ns ps ls Γ e h a t
  refine ⟨id, ?_⟩
  rintro cs ⟨lib, v, l, scope, step⟩
  generalize scope.inward t = u at step
  cases step with
  | input _ _ _ form _ _ _ => cases form <;> cases h <;> contradiction
  | function _ _ _ form _ _ _ => cases form <;> cases h <;> contradiction

private theorem invert (g : GovernsRecords P r) (hr : v.rules = some r)
    (form : RecordForm ns ls e) (h : Lowers v ns ps ls Γ e a t.erase) :
    ∃ cs, Step P v.frame ns ps ls Γ e a t cs ∧ Runtime.Lowered v ns ps cs := by
  generalize code : t.erase = u at h
  cases h with
  | adapter w f _ _ hw rule =>
    rw [Option.some.inj (hw.symm.trans (f.rules_eq.symm.trans hr))] at rule
    exact ((g _ _ _ _ _ _ form _ _).1 rule).elim
  | step w f _ b cs hw rule sub =>
    rw [Option.some.inj (hw.symm.trans (f.rules_eq.symm.trans hr))] at rule
    exact stepAfter f (u := b) (cs := cs) ((g w.frame ns ps ls Γ e form a b).2 cs rule) sub code
  | var empty _ =>
    cases form with
    | select h => exact ((unqualified h).1 empty).elim
  | global _ free name _ =>
    cases form with
    | select h => exact (((unqualified h).2 free).1 _ name).elim
  | _ => cases form; contradiction

public theorem recordValue (g : GovernsRecords P r) (hr : v.rules = some r)
    {old fs} (h : Lowers v ns ps ls Γ (.record old fs) a t.erase) :
    RecordValue P v ns old fs t := by
  let _ := v.types
  obtain ⟨cs, step, sub⟩ := invert g hr .record h
  change Term v.frame.frag Γ a at t
  cases step with
  | split _ bad => cases bad
  | record R xs t law =>
    refine ⟨R, rfl, _, xs, rfl, sub, fun δ ρ y => ?_⟩
    exact ⟨fun eq => eq ▸ law δ ρ, fun eq =>
      R.branch.extensional δ R.single _ _ fun j => (law δ ρ j).trans (eq j).symm⟩

private def pending : Surface.ExprNode → Nat
  | .ident p | .field _ p => p.rest.length
  | _ => 0

private theorem shorter {other : Surface.ExprNode} (h : Projects ns ls e other) :
    pending other < pending e := by
  cases h <;> rename_i split
  all_goals
    have len := congrArg List.length split.tokens
    simp only [List.length_append, List.length_cons, List.length_nil, pending] at *
    omega

public theorem fieldValue (g : GovernsRecords P r) (hr : v.rules = some r)
    (form : Selection ns ls e) (h : Lowers v ns ps ls Γ e a t.erase) :
    FieldValue P v ns e t := by
  induction eqLen : pending e using Nat.strong_induction_on generalizing e a t
  rename_i n ih
  let _ := v.types
  obtain ⟨cs, step, sub⟩ := invert g hr (.select form) h
  change Term v.frame.frag Γ a at t
  cases step with
  | record => cases form
  | ctor _ _ _ free key _ _ => rw [((unqualified form).2 free).2] at key; cases key
  | get R j u _ key law =>
    exact ⟨R, j, rfl, u.1, _, u.2, .refl, key.2, key.1, sub _ (List.mem_cons_self ..), law⟩
  | split u split =>
    have select : Selection ns ls u.1.val := by
      generalize u.1.val = other at split ⊢
      cases split <;> exact .field
    have lowered : Lowers v ns ps ls Γ u.1.val _ u.2.erase := sub _ (List.mem_cons_self ..)
    obtain ⟨R, j, eq, src, p, x, chain, last, key, ok, law⟩ :=
      ih _ (by rw [← eqLen]; exact shorter split) select lowered rfl
    exact ⟨R, j, eq, src, p, x, chain.head split, last, key, ok, law⟩

variable {fs : Fields} {R : Record P v.types ps.length} {base : Option (Child v.frag Γ R.branch.self)}
  (xs : Inputs R ns fs base)

public theorem written (sub : Runtime.Lowered v ns ps xs.children) (k : Fin fs.length) :
    letI := v.types
    ∃ (j : R.branch.Slot) (rhs : Term v.frag Γ (R.branch.arg j)),
      fieldKey ns (fs.get k).1 = some (R.key j) ∧
      Lowers v ns ps ls Γ (fs.get k).2.val (R.branch.arg j) rhs.erase ∧
      ∀ δ ρ, (xs.slots j).meaning v.runtime δ ρ = rhs.eval v.runtime δ ρ := by
  let _ := v.types
  obtain ⟨j, member, pos⟩ := List.mem_filterMap.mp (xs.complete.mem_iff.mpr (List.mem_finRange k))
  cases hx : xs.slots j with
  | omitted => rw [hx] at pos; cases pos
  | supplied i bound rhs =>
    rw [hx] at pos
    cases Option.some.inj pos
    refine ⟨j, rhs, bound, ?_, fun _ _ => ?_⟩
    · apply sub (premise ((fs.get k).2, rhs))
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, member, by rw [hx]; exact List.mem_cons_self ..⟩)
    · rw [hx]; rfl

public theorem unwritten (sub : Runtime.Lowered v ns ps xs.children) (j : R.branch.Slot)
    (absent : ∀ k : Fin fs.length, fieldKey ns (fs.get k).1 ≠ some (R.key j)) :
    letI := v.types
    ∃ old, base = some old ∧ Lowers v ns ps ls Γ old.1.val R.branch.self old.2.erase ∧
      ∀ δ ρ, (xs.slots j).meaning v.runtime δ ρ = R.branch.project δ (old.2.eval v.runtime δ ρ) j := by
  let _ := v.types
  cases hx : xs.slots j with
  | supplied k eq _ => exact (absent k eq).elim
  | omitted old eq _ =>
    refine ⟨old, eq, ?_, fun _ _ => rfl⟩
    apply sub (premise old)
    exact List.mem_append_left _ (by rw [eq]; exact List.mem_cons_self ..)

end Silmaril.Logic.Lem.Datatype.Adapter.Proofs
