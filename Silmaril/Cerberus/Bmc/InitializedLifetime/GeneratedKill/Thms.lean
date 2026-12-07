module

public import Silmaril.Cerberus.Bmc.InitializedLifetime.GeneratedKill.Defs
public import Silmaril.Cerberus.Bmc.InitializedLifetime.Carrier.Thms

public section

namespace Silmaril.Cerberus.Bmc.InitializedLifetime.GeneratedKill

open Core Core.Dynamics Preexec PreexecCat GlobalScalarInit CoreActionMetadata

variable {σ : Type}

/-- The selected symbol is tied to the typed occurrence and its classified ID. -/
theorem operand_eq_some_iff (body : Body) (g : Generated σ) (k : Vertex g.preexec) (ptr : Sym) :
    operand body g k = some ptr ↔ ∃ act,
      (occurrences [] body).lookup (g.row k).1 = some act ∧
      killLeaf (g.entry k).id act = some (g.entry k, ptr) := by
  unfold operand
  cases h : (occurrences [] body).lookup (g.row k).1 <;> simp [Generated.entry, h]
  next act => cases killLeaf (g.row k).2.id act with
    | none => simp
    | some entry => cases entry; simp

variable {file : TypedFile} {conversion fn : Sym} {o : Observations} {ambient : Env}

/-- Successful checks use an inventoried pair and exactly the selected symbol.
`InitializedLifetime.checkPair_iff_eval` supplies the operand evaluator theorem. -/
theorem checkAt_eq_some_iff (body : Body) (g : Generated σ) (unique : idsUnique g.preexec)
    (tid : Nat) (v : σ) (hb : Cat.Matrix (ids g.preexec).length)
    (p : BodyRead.Prepared file conversion fn o ambient) (a k : Vertex g.preexec)
    (env : Env) (b : Bool) :
    checkAt body g unique tid v hb p a k env = some b ↔ ∃ ptr,
      operand body g k = some ptr ∧
      (a, k) ∈ Carrier.candidates (source g unique tid) ∧ actionId g.preexec a = p.id ∧
      (g.entry a).form = .load .na ∧ checkPair p (Carrier.facts g.preexec v hb a k) env ptr = some b := by
  simp [checkAt, Option.bind_eq_some_iff, Carrier.checkLoadPair_eq_some_iff, source]

/-- The exact generated operand evaluates to an allocated pointer in the
supplied occurrence environment. An unsupported operand is not VC success. -/
theorem checkAt_evaluates {body : Body} {g : Generated σ} {unique : idsUnique g.preexec}
    {tid : Nat} {v : σ} {hb : Cat.Matrix (ids g.preexec).length}
    {p : BodyRead.Prepared file conversion fn o ambient} {a k : Vertex g.preexec}
    {env : Env} {b : Bool} (h : checkAt body g unique tid v hb p a k env = some b)
    (program : Program) (fuel : Nat) :
    ∃ (ptr : Sym) (fields : InitializedPointers.ObjectFields), operand body g k = some ptr ∧
      evalUpdate ∅ (fuel + 1) program (InitializedPointerEnv.symbolOperand ptr) env =
        .ok (.object (.pointer (.allocated fields.provenance fields.address.index))) := by
  obtain ⟨ptr, hp, _, _, _, hc⟩ := (checkAt_eq_some_iff body g unique tid v hb p a k env b).mp h
  obtain ⟨_, fields, _, _, he, _⟩ := (checkPair_iff_eval p _ env ptr program fuel b).mp hc
  exact ⟨ptr, fields, hp, he⟩

end Silmaril.Cerberus.Bmc.InitializedLifetime.GeneratedKill
