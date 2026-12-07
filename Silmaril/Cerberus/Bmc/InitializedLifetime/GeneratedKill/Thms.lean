module

public import Silmaril.Cerberus.Bmc.InitializedLifetime.GeneratedKill.Defs
public import Silmaril.Cerberus.Bmc.InitializedLifetime.Carrier.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Thms
import Silmaril.Proofs.Cerberus.Bmc.InitializedLifetime.PreparedRow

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
    checkAt body g unique tid v hb p a k env = some b ↔ isPreparedRow body g a p = true ∧ ∃ ptr,
      operand body g k = some ptr ∧
      (a, k) ∈ Carrier.candidates (source g unique tid) ∧ actionId g.preexec a = p.id ∧
      (g.entry a).form = .load .na ∧ checkPair p (Carrier.facts g.preexec v hb a k) env ptr = some b := by
  cases h : isPreparedRow body g a p <;>
    simp [checkAt, h, Option.bind_eq_some_iff, Carrier.checkLoadPair_eq_some_iff, source]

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
  obtain ⟨_, ptr, hp, _, _, _, hc⟩ := (checkAt_eq_some_iff body g unique tid v hb p a k env b).mp h
  obtain ⟨_, fields, _, _, he, _⟩ := (checkPair_iff_eval p _ env ptr program fuel b).mp hc
  exact ⟨ptr, fields, hp, he⟩

/-- The selected generated load row is the right child of the exact prepared reader. -/
theorem preparedRow_exact (body : Body) (g : Generated σ) (a : Vertex g.preexec)
    (p : BodyRead.Prepared file conversion fn o ambient) (h : isPreparedRow body g a p = true) :
    ∃ parent, (g.row a).1 = parent ++ [1] ∧ nodeAt parent body = some p.load.body :=
  Proofs.Cerberus.Bmc.InitializedLifetime.preparedRow_exact body g a p h

/-- Recover the single generation result used by a returned check. -/
theorem check_eq_some_iff (body : Body) (ρ : CoreGuard.Bindings Sym σ) (idAt : Ids)
    (deps : DependencyCandidates) (tid : Nat) (v : σ)
    (checkOn : (g : Generated σ) → Option (Cat.Matrix (ids g.preexec).length ×
      Vertex g.preexec × Vertex g.preexec × Env))
    (p : BodyRead.Prepared file conversion fn o ambient) (b : Bool) :
    check body ρ idAt deps tid v checkOn p = some b ↔
      ∃ (g : Generated σ) (unique : idsUnique g.preexec) (hb : Cat.Matrix (ids g.preexec).length)
        (a k : Vertex g.preexec) (env : Env),
        generate p ρ idAt body deps = some g ∧ checkOn g = some (hb, a, k, env) ∧
        checkAt body g unique tid v hb p a k env = some b := by
  cases h : generate p ρ idAt body deps <;> simp [check, h]
  next g =>
    by_cases hu : idsUnique g.preexec <;> cases hs : checkOn g <;> simp_all [idsUnique]
    rename_i result
    rcases result with ⟨hb, a, k, env⟩
    simp

/-- The exact prepared reader and the retained symbol Kill contribute one
inventoried pair. Both operands use the existing typed evaluator obligations. -/
theorem checkAt_common_pair {body : Body} {g : Generated σ} {unique : idsUnique g.preexec}
    {tid : Nat} {v : σ} {hb : Cat.Matrix (ids g.preexec).length}
    {p : BodyRead.Prepared file conversion fn o ambient} {a k : Vertex g.preexec}
    {env : Env} {b : Bool} (h : checkAt body g unique tid v hb p a k env = some b)
    (program : Program) (fuel : Nat) :
    ∃ (parent : CoreAdapter.Path) (ptr : Sym) (binds : Bindings) (fields : InitializedPointers.ObjectFields),
      (g.row a).1 = parent ++ [1] ∧ nodeAt parent body = some p.load.body ∧
      actionId g.preexec a = p.id ∧ (a, k) ∈ Carrier.candidates (source g unique tid) ∧
      operand body g k = some ptr ∧
      evalUpdate ∅ (fuel + 1) program (.mk p.load.globalAnn () (.sym p.load.globalRef))
        (BodyRead.entryEnv p.global ambient) = .ok (BodyRead.value p.global) ∧
      matchPattern p.load.pattern (BodyRead.value p.global) = some binds ∧
      evalUpdate ∅ (fuel + 1) program (.mk p.load.pointerAnn () (.sym p.load.pointer))
        (extendEnv binds (BodyRead.entryEnv p.global ambient)) = .ok (BodyRead.value p.global) ∧
      evalUpdate ∅ (fuel + 1) program (InitializedPointerEnv.symbolOperand ptr) env =
        .ok (.object (.pointer (.allocated fields.provenance fields.address.index))) := by
  obtain ⟨hr, ptr, hp, hm, hi, _, hc⟩ := (checkAt_eq_some_iff body g unique tid v hb p a k env b).mp h
  obtain ⟨parent, hpath, hnode⟩ := preparedRow_exact body g a p hr
  obtain ⟨binds, he, hpat, hload⟩ := (BodyRead.actual_load p program fuel).2.2.2.2.1
  obtain ⟨_, fields, _, _, hkill, _⟩ := (checkPair_iff_eval p _ env ptr program fuel b).mp hc
  exact ⟨parent, ptr, binds, fields, hpath, hnode, hi, hm, hp, he, hpat, hload, hkill⟩

end Silmaril.Cerberus.Bmc.InitializedLifetime.GeneratedKill
