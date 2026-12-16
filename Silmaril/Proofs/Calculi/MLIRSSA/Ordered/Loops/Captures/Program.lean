module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Models
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Captures.Pure
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Captures.Budget

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures.Proofs

open Silmaril.MLIR
open Silmaril.MLIR.SCF.IfWhile (Arm Enter)
open _root_.SSA (Tree)
open Traces (outputs)

variable {O : Pure.OpSignature} (ev : Pure.Eval O) {I J R : List Arith.Width}

local notation "M" => total ev

private theorem arm_budget (a : Arm O I J) (x : Arith.Env I) (r : Result M (row J)) (rest : Nat) :
    r ∈ outputs M (armTree M a x ()) ↔ ∃ n y, a.run ev x n = some (y, rest) ∧ r = answer ev y := by
  cases a with
  | straight c =>
    erw [armTree, yield_outputs]
    constructor
    · intro h; exact ⟨rest + 1, _, rfl, h⟩
    · rintro ⟨_ | n, y, eq, rfl⟩
      · cases eq
      · cases eq; rfl
  | loop l =>
    erw [armTree, eval_outputs ev Enter.eval _ _
      (fun t => outputs M (loopTree M l x t.2 (t.1, ()))) (fun _ _ => rfl)]
    rw [loop_budget ev _ _ _ _ _ rest]
    constructor
    · rintro ⟨n, y, eq, h⟩
      exact ⟨n + 1, y, eq, h⟩
    · rintro ⟨_ | n, y, eq, h⟩
      · cases eq
      · exact ⟨n, y, eq, h⟩

variable (p : SCF.IfWhile.Program O I R) (x : Arith.Env I)

private theorem join_outputs (y : Arith.Env p.Joined) :
    outputs M (Traces.resume M (fun v =>
      eval M (fun t z u => Tree.ret (.inr (pack M (t.eval z), u))) (fun e => Tree.ret (.inl e))
        p.cont ((unpack M p.Joined v.1).append x) v.2) (answer ev y)) =
      {answer ev (p.cont.eval ev SCF.Return.eval (y.append x))} := by
  erw [answer, Traces.resume, Sum.elim_inr, unpack_pack]
  exact eval_outputs ev SCF.Return.eval _ _ (fun z => {answer ev z}) (fun _ _ => Traces.outputs_ret _ _) _ _

theorem pure_outputs (r : Result M (row R)) :
    r ∈ outputs M (native M p x ()) ↔ ∃ n y, p.run ev x n = some y ∧ r = answer ev y := by
  let a := if (x.get p.test).getLsbD 0 then p.onTrue else p.onFalse
  erw [native, Traces.outputs_bind]
  constructor
  · rintro ⟨v, ha, hc⟩
    obtain ⟨n, y, h, rfl⟩ := (arm_budget ev a x v 1).1 ha
    erw [join_outputs] at hc
    refine ⟨n + 1, _, ?_, hc⟩
    change ((a.run ev x n).bind _) = _
    rw [h]; rfl
  · rintro ⟨_ | n, y, h, rfl⟩
    · cases h
    change (a.run ev x n).bind _ = _ at h
    cases e : a.run ev x n with
    | none => rw [e] at h; cases h
    | some v =>
      obtain ⟨t, _ | rest⟩ := v
      · rw [e] at h; cases h
      rw [e] at h
      refine ⟨answer ev t, (arm_budget ev a x _ _).2 ⟨n, t, e, rfl⟩, ?_⟩
      erw [join_outputs]; cases h; rfl

theorem pure_returns (y : Arith.Env R) :
    answer ev y ∈ outputs M (native M p x ()) ↔ ∃ n, p.run ev x n = some y := by
  rw [pure_outputs]
  constructor
  · rintro ⟨n, z, eq, same⟩
    have h := congrArg (fun v => unpack M R v.1) (Sum.inr.inj same)
    simp only [unpack_pack] at h
    exact ⟨n, h.symm ▸ eq⟩
  · rintro ⟨n, eq⟩; exact ⟨n, y, eq, rfl⟩

/-- Totality excludes blocking. Determinism excludes a second run. -/
private theorem div_iff_no_output (t : Traces.Behavior M (row R)) :
    (Traces.system M (row R)).Div t ↔ ∀ r, r ∉ outputs M t := by
  constructor
  · intro h r hr
    obtain ⟨es, ret⟩ := (Traces.mem_outputs _ _ _).1 hr
    rcases (Traces.div_cases t).1 h with ⟨_, silent⟩ | ⟨_, stream⟩
    · cases Traces.observation_unique (fun _ => Set.subsingleton_singleton) ret silent
    · cases Traces.observation_unique (fun _ => Set.subsingleton_singleton) ret stream
  · intro h
    refine ⟨fun u => ∀ r, r ∉ outputs M u, h, ?_⟩
    intro u off
    rcases Tree.cases u with rfl | ⟨r, rfl⟩ | ⟨q, k, rfl⟩
    · exact .inl rfl
    · exact (off r ⟨[], .refl⟩).elim
    · let v := Traces.respond (pureOps ev) q
      have step : (Traces.treeLTS M _).Tr (Tree.node q k) ⟨q, v⟩ (k v) := ⟨k, rfl, rfl, rfl⟩
      refine .inr ⟨k v, ⟨_, step⟩, ?_⟩
      rintro r ⟨es, path⟩
      exact off r ⟨_, .stepL step path⟩

theorem pure_diverges :
    (Traces.system M (row R)).Div (native M p x ()) ↔ p.Diverges ev x := by
  rw [div_iff_no_output]
  constructor
  · intro h n
    cases eq : p.run ev x n with
    | none => rfl
    | some y => exact (h _ ((pure_returns ev p x y).2 ⟨n, eq⟩)).elim
  · intro h r ret
    obtain ⟨n, _, eq, _⟩ := (pure_outputs ev p x r).1 ret
    rw [h n] at eq
    cases eq

end Silmaril.MLIRSSA.Ordered.Loops.Captures.Proofs
