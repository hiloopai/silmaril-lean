module

public import Silmaril.Wasm.Execution.Core.Inversion.Structured.Defs
public import Silmaril.Wasm.Abstract.HostCall.Defs
import Silmaril.Wasm.Abstract.HostCall.Thms
import Silmaril.Wasm.Execution.Core.Inversion.Thms
import Silmaril.Wasm.Execution.Core.Inversion.Exits.Thms
import Silmaril.Wasm.SingleThreaded.Determinism.Vals

public section
namespace Silmaril.Proofs.Wasm.Execution.Core.Inversion.Structured

open Silmaril.Wasm Silmaril.Wasm.Execution.Core Silmaril.Wasm.Execution.Core.Inversion.Structured
  Silmaril.Wasm.Numerics Silmaril.Wasm.Validation Silmaril.Wasm.Abstract Silmaril.Wasm.SingleThreaded

variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H} {f : Frame}
  {bt : BlockType} {ps rs : List CValType} {args : List Val} {body yes no : Expr}
  {N : Nat} {dest : Config H} {m : Nat} {cont : Expr} {out : List Admin} {k : BitVec 32}

private theorem exit_ne_label {n : Nat} {b code : List Admin}
    (h : LabelExit m cont code out) : code ≠ [.label n [] b] := by
  intro eq
  cases h with
  | trap | throw => cases eq
  | vals vs => exact Det.vals_ne_append_cons (k := []) rfl eq
  | brZero =>
    rw [← vals_append, List.append_assoc, List.singleton_append] at eq
    have e := (Det.vals_append_cons_inj (k₂ := []) eq rfl rfl).2.1
    cases e
  | brSucc | ret =>
    rw [List.append_assoc, List.singleton_append] at eq
    have e := (Det.vals_append_cons_inj (k₂ := []) eq rfl rfl).2.1
    cases e
  | returnCall hc =>
    rw [List.append_assoc, List.singleton_append] at eq
    have e := (Det.vals_append_cons_inj (k₂ := []) eq (Admin.val?_of_isReturnCallRef hc) rfl).2.1
    rw [e] at hc
    exact hc

theorem block_cases (ht : f.module.blockType? bt = some (ps, rs)) (ha : args.length = ps.length)
    (run : StepsN P host N ⟨s, f, vals args ++ [.plain (.block bt body)]⟩ dest)
    (done : ∀ c, ¬ Step P host dest c) :
    ∃ (b : List Admin) (i : Nat), i < N ∧
      StepsN P host i ⟨s, f, vals args ++ expression body⟩ ⟨dest.store, dest.frame, b⟩ ∧
      (∀ c, ¬ Step P host ⟨dest.store, dest.frame, b⟩ c) ∧
      (LabelExit rs.length [] b dest.code ∨ dest.code = [.label rs.length [] b]) := by
  cases run with
  | refl => exact (done _ (.block ht ha)).elim
  | head step tail =>
    obtain ⟨ws, us, ps', rs', arg, ht', hn, rfl⟩ := step.block_vals_inv
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht'.symm.trans ht))
    have eq := List.append_inj' (show [] ++ args = ws ++ us from arg) (ha.trans hn.symm)
    obtain ⟨rfl, rfl⟩ := eq
    obtain ⟨⟨u, g, b⟩, i, pre, hi, cut⟩ := stepsN_label_split tail done
    rcases cut with ⟨rfl, stop⟩ | ⟨y, _, lab, post⟩
    · exact ⟨b, i, by omega, pre, stop, .inr rfl⟩
    · rcases (stepsN_steps post).cases_head with rfl | ⟨_, bad, _⟩
      · exact ⟨b, i, by omega, pre, labelExit_stuck lab, .inl lab⟩
      · exact (lab.stuck_out _ bad).elim

theorem block_stepsN (ht : f.module.blockType? bt = some (ps, rs)) (ha : args.length = ps.length)
    (exit : LabelExit m cont dest.code out)
    (run : StepsN P host N ⟨s, f, vals args ++ [.plain (.block bt body)]⟩ dest) :
    ∃ (b : List Admin) (i : Nat), i < N ∧
      StepsN P host i ⟨s, f, vals args ++ expression body⟩ ⟨dest.store, dest.frame, b⟩ ∧
      LabelExit rs.length [] b dest.code := by
  obtain ⟨b, i, hi, pre, _, lab | enc⟩ := block_cases ht ha run (labelExit_stuck exit)
  · exact ⟨b, i, hi, pre, lab⟩
  · exact (exit_ne_label exit enc).elim

theorem block_iff (ht : f.module.blockType? bt = some (ps, rs)) (ha : args.length = ps.length)
    (exit : LabelExit m cont dest.code out) :
    Steps P host ⟨s, f, vals args ++ [.plain (.block bt body)]⟩ dest ↔
      ∃ b, Steps P host ⟨s, f, vals args ++ expression body⟩ ⟨dest.store, dest.frame, b⟩ ∧
        LabelExit rs.length [] b dest.code := by
  constructor
  · intro run
    obtain ⟨_, count⟩ := stepsN_of_steps run
    obtain ⟨b, _, _, pre, lab⟩ := block_stepsN ht ha exit count
    exact ⟨b, stepsN_steps pre, lab⟩
  · rintro ⟨b, h, lab⟩
    exact .head (.block ht ha) (h.label.tail lab.step)

theorem if_step :
    Step P host ⟨s, f, vals (args ++ [.i32 k]) ++ [.plain (.if_ bt yes no)]⟩
      ⟨s, f, vals args ++ [.plain (.block bt (if k = 0 then no else yes))]⟩ := by
  rw [vals_append, List.append_assoc]
  apply Sim.Step.vals_left
  split
  · subst k
    exact .ifFalse
  · exact .ifTrue (by assumption)

private theorem if_enter {dest : Config H}
    (st : Step P host ⟨s, f, vals (args ++ [.i32 k]) ++ [.plain (.if_ bt yes no)]⟩ dest) :
    dest = ⟨s, f, vals args ++ [.plain (.block bt (if k = 0 then no else yes))]⟩ := by
  obtain ⟨ws, j, heq, rfl⟩ := st.if_vals_inv
  obtain ⟨rfl, eq⟩ := List.append_inj' heq rfl
  cases eq
  rfl

theorem if_stepsN (ht : f.module.blockType? bt = some (ps, rs)) (ha : args.length = ps.length)
    (exit : LabelExit m cont dest.code out)
    (run : StepsN P host N ⟨s, f, vals (args ++ [.i32 k]) ++ [.plain (.if_ bt yes no)]⟩ dest) :
    ∃ (b : List Admin) (i : Nat), i < N ∧
      StepsN P host i ⟨s, f, vals args ++ expression (if k = 0 then no else yes)⟩
        ⟨dest.store, dest.frame, b⟩ ∧ LabelExit rs.length [] b dest.code := by
  cases run with
  | refl => exact (labelExit_stuck (s := s) (f := f) exit _ (if_step (P := P) (host := host))).elim
  | head st tail =>
    rw [if_enter st] at tail
    obtain ⟨b, i, hi, pre, lab⟩ := block_stepsN ht ha exit tail
    exact ⟨b, i, by omega, pre, lab⟩

theorem if_iff (ht : f.module.blockType? bt = some (ps, rs)) (ha : args.length = ps.length)
    (exit : LabelExit m cont dest.code out) :
    Steps P host ⟨s, f, vals (args ++ [.i32 k]) ++ [.plain (.if_ bt yes no)]⟩ dest ↔
      ∃ b, Steps P host ⟨s, f, vals args ++ expression (if k = 0 then no else yes)⟩
        ⟨dest.store, dest.frame, b⟩ ∧ LabelExit rs.length [] b dest.code := by
  constructor
  · intro run
    obtain ⟨_, count⟩ := stepsN_of_steps run
    obtain ⟨b, _, _, pre, lab⟩ := if_stepsN ht ha exit count
    exact ⟨b, stepsN_steps pre, lab⟩
  · exact fun h => .head if_step ((block_iff ht ha exit).mpr h)

theorem block_atRest (ht : f.module.blockType? bt = some (ps, rs)) (ha : args.length = ps.length)
    {Q : Config H → Prop}
    (spec : AtRest P host ⟨s, f, vals args ++ expression body⟩
      (fun d => (∃ r : Result, d.code = r.toAdmin) ∧ Q d)) :
    AtRest P host ⟨s, f, vals args ++ [.plain (.block bt body)]⟩
      (fun d => (∃ r : Result, d.code = r.toAdmin) ∧ Q d) := by
  intro ⟨u, g, b⟩ run done
  obtain ⟨_, count⟩ := stepsN_of_steps run
  obtain ⟨y, _, _, pre, stop, next⟩ := block_cases ht ha count done
  obtain ⟨⟨r, eq⟩, hq⟩ := spec _ (stepsN_steps pre) stop
  change y = _ at eq
  subst y
  rcases next with lab | enc
  · have e : b = r.toAdmin := lab.of_result
    subst b
    exact ⟨⟨r, rfl⟩, hq⟩
  · change b = _ at enc
    subst b
    exact (done _ (LabelExit.result r).step).elim

theorem if_atRest (ht : f.module.blockType? bt = some (ps, rs)) (ha : args.length = ps.length)
    {Q : Config H → Prop}
    (arm : AtRest P host ⟨s, f, vals args ++ expression (if k = 0 then no else yes)⟩
      (fun d => (∃ r : Result, d.code = r.toAdmin) ∧ Q d)) :
    AtRest P host ⟨s, f, vals (args ++ [.i32 k]) ++ [.plain (.if_ bt yes no)]⟩
      (fun d => (∃ r : Result, d.code = r.toAdmin) ∧ Q d) := by
  intro c run done
  rcases run.cases_head with rfl | ⟨_, st, tail⟩
  · exact (done _ if_step).elim
  · rw [if_enter st] at tail
    exact block_atRest ht ha arm c tail done

theorem resultExits_of_atRest {src : Config H}
    (spec : AtRest P host src (fun d => ∃ r : Result, d.code = r.toAdmin)) :
    ResultExits P host m src :=
  fun _run h => spec _ _run (labelExit_stuck h)

theorem block_result_iff (ht : f.module.blockType? bt = some (ps, rs))
    (ha : args.length = ps.length)
    (spec : ResultExits P host rs.length ⟨s, f, vals args ++ expression body⟩)
    {t : Store H} {g : Frame} {r : Result} :
    Steps P host ⟨s, f, vals args ++ [.plain (.block bt body)]⟩ ⟨t, g, r.toAdmin⟩ ↔
      Steps P host ⟨s, f, vals args ++ expression body⟩ ⟨t, g, r.toAdmin⟩ := by
  rw [block_iff ht ha (LabelExit.result (n := 0) (cont := []) r)]
  constructor
  · rintro ⟨b, h, lab⟩
    obtain ⟨res, eq⟩ := spec h lab
    change b = _ at eq
    subst b
    have e : r.toAdmin = res.toAdmin := lab.of_result
    rw [e]
    exact h
  · exact fun h => ⟨_, h, LabelExit.result r⟩

theorem if_result_iff (ht : f.module.blockType? bt = some (ps, rs))
    (ha : args.length = ps.length)
    (spec : ResultExits P host rs.length
      ⟨s, f, vals args ++ expression (if k = 0 then no else yes)⟩)
    {t : Store H} {g : Frame} {r : Result} :
    Steps P host ⟨s, f, vals (args ++ [.i32 k]) ++ [.plain (.if_ bt yes no)]⟩ ⟨t, g, r.toAdmin⟩ ↔
      Steps P host ⟨s, f, vals args ++ expression (if k = 0 then no else yes)⟩ ⟨t, g, r.toAdmin⟩ := by
  rw [← block_result_iff ht ha spec, if_iff ht ha (LabelExit.result (n := 0) (cont := []) r),
    block_iff ht ha (LabelExit.result (n := 0) (cont := []) r)]

end Silmaril.Proofs.Wasm.Execution.Core.Inversion.Structured
