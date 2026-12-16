module

public import Silmaril.Wasm.Execution.Core.Inversion.Structured.Defs
public import Silmaril.Wasm.Abstract.HostCall.Defs
import Silmaril.Wasm.Abstract.HostCall.Thms
import Silmaril.Wasm.Execution.Core.Inversion.Thms
import Silmaril.Wasm.Execution.Core.Inversion.Exits.Thms
import Silmaril.Proofs.Wasm.Execution.Core.Inversion.Structured.Block

public section
namespace Silmaril.Proofs.Wasm.Execution.Core.Inversion.Structured

open Silmaril.Wasm Silmaril.Wasm.Execution.Core Silmaril.Wasm.Execution.Core.Inversion.Structured
  Silmaril.Wasm.Numerics Silmaril.Wasm.Validation Silmaril.Wasm.Abstract

variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H} {f : Frame}
  {bt : BlockType} {rs : List CValType} {body yes no : Expr} {vs : List Val} {rest : List Admin}
  {N : Nat} {dest : Config H} {k : BitVec 32}

private theorem strip {a : Admin} (hv : a.val? = none) (ht : a ≠ .trap)
    (hr : a ≠ .plain .throwRef) (h : Step P host ⟨s, f, vals vs ++ [a] ++ rest⟩ dest) :
    ∃ c : Config H, Step P host ⟨s, f, vals vs ++ [a]⟩ c ∧
      dest = ⟨c.store, c.frame, c.code ++ rest⟩ := by
  rcases dest with ⟨t, g, b⟩
  rw [List.append_assoc, List.singleton_append] at h
  rcases Sim.Step.split_head hv h with ⟨ws, us, out, rfl, st, rfl⟩ | h | h
  · refine ⟨⟨t, g, vals ws ++ out⟩, ?_, rfl⟩
    simpa using Sim.Step.vals_left st ws
  · exact (ht h.1).elim
  · exact (hr h.1).elim

private theorem label_values {n : Nat} {b : List Admin}
    (spec : AtRest P host ⟨s, f, b⟩ (fun d => ∃ ws, d.code = vals ws))
    (done : ∀ c, ¬ Step P host dest c)
    (run : StepsN P host N ⟨s, f, vals vs ++ [.label n [] b] ++ rest⟩ dest) :
    ∃ (t : Store H) (g : Frame) (ws : List Val) (i j : Nat), i + j < N ∧
      StepsN P host i ⟨s, f, b⟩ ⟨t, g, vals ws⟩ ∧
      StepsN P host j ⟨t, g, vals vs ++ vals ws ++ rest⟩ dest := by
  obtain ⟨⟨t, g, z⟩, i, le, arm, stop, next⟩ := stepsN_label_seq_split run done
  obtain ⟨ws, eq⟩ := spec _ (stepsN_steps arm) stop
  change z = vals ws at eq
  subst z
  generalize count : N - i = n' at next
  cases next with
  | refl =>
    have h := Sim.Step.append_right (Sim.Step.vals_left
      (Step.labelVals (P := P) (host := host) (s := t) (f := g) (n := n) (cont := []) (vs := ws)) vs) rest
    exact (done _ h).elim
  | head st tail =>
    rw [List.append_assoc, List.singleton_append] at st
    obtain ⟨_, hx, rfl⟩ := Step.ctx_in_seq (X := .label n [] (vals ws)) trivial st
    rcases hx.label_inv with ⟨_, _, _, inner, _⟩ | ⟨out, lab, rfl⟩
    · exact (Step.not_vals inner).elim
    · rw [labelExit_of_vals lab] at tail
      exact ⟨t, g, ws, i, _, by omega, arm, tail⟩

theorem block_seq_stepsN (ht : f.module.blockType? bt = some ([], rs))
    (spec : AtRest P host ⟨s, f, expression body⟩ (fun d => ∃ ws, d.code = vals ws))
    (done : ∀ c, ¬ Step P host dest c)
    (run : StepsN P host N ⟨s, f, vals vs ++ [.plain (.block bt body)] ++ rest⟩ dest) :
    ∃ (t : Store H) (g : Frame) (ws : List Val) (i j : Nat), i + j < N ∧
      StepsN P host i ⟨s, f, expression body⟩ ⟨t, g, vals ws⟩ ∧
      StepsN P host j ⟨t, g, vals vs ++ vals ws ++ rest⟩ dest := by
  cases run with
  | refl =>
    have h := Sim.Step.append_right (Sim.Step.vals_left
      (Step.block (P := P) (host := host) (s := s) (body := body) (vs := []) ht rfl) vs) rest
    exact (done _ h).elim
  | head st tail =>
    obtain ⟨_, step, rfl⟩ := strip (a := .plain (.block bt body)) rfl (by simp) (by simp) st
    obtain ⟨ws, us, ps, rs', hs, he, hn, rfl⟩ := step.block_vals_inv
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (he.symm.trans ht))
    have hz : us = [] := List.eq_nil_of_length_eq_zero hn
    subst us
    simp only [List.append_nil] at hs
    subst ws
    obtain ⟨t, g, us, i, j, lt, arm, next⟩ := label_values spec done tail
    exact ⟨t, g, us, i, j, by omega, arm, next⟩

theorem if_seq_stepsN (ht : f.module.blockType? bt = some ([], rs))
    (spec : AtRest P host ⟨s, f, expression (if k = 0 then no else yes)⟩
      (fun d => ∃ ws, d.code = vals ws))
    (done : ∀ c, ¬ Step P host dest c)
    (run : StepsN P host N ⟨s, f, vals vs ++ [constI32 k, .plain (.if_ bt yes no)] ++ rest⟩ dest) :
    ∃ (t : Store H) (g : Frame) (ws : List Val) (i j : Nat), i + j < N ∧
      StepsN P host i ⟨s, f, expression (if k = 0 then no else yes)⟩ ⟨t, g, vals ws⟩ ∧
      StepsN P host j ⟨t, g, vals vs ++ vals ws ++ rest⟩ dest := by
  have eq : vals vs ++ [constI32 k, .plain (.if_ bt yes no)] =
      vals (vs ++ [.i32 k]) ++ [.plain (.if_ bt yes no)] := by rw [vals_append, List.append_assoc]; rfl
  rw [eq] at run
  cases run with
  | refl => exact (done _ (Sim.Step.append_right if_step rest)).elim
  | head st tail =>
    obtain ⟨_, step, rfl⟩ := strip (a := .plain (.if_ bt yes no)) rfl (by simp) (by simp) st
    rw [if_enter step] at tail
    obtain ⟨t, g, ws, i, j, lt, arm, next⟩ := block_seq_stepsN ht spec done tail
    exact ⟨t, g, ws, i, j, by omega, arm, next⟩

theorem if_seq_inv (ht : f.module.blockType? bt = some ([], rs))
    (spec : AtRest P host ⟨s, f, expression (if k = 0 then no else yes)⟩
      (fun d => ∃ ws, d.code = vals ws))
    (done : ∀ c, ¬ Step P host dest c)
    (run : Steps P host ⟨s, f, vals vs ++ [constI32 k, .plain (.if_ bt yes no)] ++ rest⟩ dest) :
    ∃ (t : Store H) (g : Frame) (ws : List Val),
      Steps P host ⟨s, f, expression (if k = 0 then no else yes)⟩ ⟨t, g, vals ws⟩ ∧
      Steps P host ⟨t, g, vals vs ++ vals ws ++ rest⟩ dest := by
  obtain ⟨_, count⟩ := stepsN_of_steps run
  obtain ⟨t, g, ws, _, _, _, arm, next⟩ := if_seq_stepsN ht spec done count
  exact ⟨t, g, ws, stepsN_steps arm, stepsN_steps next⟩

theorem if_seq_iff (ht : f.module.blockType? bt = some ([], rs))
    (spec : AtRest P host ⟨s, f, expression (if k = 0 then no else yes)⟩
      (fun d => ∃ ws, d.code = vals ws))
    (done : ∀ c, ¬ Step P host dest c) :
    Steps P host ⟨s, f, vals vs ++ [constI32 k, .plain (.if_ bt yes no)] ++ rest⟩ dest ↔
      ∃ (t : Store H) (g : Frame) (ws : List Val),
        Steps P host ⟨s, f, expression (if k = 0 then no else yes)⟩ ⟨t, g, vals ws⟩ ∧
        Steps P host ⟨t, g, vals vs ++ vals ws ++ rest⟩ dest := by
  refine ⟨if_seq_inv ht spec done, ?_⟩
  rintro ⟨t, g, ws, arm, next⟩
  have h : Steps P host ⟨s, f, [constI32 k, .plain (.if_ bt yes no)]⟩ ⟨t, g, vals ws⟩ :=
    (if_iff (args := []) ht rfl (LabelExit.vals (n := 0) (cont := []) ws)).mpr ⟨_, arm, .vals ws⟩
  exact h.ctxtInstrs.trans next

end Silmaril.Proofs.Wasm.Execution.Core.Inversion.Structured
