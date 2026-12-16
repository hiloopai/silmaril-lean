module

public import Silmaril.Proofs.SSA.MLIRSSA.CF.Graph.Dispatch

public section

namespace Silmaril.Proofs.MLIRSSA.CF

open Silmaril.MLIRSSA.CF
open MLIR.Arith (Width Env)
open MLIR.Pure (OpSignature Eval)
open MLIR.CF (Frame)
open SSA.TypeModel.Rel (Run)

variable {O : OpSignature} {I R : List Width} {D : List (List Width)}
  (ev : Eval O) (g : Graph O D I R) (x : Env I)

private theorem next (fuel : Nat) (fr : Frame (Label D)) :
    g.runFrom ev (fuel + 1) x fr =
      Sum.elim (g.runFrom ev fuel x) some (execute ev (g.block fr.label) (fr.args.append x)) := by
  rw [MLIR.CF.Cfg.runFrom, MLIR.CF.Cfg.runBlock]
  unfold execute
  split <;> rename_i h <;> rw [h] <;> rfl

private theorem start (fuel : Nat) :
    g.run ev (fuel + 1) x = Sum.elim (g.runFrom ev fuel x) some (execute ev g.entry x) := by
  rw [MLIR.CF.Cfg.run, MLIR.CF.Cfg.runBlock]
  unfold execute
  split <;> rename_i h <;> rw [h] <;> rfl

private theorem from_run {a b}
    (h : Run (body ev g) (initial ev x) a b) (fr : Frame (Label D)) (he : a = frameTag ev fr) :
    ∃ n y, g.runFrom ev n x fr = some y ∧ b = resultTag ev y := by
  induction h generalizing fr with
  | done hd =>
    rw [he, body_eval] at hd
    cases hs : execute ev (g.block fr.label) (fr.args.append x) with
    | inl _ => rw [hs] at hd; cases hd
    | inr y =>
      rw [hs] at hd
      exact ⟨1, y, by rw [next, hs]; rfl, Sum.inl.inj hd⟩
  | step ht _ ih =>
    rw [he, body_eval] at ht
    cases hs : execute ev (g.block fr.label) (fr.args.append x) with
    | inl fr' =>
      rw [hs] at ht
      obtain ⟨n, y, hn, hy⟩ := ih fr' (Sum.inr.inj ht)
      exact ⟨n + 1, y, by rw [next, hs]; exact hn, hy⟩
    | inr _ => rw [hs] at ht; cases ht

private theorem to_run (n : Nat) (fr : Frame (Label D)) (y : Env R)
    (h : g.runFrom ev n x fr = some y) :
    Run (body ev g) (initial ev x) (frameTag ev fr) (resultTag ev y) := by
  induction n generalizing fr with
  | zero => cases h
  | succ n ih =>
    rw [next] at h
    cases hs : execute ev (g.block fr.label) (fr.args.append x) with
    | inl fr' =>
      rw [hs] at h
      exact .step (by rw [body_eval, hs]; rfl) (ih fr' h)
    | inr out =>
      rw [hs] at h
      cases Option.some.inj h
      exact .done (by rw [body_eval, hs]; rfl)

theorem lexical_returns (v : (interp ev).ty (SSA.lty [layout R]).erase) :
    v ∈ (interp ev).interpL (lexical g).tr (initial ev x) ↔
      ∃ n y, g.run ev n x = some y ∧ v = resultTag ev y := by
  rw [lexical_eval]
  cases hs : execute ev g.entry x with
  | inr out =>
    constructor
    · intro h
      exact ⟨1, out, by rw [start, hs]; rfl, h⟩
    · rintro ⟨_ | n, y, hn, rfl⟩
      · cases hn
      · rw [start, hs] at hn
        cases Option.some.inj hn
        rfl
  | inl fr =>
    rw [Sum.elim_inl, fix_eval]
    constructor
    · intro h
      obtain ⟨n, y, hn, hy⟩ := from_run ev g x h fr rfl
      exact ⟨n + 1, y, by rw [start, hs]; exact hn, hy⟩
    · rintro ⟨_ | n, y, hn, rfl⟩
      · cases hn
      · rw [start, hs] at hn
        exact to_run ev g x n fr y hn

end Silmaril.Proofs.MLIRSSA.CF
