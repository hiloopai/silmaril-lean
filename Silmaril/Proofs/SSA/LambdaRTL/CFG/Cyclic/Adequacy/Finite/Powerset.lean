module

public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Finite.Powerset.Defs
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Finite.Thms

public section
namespace Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Powerset.Proofs

open Silmaril.Elgot SmallStep Silmaril.Semantics.NondeterministicTrace

universe u
variable {V K F α R : Type u} [DecidableEq V]
  (m : Model F SetM α) (jump : Transfer V K α → R ⊕ Cursor V K F α)

private theorem move_iff (c : Cursor V K F α) (p : R ⊕ Cursor V K F α) :
    p ∈ (tick m jump c).run ↔ Move m jump c p := by
  unfold tick Move
  simp only [← bind_pure_comp, Nondet.mem_bind_iff, Nondet.mem_pure_iff, Function.comp_apply]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

theorem paths_iff (c : Cursor V K F α) (r : R) :
    (r, .unit) ∈ TraceView.sets.paths (tick m jump) c .unit ↔ Runs m jump c r := by
  rw [TraceView.paths_eq_read]
  change r ∈ (iter (tick m jump) c).run ↔ _
  rw [Nondet.mem_iter_iff]
  constructor
  · intro h
    induction h with
    | done out => exact .stop ((move_iff m jump _ _).mp out)
    | more edge _ ih => exact .more ((move_iff m jump _ _).mp edge) ih
  · intro h
    induction h with
    | stop out => exact .done ((move_iff m jump _ _).mpr out)
    | more edge _ ih => exact .more ((move_iff m jump _ _).mpr edge) ih

private theorem exits {c : Cursor V K F α} {r : R} (h : Runs m jump c r) :
    ∃ t, jump t = .inl r := by
  induction h with
  | more _ _ ih => exact ih
  | @stop c r out =>
    obtain ⟨a, _, eq⟩ := out
    cases hn : (request m c).next a with
    | inl t => exact ⟨t, by simpa [hn] using eq⟩
    | inr _ => simp [hn] at eq

theorem external [DecidableEq K] (g : CFG V K F) (σ : V → α) (r : K × α)
    (h : RunsRTL m g σ obs r) : g.blocks.lookup r.1 = none := by
  obtain ⟨t, eq⟩ := exits m _ h
  unfold resume mutable Function.comp rtlRoute at eq
  cases hit : g.blocks.lookup t.1 with
  | some _ => simp [hit] at eq
  | none =>
    have so : obs t = r := by simpa [hit] using eq
    rw [← so]
    exact hit

end Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Powerset.Proofs
