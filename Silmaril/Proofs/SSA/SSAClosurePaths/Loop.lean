module

public import Silmaril.Proofs.SSA.SSAClosurePaths.Dispatcher
public import Silmaril.Proofs.SSA.SSAClosurePaths.Anf

/-! The loop and the activation machine solve the same guarded equations. -/

public section

namespace SSA.Closure.Paths.Proofs

open Process Source

variable {M : Schema} (I : Runtime M) {Γ Δ : Ctx M.sig} {R : M.T}
    (P : Program M Γ R) (γ : I.ctx Γ)

private def returned (v : I.val R) : Process I (Target I [R]) := tick (ret (.mk .z v))

private noncomputable def repeating (δ : I.ctx Δ)
    (go : I.val (M.packet M.sites) → Process I (Target I [R])) (p : I.val (M.packet M.sites)) :=
  term I (dispatch M.sites P.block) (δ, p) fun y => tick (Sum.elim (returned I) go y)

private noncomputable def incoming (p : I.val (M.packet M.sites)) :=
  loop (machine I P γ).openRun (some (decode p))

private theorem transfer_eq (c : Call M I.ground) :
    incoming I P γ c.encode = loop (machine I P γ).openRun (some c) := by
  rw [incoming, decode_encode]

private theorem loop_agrees (δ : I.ctx Δ) :
    loop (repeating I P δ) = incoming I P γ := by
  symm
  apply loop_unique (iter_causal I _ _ _)
  intro p
  obtain ⟨c, rfl⟩ := transfers.surjective p
  change incoming I P γ c.encode = tick (repeating I P δ (incoming I P γ) c.encode)
  rw [transfer_eq, Machine.loop_eq, Machine.run, Machine.openRun, machine, Plan.run_bind,
    repeating, dispatch_run]
  apply congrArg tick
  apply congrArg
  funext v
  cases v with
  | inl => rfl
  | inr c => exact congrArg tick (transfer_eq I P γ c).symm

theorem source_run :
    region I true P.lexical γ ret = (machine I P γ).run none := by
  rw [Program.lexical, region, Program.term, term, body_run, Machine.run, Machine.openRun,
    machine, Plan.run_bind]
  apply congrArg
  funext z
  cases z with
  | inl x =>
    simp only [Function.comp_apply, outcomes, region, term, Interp.var_z]
    rfl
  | inr c =>
    simp only [Function.comp_apply, region, term, Interp.var_z]
    change tick (loop (repeating I P (Δ := M.packet M.sites :: Γ) (γ, c.encode)) c.encode) =
      tick (loop (machine I P γ).openRun (some c))
    rw [loop_agrees I P γ, transfer_eq]

end SSA.Closure.Paths.Proofs
