module

public import Silmaril.Proofs.SSA.SSAClosure.Dispatch

/-! Finite returning executions correspond in both directions. -/

public section

namespace SSA.Closure.Proofs

open TypeModel

variable {M : Schema} {Γ Δ : Ctx M.sig} {R : M.T} (I : Runtime M) (P : Program M Γ R)

theorem runs_unfold {c : Call M I.ground} {v : I.val R} :
    P.Runs I c v ↔ Sum.inl v ∈ P.next I c ∨
      ∃ c', Sum.inr c' ∈ P.next I c ∧ P.Runs I c' v := by
  constructor
  · intro h
    cases h with
    | ret h => exact .inl h
    | tail h r => exact .inr ⟨_, h, r⟩
  · rintro (h | ⟨_, h, r⟩)
    · exact .ret h
    · exact .tail h r

private theorem run_fwd (δ : I.ctx Δ) {c : Call M I.ground} {v : I.val R} (h : P.Runs I c v) :
    Rel.Run (I.model.interp (dispatch M.sites P.block)) δ c.encode v := by
  induction h with
  | ret hz => exact .done ((dispatch_iff I P δ _ (.inl _)).mpr hz)
  | tail hz _ ih => exact .step ((dispatch_iff I P δ _ (.inr _)).mpr hz) ih

private theorem run_rev (δ : I.ctx Δ) {p : I.val (M.packet M.sites)} {v : I.val R}
    (h : Rel.Run (I.model.interp (dispatch M.sites P.block)) δ p v) :
    P.Runs I (decode p) v := by
  induction h with
  | @done p v hz =>
    apply Program.Runs.ret
    apply (dispatch_iff I P δ _ (.inl _)).mp
    rw [encode_decode]
    exact hz
  | @step p q v hz _ ih =>
    refine .tail ?_ ih
    apply (dispatch_iff I P δ _ (.inr _)).mp
    change Sum.inr (decode q).encode ∈ I.model.interp (dispatch M.sites P.block) (δ, (decode p).encode)
    rw [encode_decode, encode_decode]
    exact hz

theorem run_iff (δ : I.ctx Δ) (c : Call M I.ground) (v : I.val R) :
    Rel.Run (I.model.interp (dispatch M.sites P.block)) δ c.encode v ↔ P.Runs I c v :=
  ⟨fun h => decode_encode c ▸ run_rev I P δ h, run_fwd I P δ⟩

private theorem term_start (γ : I.ctx Γ) (v : I.val R) :
    v ∈ I.model.interp P.term γ ↔
      Sum.inl v ∈ I.model.interp P.main.step γ ∨
        ∃ p, Sum.inr p ∈ I.model.interp P.main.step γ ∧
          Rel.Run (I.model.interp (dispatch M.sites P.block (Δ := M.packet M.sites :: Γ))) (γ, p) p v := by
  rw [Program.term, Interp.interp, Interp.interp, Interp.interp, Interp.interp, rel.pure_bind]
  constructor
  · rintro ⟨a | p, ha, hv⟩
    · have eq : v = a := hv
      exact .inl (eq ▸ ha)
    · exact .inr ⟨p, ha, hv⟩
  · rintro (hv | ⟨p, hp, hr⟩)
    · exact ⟨.inl v, hv, rfl⟩
    · exact ⟨.inr p, hp, hr⟩

theorem term_results (γ : I.ctx Γ) : I.model.interp P.term γ = P.results I γ := by
  ext v
  refine (term_start I P γ v).trans ?_
  constructor
  · rintro (h | ⟨p, h, hr⟩)
    · exact .inl ((step_iff I P.main γ (.inl _)).mp h)
    · obtain ⟨c, rfl⟩ := transfers.surjective p
      exact .inr ⟨c, (step_iff I P.main γ (.inr c)).mp h, (run_iff I P _ _ _).mp hr⟩
  · rintro (h | ⟨c, h, hr⟩)
    · exact .inl ((step_iff I P.main γ (.inl _)).mpr h)
    · exact .inr ⟨c.encode, (step_iff I P.main γ (.inr c)).mpr h, run_fwd I P _ hr⟩

theorem lexical_results (γ : I.ctx Γ) :
    I.model.interpL P.lexical.tr γ = Sum.inr '' P.results I γ := by
  rw [← term_results, Program.lexical, Rgn.tr, I.model.interpL_C, Rgn.tr,
    LTm.proj, Interp.interpL, Interp.interpL, Interp.interpL, Interp.interpP]
  ext z
  change (∃ x ∈ I.model.interp P.term γ, z = Sum.inr x) ↔ _
  exact ⟨fun ⟨x, h, e⟩ => ⟨x, h, e.symm⟩, fun ⟨x, h, e⟩ => ⟨x, h, e.symm⟩⟩

theorem infinite_iff (γ : I.ctx Γ) : P.InfiniteLoop I γ ↔ P.Infinite I γ := by
  constructor
  · rintro ⟨p, hm, h⟩
    refine ⟨fun n => decode (p n), ?_, fun n => ?_⟩
    · apply (step_iff I P.main γ (.inr _)).mp
      change Sum.inr (decode (p 0)).encode ∈ I.model.interp P.main.step γ
      rwa [encode_decode]
    · let δ : I.ctx (M.packet M.sites :: Γ) := (γ, p 0)
      apply (dispatch_iff I P δ _ (.inr _)).mp
      change Sum.inr (decode (p (n + 1))).encode ∈
        I.model.interp (dispatch M.sites P.block) (δ, (decode (p n)).encode)
      rw [encode_decode, encode_decode]
      exact h n
  · rintro ⟨c, hm, h⟩
    let δ : I.ctx (M.packet M.sites :: Γ) := (γ, (c 0).encode)
    exact ⟨fun n => (c n).encode, (step_iff I P.main γ (.inr _)).mpr hm,
      fun n => (dispatch_iff I P δ _ (.inr _)).mpr (h n)⟩

theorem next_close {k : M.Kind} {E : Ctx M.sig} (i : M.Site k E)
    (ρ : Ren E Δ) (δ : I.ctx Δ) (a : I.val (M.arg k)) :
    P.next I (resume (I.close i ρ δ) a) = (P.block i).eval I (I.model.ren ρ δ, a) := by
  unfold Runtime.close
  rw [resume, Datum.load_store, Program.next, I.locals_pack]

end SSA.Closure.Proofs
