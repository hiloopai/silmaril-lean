module

public import Silmaril.SSA.SSAClosurePaths.Schedule.Defs
import Silmaril.Proofs.SSA.SSAClosurePaths.Anf

/-! # Exact jump accounting for the shared compiler -/

public section

namespace SSA.Closure.Paths

variable {M : Schema} (I : Runtime M) {Γ Δ L N : Ctx M.sig} {Z : Type}

/-- A recursive jump consumes one observation before re-entering its block. -/
theorem group_jump (s : Bool) (W : Blocks M.sig Γ L N) (γ : I.ctx Γ)
    (k : Target I L → Process I Z) {A} (i : Var N A) (v : I.val A) :
    group I s W γ k (.mk i v) =
      Process.tick (region I s (W i) (γ, v) (cat (group I s W γ k) k)) :=
  Proofs.group_eq I s W γ k i v

/-- Moving a group through instructions and merging it with inner
declarations leaves the entire action schedule unchanged. -/
theorem collect_runs (β : Ord.SRgn M.sig Γ (N ++ L))
    (W : ∀ ⦃A⦄, Var N A → Ord.SRgn M.sig (A :: Γ) (N ++ L))
    (γ : I.ctx Γ) (k : Target I L → Process I Z) :
    region I false (Ord.SRgn.whS N β W).rgn γ k =
      region I false (.wh N β.rgn (fun _ x => (W x).rgn)) γ k :=
  Proofs.collect I γ k β rfl W

theorem bind_runs {ε : Eff} {A : M.T} (a : Tm M.sig ε Γ A) (ρ : Ren Γ Δ)
    (r : Ord.ARgn M.sig (A :: Δ) L) (δ : I.ctx Δ) (k : Target I L → Process I Z) :
    region I true (Sharing.bind a ρ r).rgn δ k =
      term I a (I.model.ren ρ δ) (fun x => region I true r.rgn (δ, x) k) :=
  Proofs.binding I a ρ r δ k

theorem strict_runs (r : Ord.ARgn M.sig Γ L) (γ : I.ctx Γ) (k : Target I L → Process I Z) :
    region I false r.ssa.rgn γ k = region I true r.rgn γ k :=
  Proofs.strict I r γ k

/-- Every observed internal transfer of the strict program is accounted
for by an original group, a selected arm, a join or a loop transfer. -/
theorem normalize_runs (r : Rgn M.sig Γ L) (γ : I.ctx Γ) (k : Target I L → Process I Z) :
    region I false (Sharing.normalize r).ssa.rgn γ k = region I true r γ k :=
  (strict_runs I _ γ k).trans (Proofs.normalized I r γ k)

end SSA.Closure.Paths
