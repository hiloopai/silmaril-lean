module

public import Silmaril.SSA.SSAClosurePaths.Source.Defs
import Silmaril.Proofs.SSA.SSAClosurePaths.Source
import Silmaril.Proofs.SSA.SSAClosurePaths.Loop

/-! # Adequacy of the scheduled CPS activations -/

public section

namespace SSA.Closure.Paths.Source

variable {M : Schema} (I : Runtime M) {Γ : Ctx M.sig} {R : M.T} {Z : Type}

/-- Forgetting the scheduled jumps and the response history recovers
the original nondeterministic outcome relation. -/
theorem body_exec (b : Body M R Γ) (γ : I.ctx Γ) (v : Outcome I R) :
    (∃ w, (body I b γ).Exec w v) ↔ v ∈ b.eval I γ :=
  Proofs.body_exec I b γ v

variable (P : Program M Γ R)

theorem activation_exec (c : Call M I.ground) (v : Outcome I R) :
    (∃ w, (activate I P c).Exec w v) ↔ v ∈ P.next I c :=
  Proofs.activation_exec I P c v

theorem dispatch_run {Δ : Ctx M.sig} (δ : I.ctx Δ) (c : Call M I.ground)
    (k : I.val (.sum R (M.packet M.sites)) → Process I Z) :
    term I (dispatch M.sites P.block) (δ, c.encode) k =
      (activate I P c).run (k ∘ outcomes I R) :=
  Proofs.dispatch_run I P δ c k

theorem step_iff (γ : I.ctx Γ) (x y : Option (Call M I.ground)) :
    (∃ w, (machine I P γ).Step x w y) ↔
      ∃ c, y = some c ∧ Sum.inr c ∈ x.elim (P.main.eval I γ) (P.next I) :=
  Proofs.source_step I P γ x y

theorem forever_iff (γ : I.ctx Γ) : (machine I P γ).Forever none ↔ P.Infinite I γ :=
  Proofs.source_forever I P γ

theorem lexical_run (γ : I.ctx Γ) :
    region I true P.lexical γ Process.ret = (machine I P γ).run none :=
  Proofs.source_run I P γ

end SSA.Closure.Paths.Source
