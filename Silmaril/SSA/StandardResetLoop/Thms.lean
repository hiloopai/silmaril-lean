module

public import Silmaril.SSA.StandardResetLoop.Round.Thms
public import Silmaril.SSA.StandardResetLoop.Observation.Thms
import Silmaril.Proofs.SSA.StandardResetLoop.Invariant
import Silmaril.Proofs.SSA.StandardResetLoop.Witness
import Silmaril.Proofs.SSA.StandardResetLoop.Deterministic

/-!
# Nonadmissibility of precise fix-ignores for the five standard contracts

New syntactic result about **Neel Krishnaswami**'s *ssa-v2*, base §4.9.
See the [notice](../../../NOTICES/KrishnaswamiSSA/README.md) and
[comparison](../../../docs/ssa/ssa-v2/comparisons/standard-reset-loop.md).
-/

public section
namespace SSA.StandardResetLoop
open StandardReset Ref SepAlg Silmaril.SSA.FixIgnores

/-- Every rule of the original calculus, including both simulation
cases, preserves the test at every compatible frame. -/
theorem respects {j} (d : Der sg E j) : Test j := Proofs.invariant d

/-- The same inhabited heap admits renewed progress only on the left. -/
theorem distinguishes :
    Productive (loop.den sample .unit) ((Heap.single 0 (.num 0)).union (edge 1 2)) ∧
    ¬ Productive ((hv wide loop).den sample .unit) ((Heap.single 0 (.num 0)).union (edge 1 2)) :=
  Proofs.distinguishes

/-- A precise reset is nominally an identity whenever the combined
input assertion is a subsingleton at each argument and environment. -/
theorem reset_identity {Γ : Ctx sig} {T : sig.Ty} {P Q : Assn I (T :: Γ)}
    (prec : Silmaril.SSA.FixIgnores.Precise Q) (un : ∀ γ x, ((inv P Q).at γ x).Subsingleton) :
    AgreeLab (entry Q) .stoup (inv P Q) := Proofs.reset_identity prec un

theorem singleton (γ : I.env ctx) (x : I.ty U) : (header.at γ x).Subsingleton :=
  Proofs.singleton γ x

/-- Nominally the round just jumps back, on every visible frame. -/
theorem body_agrees : AgreeLab body (.snd .stoup) header := Proofs.body_agrees

theorem semantic_effects : ValidLab .part (exits.set Fx.one) body (header.set Fx.one) :=
  Proofs.semantic_effects

/-- The original body is even totally typed with effects forgotten. -/
theorem total_round : Der sg E (.lab .tot exits body header) := by
  have d : Der sg E (.lab .tot exits (.snd .stoup) header) := .snd .stoup
  rw [←same_domain] at d ⊢
  exact ResourceLaws.hv_of_typed (BaseStructure.heapSubst ℕ) StandardReset.precise Std.supp_punit d

/-- No derivation assigns this round ro, det or nb on the printed
input domain, in either mode and with arbitrary output effects. -/
theorem no_effect {m : Mode} {φ : Fx} {π : Pred} (p : φ.has π) (J : LTyR I ctx (.prod L L)) :
    ¬ Der sg E (.lab m J body (header.set φ)) := fun d => by
  have h := respects d sample .unit π
  rw [LTyR.fx_set_apply,LTyR.at_set] at h
  exact Proofs.not_quiet (h p _ inhabited _ _ (join_emp _))

/-- No choice of output contract permits this derivation. -/
theorem not_derived (J : LTyR I ctx L) : ¬ Der sg E (.eqLab J loop (hv wide loop) header) := by
  intro d
  exact distinguishes.2 ((respects d sample .unit _ inhabited _ _ (join_emp _)).1.mp distinguishes.1)

/-- Both endpoints are defined and the printed round equation is
derivable. Nominal equality holds, but the loop equation is underivable. -/
theorem separation :
    Silmaril.SSA.FixIgnores.Precise wide ∧
    Der sg E (.eqLab exits modified (hv wide modified) header) ∧
    Der sg E (.lab .part header loop header) ∧
    Der sg E (.lab .part header (hv wide loop) header) ∧
    EqLab header loop (hv wide loop) header ∧
    ¬ Der sg E (.eqLab header loop (hv wide loop) header) :=
  ⟨precise,premise,endpoints.1,endpoints.2,agreement.1,not_derived header⟩

end SSA.StandardResetLoop
