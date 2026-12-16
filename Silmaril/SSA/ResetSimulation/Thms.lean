module

public import Silmaril.SSA.ResetSimulation.Defs
import Silmaril.Proofs.SSA.ResetSimulation.Labels
import Silmaril.Proofs.SSA.ResetSimulation.Cuts
import Silmaril.Proofs.SSA.ResetSimulation.Cancel
import Silmaril.Proofs.SSA.ResetSimulation.Simulation

/-!
# Neel Krishnaswami's fix-ignores rule by a change of loop header

New derivations in the unmodified base calculus. See the
[comparison](../../../docs/projects/compilers/ssa-v2/comparisons/reset-simulation.md).
-/

public section

namespace SSA.ResetSimulation

open Nom SepAlg Ref BaseStructure Silmaril.SSA.FixIgnores

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {k l : S.LTy} {A : S.Ty}
  {𝓔 : EffAlg I} {Sg : Specs I} {L : LTyR I Γ l} {m : Mode} {P Q : Assn I (A :: Γ)}

variable (g : EffectSubst 𝓔) (hq : Silmaril.SSA.FixIgnores.Precise Q)
  (hA : ∀ x : I.ty A, supp (𝔸 := 𝔸) x = ∅)

include g hq in
/-- The change of state is total. Its effect contains no inhale. -/
theorem simulator :
    Der Sg 𝓔 (.lab .tot ((rest P).set Fx.one) (remove Q .stoup)
      ((inv P Q).set (𝓔.fx (Γ := A :: Γ) (𝓔.seq 𝓔.exhale 𝓔.one)))) :=
  Proofs.simulator g hq

variable {u : RTm I Γ l (.lab (.arr A))}

include g hq hA

/-- Exhale into a refill label is the original entry reset. -/
theorem factor (hu : Der Sg 𝓔 (.lab .part L u (inv P Q))) :
    Der Sg 𝓔 (.eqLab L (remove Q (refill Q u)) (hv Q u) (inv P Q)) :=
  Proofs.factor g hq hA hu

/-- Lift removal after reset at a single jump to the recursive label. -/
theorem cancel_of_absorb
    (absorb : Der Sg 𝓔 (.eqReg (rest P).wk
      (RTm.havoc Q (.exhale .unit Q.wk (RTm.app .stoup (.var .z)).wk))
      (.exhale .unit Q.wk (RTm.app .stoup (.var .z)).wk) (P.star Q))) :
    Der Sg 𝓔 (.eqLab (rest P) (hv Q (remove Q .stoup)) (remove Q .stoup) (inv P Q)) :=
  Proofs.cancel_of_absorb g hq hA absorb

/-- Global availability allows §4.8 inhale-exhale to cancel the middle two steps. -/
theorem available_cancel (av : (Q.wk (A := .unit)).Avail) :
    Der Sg 𝓔 (.eqLab (rest P) (hv Q (remove Q .stoup)) (remove Q .stoup) (inv P Q)) :=
  Proofs.available_cancel g hq hA av

variable (cancel : Der Sg 𝓔 (.eqLab (rest P) (hv Q (remove Q .stoup)) (remove Q .stoup) (inv P Q)))

include cancel

variable {K : LTyR I Γ k} {s : RTm I Γ l (.lab k)}
  {t : RTm I Γ (.prod k (.arr A)) (.lab (.arr A))}
  (ht : Der Sg 𝓔 (.lab .part (.prod K (inv P Q)) t (inv P Q)))
  (hqcut : Der Sg 𝓔 (.lab .part (.prod K (inv P Q)) (onBack Q t) (inv P Q)))
  (cut : Der Sg 𝓔 (.lab .part (.prod K (rest P)) (t.ssubst (back Q)) (inv P Q)))
  (double : Der Sg 𝓔 (.lab .part (.prod K (rest P)) ((onBack Q t).ssubst (back Q)) (inv P Q)))
  (premise : Der Sg 𝓔 (.eqLab (.prod K (inv P Q)) (onBack Q t) (hv Q (onBack Q t)) (inv P Q)))

include ht hqcut cut double premise

/-- The M9 premise implies the simulation square for deterministic removal. -/
theorem square :
    Der Sg 𝓔 (.eqLab (.prod K (rest P)) (t.ssubst (back Q)) (remove Q (shifted Q t)) (inv P Q)) :=
  Proofs.square g hq hA cancel ht hqcut cut double premise

/-- The original §4.9 equation for arbitrary partially typed rounds.
Only removal needs a deterministic effect. The two extra cuts require typings, never equations. -/
theorem fix_ignores
    (det : (𝓔.fx (Γ := A :: Γ) (𝓔.seq 𝓔.exhale 𝓔.one)).det)
    (hs : Der Sg 𝓔 (.lab .part L s K)) :
    Der Sg 𝓔 (.eqLab L (.fix s t) (hv Q (.fix s t)) (inv P Q)) :=
  Proofs.fix_ignores g hq hA cancel ht hqcut cut double premise det hs

omit g hA cancel ht hqcut cut double premise

/-- Stoup substitution (S4) discharges all three cut typings for a scoped round. -/
theorem cuts (a : Structural 𝓔)
    (ht : Scoped Sg 𝓔 True (.lab .part (.prod K (inv P Q)) t (inv P Q))) :
    Der Sg 𝓔 (.lab .part (.prod K (inv P Q)) (onBack Q t) (inv P Q)) ∧
    Der Sg 𝓔 (.lab .part (.prod K (rest P)) (t.ssubst (back Q)) (inv P Q)) ∧
    Der Sg 𝓔 (.lab .part (.prod K (rest P)) ((onBack Q t).ssubst (back Q)) (inv P Q)) :=
  Proofs.cuts hq a ht

include hA cancel in
/-- A scoped body and a structural effect algebra need no cut hypotheses. -/
theorem fix_scoped (a : Structural 𝓔)
    (det : (𝓔.fx (Γ := A :: Γ) (𝓔.seq 𝓔.exhale 𝓔.one)).det)
    (hs : Der Sg 𝓔 (.lab .part L s K))
    (body : Scoped Sg 𝓔 True (.lab .part (.prod K (inv P Q)) t (inv P Q)))
    (eq : Der Sg 𝓔 (.eqLab (.prod K (inv P Q)) (onBack Q t) (hv Q (onBack Q t)) (inv P Q))) :
    Der Sg 𝓔 (.eqLab L (.fix s t) (hv Q (.fix s t)) (inv P Q)) := by
  obtain ⟨h, b, d⟩ := cuts hq a body
  exact fix_ignores a.values hq hA cancel (scoped_der body) h b d eq det hs

end SSA.ResetSimulation
