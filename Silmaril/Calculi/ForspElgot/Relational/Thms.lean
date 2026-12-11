module

public import Silmaril.Calculi.ForspElgot.Relational.Defs
public import Silmaril.Calculi.ForspElgot.Thms
public import Silmaril.Calculi.ForspTyped.Thms
import Silmaril.Proofs.Calculi.ForspElgot.Relational

/-! # Exact finite observations for arbitrary operational primitive relations -/

public section
namespace Silmaril.Calculi.ForspElgot

open Forsp Elgot
open scoped Elgot.Nondet

universe u

variable {S D P W : Type} [DecidableEq S] (rules : Rules S W) (spec : PrimSpec S D P W)

/-- Soundness and completeness for finite terminal runs, including errors.
Neither stuckness nor an infinite path contributes a result. -/
theorem mem_denoteConfig (c : ListConfig S D P W) (o : ForspTyped.Partial.Outcome S D P W) :
    o ∈ₘ denoteConfig rules (relational spec) c ↔
      ∃ n, Runs rules spec n c (ForspTyped.Partial.result o) :=
  Proofs.mem_denoteConfig rules spec c o

/-- An iteration-preserving observation into the powerset monad suffices,
provided it interprets each primitive as exactly the specified replies. -/
theorem observed_denoteConfig {m : Type → Type u} [Monad m] [Iterate m]
    (φ : IterHom m SetM) (h : HandlerM m S D P (Env S D P) (Stack S D P) W)
    (agree : φ.handler h = relational spec)
    (c : ListConfig S D P W) (o : ForspTyped.Partial.Outcome S D P W) :
    o ∈ₘ φ.map (denoteConfig rules h c) ↔
      ∃ n, Runs rules spec n c (ForspTyped.Partial.result o) := by
  rw [map_denoteConfig, agree, mem_denoteConfig]

/-- Agreement with the independent least solution of the recursive call equations. -/
theorem mem_code (expr : Obj S D P) (st : ListStore S D P W)
    (o : ForspTyped.Partial.Outcome S D P W) :
    o ∈ₘ code rules (relational spec) expr st ↔ ForspTyped.Partial.denote rules spec expr st o :=
  (mem_denoteConfig rules spec _ o).trans ForspTyped.Partial.adequacy.symm

/-- All and only finite executions, followed by extraction of the top value.
Underflow at extraction and faults from the machine both retain the store. -/
theorem mem_denoteValue (expr : Obj S D P) (st : ListStore S D P W)
    (v : Except (Fault S) (Obj S D P) × ListStore S D P W) :
    v ∈ₘ (denoteValue rules (relational spec) expr).run.run st ↔
      ∃ o, (∃ n, Runs rules spec n ⟨.code expr, st, []⟩ (ForspTyped.Partial.result o)) ∧
        v = valueResult o := by
  simp only [denoteValue, ExceptT.run_mk, StateT.run, Nondet.mem_bind_iff, code,
    mem_denoteConfig, Function.comp_apply, Nondet.mem_pure_iff]

/-- For a total deterministic handler, absence of a finite result means divergence. -/
theorem empty_iff_diverges (h : ListHandler S D P W) (expr : Obj S D P) (st : ListStore S D P W) :
    (∀ o, ¬ o ∈ₘ code rules (relational (graph h)) expr st) ↔
      Diverges rules (graph h) ⟨.code expr, st, []⟩ := by
  simp only [mem_code, ForspTyped.Partial.empty_iff_diverges]

open ForspTyped

/-- On a related input, erased simply typed code has precisely one outcome.
Its environment and stack represent the typed denotation, including functions. -/
theorem typed_code {Γ Δ : Ctx} {s t : Shape} (p : Code Γ s Δ t) {b : Reference.Value}
    {st : Reference.State} {x : ForspTyped.Env Γ × s.Meaning}
    (hb : Relabel p.erase b) (hx : Related Γ s x st) :
    ∃ out, Silent st.world out.world ∧ Related Δ t (p.denote x) out ∧
      code Reference.rules (relational (graph Reference.handler)) b st = pure (.ok out) :=
  Proofs.typed_code p hb hx

end Silmaril.Calculi.ForspElgot
