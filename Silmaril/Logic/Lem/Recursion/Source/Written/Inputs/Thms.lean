module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Inputs.Addition
public import Silmaril.Logic.Lem.Standard.Denotation.Recursive
import Silmaril.Proofs.Logic.Lem.Recursion.Source.Written.Inputs.Install

/-! # When do the installed equations hold at varying interpretations? -/

public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written.Inputs
open Core Elaboration Development
open Lem.Standard.Denotation.Whole (inputLaw input_iff pinned_input_iff)
open Reconstruction.Whole (Installation)
variable {w v : World} {e : Extension w v} {s : Scope} {d : Surface.Decl} {pub : Publication}
    {t : Surface.Target} (x : Installation (Curried.all t) e s d pub)

/-- All scoped constructor assumptions hold at the designated input. -/
theorem runtime_constructors (u : World) : Constructors u (runtime u) := fun c => c.law

theorem runtime_iff : meaning t x (runtime v) ↔ Curried.Matches t x :=
  Proofs.runtime_iff x

/-- A permitted input exists at the designated runtime. Recover the
original source evidence on exactly the same trees. -/
theorem recovers (h : inputLaw pinned (meaning t) x) : Curried.Matches t x :=
  (runtime_iff x).mp ((input_iff x).mp h (fixed w) (runtime v)
    ((runtime_admitted e _).mpr ⟨rfl, fun _ ha => ha.elim⟩))

/-- Full pinning at an actual batch determines the preceding runtime
as well as the new table. Fresh-reference pinning alone does not. -/
theorem pinned_iff (batch : installs e) :
    inputLaw pinned (meaning t) x ↔ Curried.Matches t x :=
  (pinned_input_iff x batch).trans (runtime_iff x)

/-- A checked definition recomputes over the preceding interpretation,
even under a policy that allows unrelated primitive values to vary. -/
theorem added_inputs {ts b} (P : InstallPolicy) (src : d.val = .value (.recursive ts [b]))
    (add : Added w v.frame e.hom (s.key (Source.name b))) (hx : Curried.Matches t x) :
    inputLaw P (meaning t) x :=
  Proofs.added_inputs x src add hx

/-- Even when the old interpretation changes, there is a realization
of the written arms. A caller may instead use any realized profile
for those same arms via `RealizedRows`. -/
theorem RealizedRows.witness {ps b pre a} {d : Curried.Dispatch w ps a}
    {M : Interpretation w.frag} {N : Interpretation v.frag}
    (law : RealizedRows v.frame s b pre d M N) (q : Curried.Parameters (ps := ps) b pre a)
    (checked : ∀ p ∈ d.premises s, p.Lowered (w := w))
    (hd : @Model.reduct M.types _ _ w.data M.terms = @Data.model M.types)
    (hl : @Model.reduct M.types _ _ w.lists M.terms = @Lists.model M.types) (hc : Constructors w M) :
    letI := M.types
    ∃ (c : v.frag.Const ⟨ps.length, a⟩) (T : Model (Spine.decl a)) (r : Curried.Parts s d), ∃ m,
      v.lookup (s.key (Source.name b)) = some ⟨_, c⟩ ∧ (∀ δ, HEq (N.terms _ c δ) (T _ .fresh δ)) ∧
      (∀ δ, Reconstruction.Expression.Realizes M.terms δ r.code r.ok (m δ)) ∧ r.Equation q M.terms m T := by
  let _ := M.types; obtain ⟨c, T, key, same, valid⟩ := law
  obtain ⟨r, existsM⟩ := Curried.parts checked; choose m hm using existsM M.terms
  exact ⟨c, T, r, m, key, same, hm, (valid hd hl hc q r).2 m hm⟩

/-- For a simultaneous group, the exact condition on a *varying*
primitive input is to rebuild the table at that input. -/
theorem group_iff {bs ps} (q : Accepted w s bs ps) (ns : Namespace) (M : Interpretation w.frag)
    (fresh : @Model M.types q.header.sig.fragment)
    (hd : @Model.reduct M.types _ _ w.data M.terms = @Data.model M.types)
    (hl : @Model.reduct M.types _ _ w.lists M.terms = @Lists.model M.types) :
    letI := M.types
    Equations ns q.group (M.terms.sum fresh) ↔ fresh = q.header.sig.model (q.eval M.terms) :=
  (equations_iff q.source (N := @Model.sum M.types _ _ M.terms fresh) hd hl ns).trans
    (Lem.Standard.Denotation.recursive_table q M fresh)

end Silmaril.Logic.Lem.Recursion.Source.Written.Inputs
