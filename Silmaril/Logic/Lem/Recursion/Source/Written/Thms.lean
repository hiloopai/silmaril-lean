module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Defs
public import Silmaril.Logic.Lem.Recursion.Source.Targets.Thms
import Silmaril.Proofs.Logic.Lem.Recursion.Source.Written.Scope
import Silmaril.Proofs.Logic.Lem.Recursion.Source.Written.Meaning
import Silmaril.Proofs.Logic.Lem.Recursion.Source.Written.Jobs

/-! # Written equations, the least termination domain and total interpretations -/

public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written
open Core Reconstruction.Expression
open Elaboration (World Scope Namespace)

variable {ps : List String} {w : World} {env : Scope} {bs : List Binding} {h : Header w env bs ps}
  {I : TypeModel} {ns : Namespace} {X : Forms ps} {ls : List String} {Γ : Ctx ps.length ls.length}
  {e : Surface.ExprNode} {a : Ty ps.length} {g : Group w.frag h.sig}

/-- Other profiles keep their own handlers and may bind locals. -/
theorem denote_enclose (t : Tree h.declarations.lookup env.visible ps X ls Γ e a)
    (N : Model (w.frag.sum h.sig.fragment)) (δ : TyEnv ps.length) (other : Handler X (Site.Value δ)) :
    (enclose (ns := ns) t).denote (ps := ps) (N.reduct Hom.left) δ (Handler.sum (Scoped.meaning N δ) other) =
      t.denote (ps := ps) N δ other :=
  Proofs.denote_enclose t N δ other

variable (rows : ∀ i, Rows h (h.bindings i) (g.rules i)) {src : Binding} {δ : TyEnv ps.length}

/-- The written head has one argument, even when its result is a function. -/
theorem At.unary {i} (r : At h g src i ls Γ) : ∃ n p, src.head = .function n [p] := by
  cases r with
  | row _ u => obtain ⟨n, p, e, _⟩ := u.head; exact ⟨n, p, e⟩
  | cases _ c => obtain ⟨n, p, e, _⟩ := c.parameter; exact ⟨n, p, e⟩

include rows in
theorem jobs (mem : src ∈ bs) : Nonempty (Job h g src) := Proofs.covered rows mem

include rows in
/-- Every member input has an original clause and pattern assignment. -/
theorem reaches (x : Key h.sig δ) :
    ∃ src ∈ bs, ∃ (j : Job h g src) (ρ : Env δ j.ctx), ⟨j.member, j.rhs.input δ ρ⟩ = x :=
  Proofs.reaches rows x

variable {N : Model (w.frag.sum h.sig.fragment)}
  (data : (N.reduct Hom.left).reduct w.data = Data.model)
  (lists : (N.reduct Hom.left).reduct w.lists = Lists.model)

include data lists in
/-- No equation or termination is assumed about the simultaneous symbols. -/
theorem At.unfolding {i} (r : At h g src i ls Γ) (ρ : Env δ Γ) :
    value (r.tree (ns := ns)) N δ ρ =
      g.step (N.reduct Hom.left) (h.sig.table (N.reduct Hom.right) δ) ⟨i, r.input δ ρ⟩ :=
  Proofs.unfolding data lists δ r ρ

include data lists in
/-- Finite call depth witnesses membership in the least graph. Every
completion agrees with the direct RHS at such an input. -/
theorem At.finite {i} (r : At h g src i ls Γ) (ρ : Env δ Γ)
    (completed : g.Completes (N.reduct Hom.left) δ (h.sig.table (N.reduct Hom.right) δ))
    {v : Val δ (h.sig.cod i)}
    (hit : ∃ depth, g.eval (N.reduct Hom.left) δ depth ⟨i, r.input δ ρ⟩ = some v) :
    value (r.tree (ns := ns)) N δ ρ = v ∧ N _ (.inr (.fn i)) δ (r.input δ ρ) = v := by
  have hv := (g.mem_denote_iff _ δ _ _).mpr hit
  exact ⟨(r.unfolding data lists ρ).trans ((completed.guarded _ hv.1).trans (completed _ _ hv)), completed _ _ hv⟩

include rows data lists in
theorem equations_iff (ns : Namespace) : Equations ns g N ↔ g.Valid N :=
  Proofs.equations_iff rows ns N data lists

include rows data lists in
theorem targets_iff (ns : Namespace) : GroupTargets g N ↔ Equations ns g N :=
  groupTargets_iff.trans (equations_iff rows data lists ns).symm

variable (ns : Namespace) (M : Model w.frag) (hd : M.reduct w.data = Data.model)
  (hl : M.reduct w.lists = Lists.model) (total : ∀ δ, g.Total M δ)

include rows hd hl in
/-- The admitted primitive assignment is characterized at all inputs.
This works with any termination certificate, including a well-founded order. -/
theorem assignment_iff (old : N.reduct Hom.left = M) :
    Equations ns g N ↔ N = g.extend M total := by
  rw [equations_iff rows (old.symm ▸ hd) (old.symm ▸ hl)]
  exact ⟨g.extend_unique N M total old, fun eq => eq ▸ g.extend_valid M total⟩

include hd hl in
theorem accepted (q : Accepted w env bs ps) : Equations ns q.group (q.expand M) :=
  (equations_iff q.source (N := q.expand M) hd hl ns).mpr (q.expand_valid M)

/-- Read a private table at the original public keys after any suffix.
In an arbitrary final model the written equations and the three target
interpretations hold exactly for the table rebuilt on its old reduct. -/
theorem named_targets_iff {s : Scope} {v : World} (q : Accepted w env bs ps) (inputs : Inputs w s bs q.header)
    (tail : Elaboration.Extension q.world v) (V : Model v.frag)
    (data : ((V.reduct tail.hom).reduct Hom.left).reduct w.data = Data.model)
    (lists : ((V.reduct tail.hom).reduct Hom.left).reduct w.lists = Lists.model) :
    (∀ i, v.lookup (s.key (q.header.names.get i)) = some ((q.header.entry i).map tail.hom)) ∧
    let N := V.reduct tail.hom
    (GroupTargets q.group N ↔ Equations s.visible q.group N) ∧
    (Equations s.visible q.group N ↔ N = q.expand (N.reduct Hom.left)) := by
  refine ⟨fun i => inputs.key _ ▸ tail.lookup (q.lookup i), targets_iff q.source data lists s.visible, ?_⟩
  rw [q.expand_eq]
  exact assignment_iff q.source s.visible _ data lists (q.total _) rfl

end Silmaril.Logic.Lem.Recursion.Source.Written
