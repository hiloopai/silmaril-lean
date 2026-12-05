module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.Defs
public import Silmaril.Cerberus.Bmc.CoreVariadic.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.Correctness

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit

open Core Preexec CoreVariadic

variable {σ : Type}

/-- The syntax view reconstructs the exact typed expression, not an erased
or normalized approximation. -/
theorem readBody_iff (e : Body) (s : Syntax) : readBody e = some s ↔ e = s.body :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.read_body_iff e s

/-- Exact singleton declaration, lexical keys and converter lookup checks. -/
theorem select_iff (file : TypedFile) (converter : Sym) (s : Selected) :
    select file converter = some s ↔ Matches file converter s :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.select_iff file converter s

/-- Successful projection uses the actual accepted declaration and exactly
the observations supplied to the checker. `g.checked` records their range,
layout and value checks; it does not certify how they were obtained. -/
theorem project_iff (file : TypedFile) (converter : Sym) (o : Observations) (g : Projected) :
    project file converter o = some g ↔ Matches file converter g.sourceDecl ∧ g.observed = o :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.project_exact file converter o g

/-- The actual two source occurrences, with original polarity and paths. -/
theorem Syntax.occurrences (s : Syntax) :
    occurrences [] s.body = [(Stage.create.path, s.createAction), (Stage.store.path, s.storeAction)] :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.syntax_occurrences s

/-- Both scalar actions are positive true-guard `Store(NA)` rows. The first
has an unspecified payload; the ordinary store has the observed literal. -/
theorem Projected.payloads (g : Projected) :
    g.payload .create = none ∧ g.payload .store = some g.sourceDecl.shape.literal :=
  ⟨rfl, g.checked.2.2.2.2.2⟩

/-- The unfiltered order contains create-to-store, even though `mk_preexec`
will partition their threads. There is no action contributed by the literal
or the pure pointer result. -/
theorem Projected.walk_exact (g : Projected) :
    g.walk = (⟨[g.action .create, g.action .store], [(g.aid .create, g.aid .store)]⟩ : Fragment σ) :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.walk_exact g

/-- The pin's `do_file` raw list order, including the reversed Cartesian
product ahead of the global's internal candidate and the procedure tail. -/
theorem Projected.source_exact (g : Projected) (thread : Preexec.ThreadId) (tail : SourceInput σ) :
    (g.source thread tail).actions = [g.action .create, g.action .store] ++ tail.actions ∧
      (g.source thread tail).order =
        tail.actions.reverse.map (fun a => (g.aid .store, a.id)) ++
        tail.actions.reverse.map (fun a => (g.aid .create, a.id)) ++
        [(g.aid .create, g.aid .store)] ++ tail.order ∧
      (g.source thread tail).deps = tail.deps :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.source_exact g thread tail

/-- Only the creation row is in `initialActions`; the explicit store stays
ordinary and can remain visible in generic extraction. -/
theorem Projected.partition (g : Projected) (thread : Preexec.ThreadId) (tail : SourceInput σ)
    (ht : thread ≠ tail.initialThread) (hf : g.fresh tail) :
    (g.source thread tail).build.initialActions = g.action .create :: tail.build.initialActions ∧
      (g.source thread tail).build.actions = g.action .store :: tail.build.actions :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.partition g thread tail ht hf

/-- The cross-thread internal candidate is not a same-thread `po` edge. -/
theorem Projected.no_internal_po (g : Projected) (thread : Preexec.ThreadId) (tail : SourceInput σ)
    (ht : thread ≠ tail.initialThread) :
    (g.aid .create, g.aid .store) ∉ (g.source thread tail).build.po :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.no_internal_po g thread tail ht

end Silmaril.Cerberus.Bmc.GlobalScalarInit
