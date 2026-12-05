module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper
open Core Core.Dynamics

theorem splitBody_iff (body : Body) (c : Control) (inner : Body) :
    splitBody body = some (c, inner) ↔ body = c.typedBody inner :=
  Proofs.splitBody_iff body c inner

/-- The checked shape reconstructs the original declaration exactly, including
annotations, unit epilogue and the unevaluated fall-through default. -/
theorem select_iff (file : TypedFile) (converter fn : Sym) (s : Shape) :
    select file converter fn = some s ↔ Matches file converter fn s :=
  Proofs.select_iff file converter fn s

/-- The source path is from the original wrapped body, not the emitter's inner
projection (in which the corresponding path is `[1]`). -/
theorem occurrences (s : Shape) :
    Bmc.CoreVariadic.occurrences [] s.body = [([0, 0, 0, 0, 1], s.load.action)] :=
  Proofs.occurrences s

theorem inner_selected {file : TypedFile} {converter fn : Sym} {s : Shape}
    (checked : select file converter fn = some s) : BodyRead.select (s.innerFile file fn) fn = some s.load :=
  Proofs.inner_selected checked

theorem Prepared.inner_load {file : TypedFile} {converter fn : Sym} {o : Observations} {env : Env}
    (p : Prepared file converter fn o env) : p.inner.load = p.shape.load :=
  Proofs.inner_load p

/-- Link the unchanged emitter input to the actual file's original load path. -/
theorem Prepared.source {file : TypedFile} {converter fn : Sym} {o : Observations} {env : Env}
    (p : Prepared file converter fn o env) :
    file.funs.lookup fn = some p.shape.declaration ∧
      Bmc.CoreVariadic.occurrences [] p.shape.body = [([0, 0, 0, 0, 1], p.inner.load.action)] :=
  ⟨((select_iff _ _ _ _).mp p.selected).2.2.2.1, by rw [p.inner_load]; exact occurrences p.shape⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper
