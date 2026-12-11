module

public import Silmaril.Logic.Lem.CrossTarget.Replay.Defs
public import Silmaril.Logic.Lem.Classes.Adapter.Thms
import Silmaril.Proofs.Logic.Lem.CrossTarget.Replay

/-! # Denotation with the full instance table at the original source scope -/

public section
namespace Silmaril.Logic.Lem.CrossTarget

open Core Elaboration

variable {ss : Sources} {t : Surface.Target} {d : Standard.Linked t ss} {k : Key}

/-- All factory notes survive in order, including unimported and later ones. -/
theorem finalFactories (d : Standard.Linked t ss) :
    (finalInventory d).context.factories = (classNotes d).filterMap (fun
      | .factory x q _ => some (x, q)
      | _ => none) :=
  Proofs.finalFactories (Spine.standard d)

/-- Every confirmed body denotes the registered symbol at its full scheme. -/
theorem Compared.value {w : World} {s} {b : Body w.frag s} (c : Compared w k b) :
    letI := w.types
    w.lookup k = some ⟨s, c.symbol⟩ ∧ w.runtime s c.symbol = b.value w.runtime :=
  Proofs.Compared_value c

/-- For each type and dictionary assignment the original body, interpreted
at the final table, has exactly the value of the eagerly installed symbol. -/
theorem Spine.Replay.denotes {d : Spine t ss} (r : Spine.Replay d k) (ok : Compared (d.world) k r.out.2) :
    let w := d.world
    let info := d.finalInventory
    let q := r.out.1
    letI := w.types
    InSources d.source.inputs r.scope.path r.decl.val ∧ active t r.decl.val ∧
    w.lookup k = some ⟨q.lower, ok.symbol⟩ ∧
    ∃ (x : Surface.Name) (rhs : Surface.Expr) (ps : List String) (B : Classes.Backend w.frag)
        (src : Body (Classes.source w.frag) q.plain),
      Classes.Adapter.binding r.decl.val = some (x, rhs) ∧ r.scope.key (Classes.Adapter.primary r.scope x) = k ∧
      info.original r.scope k = some (ps, q) ∧ Classes.Adapter.Installed w info.context.factories B.instances ∧
      Classes.Adapter.Admitted w info.context r.scope.visible rhs (some (ps, q)) B q src ∧
      ∀ (δ : TyEnv q.plain.arity) (ds : Env δ (q.domains Ty.param)) v,
        Classes.Denotes w.runtime B.instances δ (q.arguments ds) src (fun i => i.elim0) v ↔
        v = Curried.uncurry δ (q.domains Ty.param) q.plain.body (w.runtime q.lower ok.symbol δ) ds :=
  Proofs.Replay_denotes r ok

namespace Replay
export Spine.Replay (denotes)
end Replay

end Silmaril.Logic.Lem.CrossTarget
