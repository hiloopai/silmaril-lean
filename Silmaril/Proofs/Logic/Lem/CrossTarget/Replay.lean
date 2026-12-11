module

public import Silmaril.Logic.Lem.CrossTarget.Replay.Defs
public import Silmaril.Logic.Lem.Classes.Adapter.Thms

namespace Silmaril.Logic.Lem.CrossTarget.Proofs

open Core Elaboration
open Directives.Linker (compareBodiesWith)

variable {ss : Sources} {t : Surface.Target} {d : Spine t ss} {k : Key}

public theorem finalFactories (d : Spine t ss) :
    (d.finalInventory).context.factories = (d.classNotes).filterMap (fun
      | .factory x q _ => some (x, q)
      | _ => none) := by
  unfold Spine.finalInventory
  generalize d.classNotes = ns
  induction ns with
  | nil => rfl
  | cons n ns ih => cases n <;> first | exact ih | exact congrArg (List.cons _) ih

public theorem Compared_value {w : World} {s} {b : Body w.frag s} (c : Compared w k b) :
    letI := w.types
    w.lookup k = some ⟨s, c.symbol⟩ ∧ w.runtime s c.symbol = b.value w.runtime := by
  let _ := w.types
  obtain ⟨saved, stored, rfl, matched⟩ := c
  exact ⟨saved.found, (funext saved.agrees).trans
    (((compareBodiesWith w.symbolEq saved.term b).get matched).down _ w.runtime)⟩

public theorem Replay_denotes (r : Spine.Replay d k) (ok : Compared (d.world) k r.out.2) :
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
        v = Curried.uncurry δ (q.domains Ty.param) q.plain.body (w.runtime q.lower ok.symbol δ) ds := by
  let _ := (d.world).types
  obtain ⟨site, active, _⟩ := d.development.install_origin r.job
  rw [d.target_eq] at active
  obtain ⟨x, rhs, ps, hb, _, orig, defn⟩ := r.translated
  have key : r.scope.key (Classes.Adapter.primary r.scope x) = k := by simpa [hb] using r.owner
  rw [key] at orig
  have enabled : (d.world).rules.isSome := by rw [d.development.files.extension.rules_eq]; rfl
  obtain ⟨B, src, table, adm, meaning⟩ := defn.denotes enabled
  obtain ⟨found, val⟩ := Compared_value ok
  refine ⟨site, active, found, x, rhs, ps, B, src, hb, key, orig, table, adm, ?_⟩
  intro δ ds v
  rw [val]
  exact ⟨fun h => h.unique (meaning δ ds), fun e => e.symm ▸ meaning δ ds⟩

end Silmaril.Logic.Lem.CrossTarget.Proofs
