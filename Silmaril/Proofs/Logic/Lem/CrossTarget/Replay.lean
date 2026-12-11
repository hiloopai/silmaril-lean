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

open Classes Factories

variable {l r : World}
variable {ps : List (Key × Classes.Profile)} {xs : List (Classes.Entry l.frag)}
    {ys : List (Classes.Entry r.frag)} {n : Nat} {g : Goal n}

private theorem combined (hl : Classes.Adapter.Installed l ps xs) (hr : Classes.Adapter.Installed r ps ys) :
    ∃ zs : List (Classes.Entry (fragment l r)), zs.map label = ps ∧
      zs.map (Classes.Entry.map left) = xs ∧ zs.map (Classes.Entry.map right) = ys := by
  induction hl generalizing ys with
  | nil => cases hr; exact ⟨[], rfl, rfl, rfl⟩
  | cons k a ha hl ih =>
    rcases a with ⟨p, hp, x⟩
    cases hr with
    | cons _ b hb hr =>
      rcases ih hr with ⟨zs, h, u, v⟩
      refine ⟨⟨b.profile, b.valid, k, x, b.factory, ha, hb⟩ :: zs, ?_, ?_, ?_⟩ <;>
        simp only [List.map_cons, h, u, v] <;> rfl

private theorem selected_lift {F G : Core.Fragment} (f : Hom F G) {ts : List (Classes.Entry F)}
    {y : Evidence G g} (h : Selected (ts.map (Classes.Entry.map f)) y) :
    ∃ x, Selected ts x ∧ x.map f = y := by
  induction h with
  | need p => exact ⟨.need p, .need p, rfl⟩
  | use r σ eq children ground order hs ih =>
    obtain ⟨before, after, he, hv⟩ := order
    obtain ⟨ls, rest, ht, hls, hrest⟩ := List.map_eq_append_iff.mp he
    obtain ⟨v, rs, rfl, rfl, _⟩ := List.map_eq_cons_iff.mp hrest
    choose cs hcs same using ih
    refine ⟨.use v σ eq cs, .use v σ eq cs ground ⟨ls, rs, ht, ?_⟩ hcs, ?_⟩
    · rintro t mem ⟨args, ok, sub⟩
      apply hv (t.map f) (hls ▸ List.mem_map_of_mem mem)
      exact ⟨args, ok, fun i => (Derivable.map_iff f).mpr (sub i)⟩
    · simp only [Evidence.map]
      exact congrArg (Evidence.use (v.map f) σ eq) (funext same)

public theorem factoriesAligned (hl : Classes.Adapter.Installed l ps xs) (hr : Classes.Adapter.Installed r ps ys) :
    Nonempty (Table l r ps) := by
  obtain ⟨zs, names, rfl, rfl⟩ := combined hl hr
  exact ⟨zs, names, hl, hr⟩

public theorem factoriesSelect (table : Table l r ps)
    (hl : Classes.Adapter.Installed l ps xs) (hr : Classes.Adapter.Installed r ps ys) :
    (∃ x, Selected xs (g := g) x) ↔ (∃ y, Selected ys (g := g) y) := by
  rw [hl.unique table.hol, hr.unique table.isa]
  constructor
  · rintro ⟨_, hx⟩
    obtain ⟨_, h, _⟩ := selected_lift _ hx
    exact ⟨_, h.map right⟩
  · rintro ⟨_, hy⟩
    obtain ⟨_, h, _⟩ := selected_lift _ hy
    exact ⟨_, h.map left⟩

public theorem factoriesSelected (table : Table l r ps)
    (hl : Classes.Adapter.Installed l ps xs) (hr : Classes.Adapter.Installed r ps ys)
    {x : Evidence l.frag g} {y : Evidence r.frag g} :
    Selected xs x ∧ Selected ys y ↔ ∃ t, Selected table.entries t ∧ t.map left = x ∧ t.map right = y := by
  rw [hl.unique table.hol, hr.unique table.isa]
  constructor
  · rintro ⟨px, py⟩
    obtain ⟨t, h, same⟩ := selected_lift _ px
    exact ⟨t, h, same, (h.map right).unique py⟩
  · rintro ⟨t, h, rfl, rfl⟩
    exact ⟨h.map left, h.map right⟩

end Silmaril.Logic.Lem.CrossTarget.Proofs
