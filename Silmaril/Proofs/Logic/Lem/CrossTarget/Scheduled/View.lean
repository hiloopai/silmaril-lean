module

public import Silmaril.Logic.Lem.CrossTarget.Scheduled.View
import Silmaril.Logic.Lem.Classes.Adapter.History.Thms

namespace Silmaril.Logic.Lem.CrossTarget.Scheduled.Proofs
open Elaboration Classes.Adapter

private theorem code_job {w v js z} (code : Code w js v) (tail : Extension v z)
    {a} (ha : a ∈ codeSites tail code) : a.job ∈ js := by
  induction code with
  | done => cases ha
  | claim _ _ ih | defn _ _ _ _ _ ih => exact .tail _ (ih _ ha)
  | install _ _ rest ih =>
    rcases List.mem_cons.mp ha with rfl | mem
    · exact .head _
    · exact .tail _ (ih _ mem)

public theorem file_job {t reg w fs out v} (c : Files t reg w fs out v) {a} (ha : a ∈ sites c) :
    a.job ∈ c.jobs := by
  induction c with
  | nil => cases ha
  | cons f _ ih =>
    rcases List.mem_append.mp ha with first | later
    · exact List.mem_append_left _ (code_job f.code _ first)
    · exact List.mem_append_right _ (ih later)

variable {t : Surface.Target} {ss : Sources} {d : Spine t ss} {k : Key}

public theorem policy (a : Site d.world) :
    d.policy.declaration a.through.reductFrame a.scope a.decl a.pub a.suffix.reductFrame ∨
    ∃ cs, d.policy.declarationStep a.before.frame a.scope a.decl a.pub a.suffix.reductFrame cs ∧
      ∀ c ∈ cs, c.Lowered (w := a.before) := by
  rw [Extension.reductFrame_eq, Extension.reductFrame_eq]
  obtain ⟨r, hr, h⟩ := a.install.justified
  have eq := Option.some.inj (hr.symm.trans a.rules)
  cases eq
  exact h

public theorem names_sound {w v : World} (e : Extension w v) (ks : List Key) {k c}
    (h : names e ks k = some c) : v.lookup k = some c := by
  unfold names at h
  cases hx : w.lookup k with
  | some x => rw [hx] at h; exact (e.lookup hx).trans h
  | none =>
    simp only [hx] at h
    split at h
    · exact h
    · cases h

private theorem read_extra {u r D} (i : Component u r D) {w : World} (hr : w.rules = some r)
    (ns : List u.Note) :
    i.readNotes (w := {w with notes := ns.map (i.note hr) ++ w.notes}) hr = ns ++ i.readNotes hr := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    let v := {w with notes := ns.map (i.note hr) ++ w.notes}
    exact (i.read_note (w := v) hr n).trans (congrArg (List.cons n) ih)

private theorem prepend_factories (ns ms : List Note) (s : Namespace) :
    Classes.Adapter.inventory (ns.filter (fun n => n.registration?.isSome) ++ ms) s =
      {Classes.Adapter.inventory ms s with context.factories := (ns ++ ms).filterMap Note.registration?} := by
  induction ns with
  | nil => simp only [List.filter_nil, List.nil_append, ← inventory_factories ms s]
  | cons n ns ih =>
    cases n <;> first
      | exact ih
      | exact congrArg (fun i : Inventory => i.add (.factory _ _ none)) ih

private theorem merge_suffix (all prior : List Note) (s : Namespace) (h : ∃ ns, all = ns ++ prior) :
    Classes.Adapter.inventory
      ((all.take (all.length - prior.length)).filter (fun n => n.registration?.isSome) ++ prior) s =
      {Classes.Adapter.inventory prior s with context.factories := (Classes.Adapter.inventory all s).context.factories} := by
  obtain ⟨ns, rfl⟩ := h
  rw [List.length_append, Nat.add_sub_cancel, List.take_left, prepend_factories, inventory_factories]

public theorem latest (a : Site d.world) :
    a.latest = {a.prior with context.factories := d.finalInventory.context.factories} := by
  have h := read_extra d.classes a.rules a.additions
  exact (congrArg (fun ns => Classes.Adapter.inventory ns a.scope.visible) h).trans
    (merge_suffix d.classNotes (d.classes.readNotes a.rules) _ (d.classes.read_suffix a.through a.rules))

public theorem installed (a : Site d.world) {ps rs} (h : Installed a.updated ps rs) :
    Installed d.world ps rs := by
  induction h with
  | nil => exact .nil
  | cons k r known _ ih => exact .cons (w := d.world) k r (names_sound a.through _ known) ih

private theorem loaded_suffix {w : World} {ps rs xs ys}
    (h : Installed w ps xs) (he : Installed w (rs ++ ps) ys) :
    ∃ zs, ys = zs ++ xs := by
  induction rs generalizing ys with
  | nil => exact ⟨[], he.unique h⟩
  | cons r rs ih =>
    cases he with
    | cons _ c _ rest =>
      obtain ⟨zs, rfl⟩ := ih rest
      exact ⟨c :: zs, rfl⟩

public theorem factories (a : Site d.world) {xs ys}
    (h : Installed a.before a.prior.context.factories xs)
    (he : Installed d.world d.finalInventory.context.factories ys) :
    ∃ zs, ys = zs ++ xs.map (Classes.Entry.map a.through.hom) := by
  obtain ⟨ns, hn⟩ := d.classes.read_suffix a.through a.rules
  let introNotes : List Note := ns
  let prior : List Note := d.classes.readNotes a.rules
  change d.classNotes = introNotes ++ prior at hn
  change Installed d.world (Classes.Adapter.inventory d.classNotes a.scope.visible).context.factories ys at he
  rw [inventory_factories, hn, List.filterMap_append, ← inventory_factories prior a.scope.visible] at he
  exact loaded_suffix (h.map a.through) he

end Silmaril.Logic.Lem.CrossTarget.Scheduled.Proofs
