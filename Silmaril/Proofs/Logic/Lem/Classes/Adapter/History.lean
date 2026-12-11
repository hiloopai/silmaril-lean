module

public import Silmaril.Logic.Lem.Classes.Adapter.History.Defs
public import Silmaril.Logic.Lem.Classes.Adapter.Thms
public import Silmaril.Logic.Lem.Classes.Resolution.Bound.Thms

public section
namespace Silmaril.Logic.Lem.Classes.Adapter.Proofs.History

open Core
open Elaboration (Namespace World Key)
variable {w : World} {ps : List (Key × Profile)} {rs : List (Entry w.frag)}

theorem inventory_factories (ns : List Note) (scope : Namespace) :
    (inventory ns scope).context.factories = ns.filterMap Note.registration? := by
  unfold inventory
  induction ns with
  | nil => rfl
  | cons x ns ih =>
    rw [List.foldr_cons, List.filterMap_cons]
    cases x with
    | factory k r _ => exact congrArg ((k, r) :: ·) ih
    | cls | specification | definition | typeOnly | inferred | replacement => exact ih

theorem filter_class (h : Installed w ps rs) (c : Class) :
    Installed w (ps.filter (fun p => decide (p.2.cls = c))) (Search.candidates rs c) := by
  unfold Search.candidates
  induction h with
  | nil => exact .nil
  | cons k r hk _ ih =>
    by_cases hr : r.profile.cls = c
    · simpa [hr] using Installed.cons k r hk ih
    · simpa [hr] using ih

private theorem typed_factory (k : Key) (r : Entry w.frag)
    (hk : w.lookup k = some ⟨_, r.factory⟩) :
    Link.qualified? w k r.profile.builder = some ⟨r.factory, hk⟩ := by
  revert hk
  unfold Link.qualified?
  generalize w.lookup k = slot
  rintro rfl
  simp

theorem load_complete (h : Installed w ps rs) : load w ps = some ⟨rs, h⟩ := by
  induction h with
  | nil => rfl
  | cons k r hk _ ih => simp [load, r.valid, typed_factory k r hk, ih]

end Silmaril.Logic.Lem.Classes.Adapter.Proofs.History

namespace Silmaril.Logic.Lem.Classes.Proofs.History
open Core
variable {F : Fragment} {rs ss : List (Entry F)} {n N depth : Nat}
  {g : Goal n} {r : Entry F} {rank : Class → Fin N}

theorem root_iff (h : RankedDefaults rs rank) (hd : Search.bound rank g ≤ depth) :
    (∃ e, resolve rs depth g = .found e ∧ e.root = some r) ↔
      isParam g.arg = false ∧ Viable rs g r ∧
      ∃ left right, rs = left ++ r :: right ∧ ∀ q ∈ left, ¬ Viable rs g q := by
  constructor
  · rintro ⟨e, he, hr⟩
    cases resolve_selected he with
    | need => cases hr
    | use b σ eq xs rigid earlier children =>
      cases Option.some.inj hr
      exact ⟨rigid, ⟨σ, eq, fun i => (children i).derivable⟩, earlier⟩
  · rintro ⟨rigid, ⟨σ, eq, pre⟩, earlier⟩
    have sub (i : r.Index) : ∃ p : Evidence F (r.premise σ i), Selected rs p := by
      obtain ⟨p, hp⟩ := (h.derivable_iff (Nat.le_refl _)).mp (pre i)
      exact ⟨p, resolve_selected hp⟩
    let e := Evidence.use r σ eq fun i => (sub i).choose
    exact ⟨e, (h.resolve_iff hd).mpr (.use _ _ _ _ rigid earlier (fun i => (sub i).choose_spec)), rfl⟩

private theorem derives_perm (perm : rs.Perm ss) (h : Derivable rs g) : Derivable ss g := by
  induction h with
  | need p => exact .need p
  | use b σ hb eq ready _ ih => exact .use b σ (perm.mem_iff.mp hb) eq ready ih

theorem swap_changes (a b : Entry F) (diff : a ≠ b)
    (h : RankedDefaults (a :: b :: rs) rank) (hd : Search.bound rank g ≤ depth)
    (rigid : isParam g.arg = false) (ha : Viable (a :: b :: rs) g a)
    (hb : Viable (a :: b :: rs) g b) :
    resolve (a :: b :: rs) depth g ≠ resolve (b :: a :: rs) depth g := by
  have perm : (a :: b :: rs).Perm (b :: a :: rs) := .swap _ _ _
  have hs : RankedDefaults (b :: a :: rs) rank := fun r hr => h r (perm.mem_iff.mpr hr)
  obtain ⟨σ, eq, pre⟩ := hb
  have hb' : Viable (b :: a :: rs) g b := ⟨σ, eq, fun i => derives_perm perm (pre i)⟩
  obtain ⟨x, ex, hx⟩ := (root_iff h hd).mpr ⟨rigid, ha, [], _, rfl, by simp⟩
  obtain ⟨y, ey, hy⟩ := (root_iff hs hd).mpr ⟨rigid, hb', [], _, rfl, by simp⟩
  rw [ex, ey]
  intro eq
  cases Search.found.inj eq
  exact diff (Option.some.inj (hx.symm.trans hy))

end Silmaril.Logic.Lem.Classes.Proofs.History
