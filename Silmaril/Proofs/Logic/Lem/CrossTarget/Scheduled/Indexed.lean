module

public import Silmaril.Logic.Lem.CrossTarget.Scheduled.Thms
import Silmaril.Proofs.Logic.Lem.CrossTarget.Scheduled.View

namespace Silmaril.Logic.Lem.CrossTarget.Scheduled.Proofs
open Core Classes Classes.Grouping
variable {F G : Fragment} {n : Nat} {g : Goal n} {xs ys : List (Entry F)}

private theorem table_eq {as bs} (h : Table xs as) (k : Table xs bs) : as = bs := by
  induction h generalizing bs with
  | nil => cases k; rfl
  | cons _ _ _ _ ih => cases k with | cons _ _ _ hk => rw [ih hk]

private theorem suffix {as bs} (h : Table xs as) (k : Table (ys ++ xs) bs) :
    ∃ more, bs = more ++ as := by
  induction ys generalizing bs with
  | nil => exact ⟨[], table_eq k h⟩
  | cons r _ ih =>
    cases k with
    | cons _ h _ hk =>
      obtain ⟨more, rfl⟩ := ih hk
      exact ⟨indexed r h :: more, rfl⟩

private theorem index_map (f : Hom F G) {ks} (h : Table xs ks) :
    Table (xs.map (Entry.map f)) (ks.map (Entry.map (F := origins F) (G := origins G) (fun _ => Entry.map f))) := by
  induction h with
  | nil => exact .nil
  | cons r v o _ ih => exact .cons (r.map f) v o ih

private theorem restore_map (f : Hom F G) {a : Goal n} {e : Evidence (origins F) a} {p : Evidence F g}
    (r : Restores e p) :
    Restores (e.map (G := origins G) (fun _ => Entry.map f)) (p.map f) := by
  induction r with
  | need p => exact .need p
  | use r σ h τ eq hs xs ys hc ih =>
    exact .use (Entry.map (F := origins F) (G := origins G) (fun _ => Entry.map f) r) σ h τ eq hs _ _ ih

private theorem canonical {ks} (h : Table xs ks) {r : Entry (origins F)} (hr : r ∈ ks) :
    r.profile = index r.factory.profile := by
  induction h with
  | nil => cases hr
  | cons _ _ _ _ ih =>
    rcases List.mem_cons.mp hr with rfl | h
    · rfl
    · exact ih h

private theorem origin_eq {ks ts} (h : Table xs ks) (k : Table ys ts) {r s : Entry (origins F)}
    (hr : r ∈ ks) (hs : s ∈ ts) (same : (r.factory : Entry F) = s.factory) : r = s := by
  have prof := (canonical h hr).trans ((congrArg (fun e : Entry F => index e.profile) same).trans (canonical k hs).symm)
  cases r; cases s; cases prof; cases same; rfl

-- With the source goal fixed, the factory determines the substitution
-- and hence the source goals of the ordered children.
private theorem reflects {ks ts} (h : Table xs ks) (k : Table ys ts) {a b : Goal n}
    {e : Evidence (origins F) a} {e' : Evidence (origins F) b} {p q : Evidence F g}
    (r : Restores e p) (s : Restores e' q) (old : Selected ks e) (fresh : Selected ts e')
    (hg : a = b) (eq : p = q) : HEq e e' := by
  induction r generalizing b with
  | need i =>
    subst b
    exact heq_of_eq ((Selected.need i).unique fresh)
  | use u σ hu τ hv hi es ps kids ih =>
    cases s with
    | need => cases eq
    | use v σ' hu' τ' hv' hj fs qs kids' =>
      cases old with
      | use _ _ _ _ _ pos os =>
        cases fresh with
        | use _ _ _ _ _ pos' ns =>
          obtain ⟨l, r, hl, _⟩ := pos
          obtain ⟨l', r', hl', _⟩ := pos'
          have same := origin_eq h k (r := u) (s := v) (by simp [hl]) (by simp [hl'])
            (Option.some.inj (congrArg Evidence.root eq))
          subst v
          subst b
          have args := congrArg Subtype.val (Option.some.inj ((u.match_complete hu').symm.trans (u.match_complete hu)))
          change σ' = σ at args
          subst σ'
          cases eq
          have hs : es = fs := funext fun j => eq_of_heq
            (ih (j.cast hi.symm) (kids' (j.cast hi.symm)) (os j) (ns j) rfl rfl)
          rw [hs]

public theorem mapChoice (f : Hom F G) {shape} {p : Evidence F g} (h : Choice xs shape p) :
    Choice (xs.map (Entry.map f)) shape (p.map f) := by
  obtain ⟨_, hx, _, he, hr⟩ := h
  exact ⟨_, index_map f hx, _, he.map (G := origins G) (fun _ => Entry.map f), restore_map f hr⟩

public theorem grouped_iff {t ss} {d : Spine t ss} (a : Site d.world) {xs ys ks ts shape}
    (before : Adapter.Installed a.before a.prior.context.factories xs)
    (after : Adapter.Installed d.world d.finalInventory.context.factories ys)
    (l : Table xs ks) (r : Table ys ts) {p : Evidence a.before.frag g}
    {e : Evidence (origins a.before.frag) ⟨g.cls, shape⟩} (h : Selected ks e) (restore : Restores e p) :
    Choice ys shape (p.map a.through.hom) ↔
      ¬ Shadowed ts (e.map (G := origins d.world.frag) (fun _ => Entry.map a.through.hom)) := by
  let f := a.through.hom
  have earlier := index_map f l
  have old := h.map (G := origins d.world.frag) (fun _ => Entry.map f)
  have lifted := restore_map f restore
  obtain ⟨_, rfl⟩ := factories a before after
  obtain ⟨more, rfl⟩ := suffix earlier r
  rw [← selected_iff old more]
  refine ⟨?_, fun ok => ⟨_, r, _, ok, lifted⟩⟩
  rintro ⟨_, table, q, selected, restored⟩
  have eq := eq_of_heq (reflects earlier table lifted restored old selected rfl rfl)
  subst q
  rwa [table_eq table r] at selected

end Silmaril.Logic.Lem.CrossTarget.Scheduled.Proofs
