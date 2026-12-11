module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Values

/-! # Numerical readbacks in one Isabelle/HOL room -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Slots
open Core Standard.VerifiedTargets.Emitted
universe u

def terms (rows : List Row) := rows.filterMap (·.term? true .bool)

def used (rows : List Row) : ImportsTable F := ⟨name,(terms rows).flatMap Lem.ToHOL.refs⟩
def locals (rows : List Row) := (terms rows).flatMap Lem.ToHOL.domains

variable {rows : List Row} {p : Row} {v : Closed F .bool}

noncomputable section

theorem slot_iff {r s} (hr : r ∈ (used rows).instances) (hs : s ∈ (used rows).instances) :
    (used rows).slot r = (used rows).slot s ↔ (name r, r.type) = (name s, s.type) :=
  (used rows).slot_eq_iff (fun _ _ _ _ h => symbol_unique (Prod.mk.inj h).1 (Prod.mk.inj h).2) hr hs

abbrev room (rows : List Row) :=
  (Isabelle.rooms.{u} Isabelle.HOL.axioms).obj ((used rows).layout (locals rows)).sign

def sentence (hit : p ∈ rows) (e : p.term? true .bool = some v) :=
  let h : v ∈ terms rows := List.mem_filterMap.mpr ⟨p,hit,e⟩
  (used rows).sentence (locals rows) v (fun _ k => List.mem_flatMap.mpr ⟨v,h,k⟩)
    (fun _ k => List.mem_flatMap.mpr ⟨v,h,k⟩)

abbrev Aligned (N : (room.{u} rows).Mod) :=
  Lem.ToHOL.Representation ((used rows).binding (locals rows)) (model true) Fin.elim0 N.obj.as.object

def witness (rows : List Row) : (room.{0} rows).Mod :=
  Isabelle.HOL.model (((used rows).binding (locals rows)).model (model true) Fin.elim0)

def alignment (rows : List Row) : Aligned (witness rows) :=
  ((used rows).binding (locals rows)).representation (model true) Fin.elim0

theorem iff {N : (room.{u} rows).Mod} (A : Aligned N)
    (hit : p ∈ rows) (e : p.term? true .bool = some v) :
    Isabelle.Pure.Valid N.obj.as (sentence hit e) ↔ p.value? true .bool = some true := by
  erw [Row.value?,e,Option.map_some,Option.some.injEq]; unfold sentence; dsimp only
  exact (used rows).sentence_iff (locals rows) (model true) N A v _ _

theorem source_iff {ss k} {d : Standard.Linked .isabelle ss}
    (o : Compared d k p) (q : Shallow.NamedClaim d.development k)
    {N : (room.{u} rows).Mod} (A : Aligned N) (hit : p ∈ rows) (e : p.term? true .bool = some v) :
    Isabelle.Pure.Valid N.obj.as (sentence hit e) ↔
      @Term.value _ q.claim.origin.types _ _ q.claim.origin.runtime q.claim.checked.term Fin.elim0 = true := by
  rw [iff A hit e]; erw [o.origin q,Option.some.injEq]

/-- The named comparisons secure a decoded term even at a false source claim. -/
theorem shared_sources {ss} {d : Standard.Linked .isabelle ss} {b}
    (ok : check d b rows) :
    ∃ N : (room.{0} rows).Mod, Nonempty (Aligned N) ∧
      ∀ q ∈ d.development.claims, Batch.numerical q.key →
        ∃ p, ∃ hit : p ∈ rows, ∃ v, ∃ e : p.term? true .bool = some v, Compared d q.key p ∧
          (Isabelle.Pure.Valid N.obj.as (sentence hit e) ↔ original q = true) := by
  refine ⟨witness rows,⟨alignment rows⟩,fun q hq k => ?_⟩
  obtain ⟨a,p,h,o⟩ := covers ok hq k
  obtain ⟨v,e,_⟩ := Option.map_eq_some_iff.mp (o.origin ⟨q,a⟩)
  exact ⟨p,h,v,e,o,source_iff o ⟨q,a⟩ (alignment rows) h e⟩

abbrev Certified := {p : Row // p.value? true .bool = some true}

def Satisfied (rows : List Row) (N : (room.{u} rows).Mod) : Prop :=
  Nonempty (Aligned N) ∧ ∀ p (hit : p ∈ rows),
    ∃ v, ∃ e : p.term? true .bool = some v, Isabelle.Pure.Valid N.obj.as (sentence hit e)

private theorem valid (hit : p ∈ rows) (yes : p.value? true .bool = some true) :
    ∃ v, ∃ e : p.term? true .bool = some v, Isabelle.Pure.Valid (witness rows).obj.as (sentence hit e) := by
  obtain ⟨v,e,_⟩ := Option.map_eq_some_iff.mp yes
  exact ⟨v,e,(iff (alignment rows) hit e).mpr yes⟩

theorem witness_satisfied (cs : List Certified) : Satisfied (cs.map Subtype.val) (witness _) := by
  refine ⟨⟨alignment _⟩,fun p hit => ?_⟩
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hit
  exact valid hit c.property

theorem joint (cs : List Certified) : ∃ N, Satisfied.{0} (cs.map Subtype.val) N :=
  ⟨witness _,witness_satisfied cs⟩

theorem complete {ss} {d : Standard.Linked .isabelle ss} {b} (cs : List Certified)
    (ok : check d b (cs.map Subtype.val)) :
    Verified d (cs.map Subtype.val) ∧ ∃ N, Satisfied.{0} (cs.map Subtype.val) N := by
  refine ⟨verified ok ?_,joint cs⟩
  intro p hp; obtain ⟨c,_,rfl⟩ := List.mem_map.mp hp
  exact c.property

end
end Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Slots
