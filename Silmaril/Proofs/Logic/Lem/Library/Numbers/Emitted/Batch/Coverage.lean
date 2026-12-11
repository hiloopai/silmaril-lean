module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Batch.Defs

namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Batch.Proofs
open Standard.VerifiedTargets.Emitted (Fields)

variable {which : Elaboration.Key → Bool} {t ss} {d : Standard.Linked t ss} {k : Elaboration.Key} {xs : Fields}

public theorem pair (h : Compared d (.claim k) xs) :
    (∃ q : Shallow.NamedClaim d.development k, q.Holds) ∧ NativeHolds (t == .isabelle) xs := by
  cases h with
  | discrete o ok =>
    have e := o.value.symm.trans ok
    exact ⟨⟨o.named,e⟩,.inl (o.observed.trans (congrArg some e))⟩
  | real o ok =>
    have e := o.source_eq.trans ok
    exact ⟨⟨o.named,e⟩,.inr (.inl (o.observed.trans (congrArg some e)))⟩
  | projection o =>
    have e := o.source.holds
    exact ⟨⟨o.named,e⟩,.inr (.inr fun z => (o.observed z).trans (congrArg some e))⟩

public theorem member {rs rows r} (all : List.Forall₂ (Compared d) rs rows) (h : r ∈ rs) :
    ∃ xs ∈ rows, Compared d r xs := by
  induction all with
  | nil => cases h
  | cons p ps ih =>
    rcases List.mem_cons.mp h with rfl | hp
    · exact ⟨_,List.mem_cons_self,p⟩
    · obtain ⟨x,hx,ok⟩ := ih hp
      exact ⟨x,List.mem_cons_of_mem _ hx,ok⟩

/-- Duplicate names are rejected, so the checked lookup covers every
selected job, even when the caller supplies the job rather than its name. -/
private theorem unique {w : Elaboration.World} (cs : List (Elaboration.Claim w))
    {q : Elaboration.Claim w} (h : q ∈ cs) (on : which q.key)
    (nodup : ((cs.map (·.key)).filter which).Nodup) :
    cs.find? (fun x => x.key == q.key) = some q := by
  induction cs with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have ne : x.key ≠ q.key := by
        intro e
        simp only [List.map_cons, e, List.filter_cons, on, ↓reduceIte, List.nodup_cons] at nodup
        exact nodup.1 (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨q,h,rfl⟩,on⟩)
      have tail : ((xs.map (·.key)).filter which).Nodup := by
        cases v : which x.key <;> simp [v] at nodup <;> grind
      simpa [ne] using ih h tail

public theorem job {rows} (nd : (keys d which).Nodup) (ok : List.Forall₂ (Compared d) (expected d which) rows)
    {q : Elaboration.Claim d.development.world} (h : q ∈ d.development.claims) (on : which q.key) :
    ∃ xs ∈ rows, Compared d (.claim q.key) xs ∧ q.run = true ∧ NativeHolds (t == .isabelle) xs := by
  have hk : q.key ∈ keys d which := List.mem_filter.mpr ⟨List.mem_map.mpr ⟨q,h,rfl⟩,on⟩
  obtain ⟨xs,hx,eq⟩ := member (r := .claim q.key) ok (List.mem_flatMap.mpr ⟨_,hk,List.mem_cons_self⟩)
  obtain ⟨⟨v,hv⟩,tv⟩ := pair eq
  have e := Option.some.inj (v.found.symm.trans (unique _ h on nd))
  exact ⟨xs,hx,eq,e ▸ hv,tv⟩

public theorem readRaw {d : Standard.Linked .hol ss} {rows}
    (ok : List.Forall₂ (Compared d) (expected d which) rows) (c : Claim) (h : c.key ∈ keys d which) :
    ∃ xs ∈ rows, Native.readOpen c xs = some (Native.raw c) := by
  have m : Request.raw c ∈ requests .hol c.key := by cases c <;> decide +kernel
  obtain ⟨xs,hx,e⟩ := member ok (List.mem_flatMap.mpr ⟨_,h,m⟩)
  cases e with | raw r => exact ⟨xs,hx,r⟩

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Batch.Proofs
