module

public import Silmaril.SSA.MixedSCBounds.Upper.Defs

public section
namespace Silmaril.Proofs.SSA.MixedSCBounds
open Silmaril.SSA.MixedSCBounds
open _root_.SSA SSA.Nom SSA.RAV
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

private theorem take {R : Type} [Nominal 𝔸 R] {l : 𝔸} {m n : Logs 𝔸}
    {r : Trail 𝔸} {f : Trail 𝔸 → Set (R × Logs 𝔸)} {b : R}
    (e : m.val l = some ⟨r⟩) (h : (b, n) ∈ f r) :
    ∃ O, access l m f = some O ∧ Res.mk ∅ (b, n) ∈ O ∧
      ∅ ⊆ supp (𝔸 := 𝔸) (b, n) ∧ Disjoint ∅ (supp (𝔸 := 𝔸) m) := by
  unfold access
  rw [e]
  exact ⟨_, rfl, ⟨_, h, rfl⟩, Finset.empty_subset _, Finset.disjoint_empty_left _⟩

theorem flat_cas {l : 𝔸} {m n : Logs 𝔸} {r : Trail 𝔸} {w u : Val 𝔸}
    {b : Val 𝔸 ⊕ PUnit.{1}} {B : Finset 𝔸} (e : m.val l = some ⟨r⟩) :
    (flat 𝔸).ActStep ⟨.inr .cas, (l, w, u)⟩ m B b n ↔
      B = ∅ ∧ (b, n) ∈ compareLog l w u m r := by
  constructor
  · rintro ⟨O, he, hm, hsub, _⟩
    change access l m (compareLog l w u m) = some O at he
    simp only [access, e, Option.map_some] at he
    cases he
    obtain ⟨p, hp, eq⟩ := hm
    obtain ⟨rfl, hd⟩ := Res.eq_of_mk_eq_mk_empty eq.symm
    exact ⟨disjoint_self.mp (hd.mono_right hsub), hp⟩
  · rintro ⟨rfl, hp⟩
    exact take e hp

variable (k : (Atomic.asig 𝔸).Kind) (a : (Atomic.asig 𝔸).Arg k)
  {V U : RA.View 𝔸} {m n : Mem 𝔸} {B : Finset 𝔸}

/-- A missing address faults even with views. Race faults need
not be visible after projection. No chain premise here. -/
theorem flat_fault (hf : (flat 𝔸).step ⟨k, a⟩ (logs m) = none) :
    (Atomic.mach 𝔸).step ⟨k, (a, V)⟩ m = none := by
  by_contra hn
  cases k with
  | inl k =>
    cases k with
    | alloc | flip => cases hf
    | read =>
      obtain ⟨h, e, _⟩ := read_ne_none hn
      simp only [flat, flatStep, access, logs_some e, Option.map_some] at hf; cases hf
    | write =>
      obtain ⟨l, v⟩ := a
      obtain ⟨h, e, _⟩ := write_ne_none hn
      simp only [flat, flatStep, access, logs_some e, Option.map_some] at hf; cases hf
    | free =>
      obtain ⟨h, e, _⟩ := free_ne_none hn
      simp only [flat, flatStep, access, logs_some e, Option.map_some] at hf; cases hf
  | inr k =>
    cases k with
    | allocAt => cases hf
    | cas =>
      obtain ⟨l, w, u⟩ := a
      obtain ⟨h, e, _⟩ := Atomic.cas_ne_none hn
      simp only [flat, flatStep, access, logs_some e, Option.map_some] at hf; cases hf
    | xchg =>
      obtain ⟨l, u⟩ := a
      obtain ⟨h, e, _⟩ := Atomic.xchg_ne_none hn
      simp only [flat, flatStep, access, logs_some e, Option.map_some] at hf; cases hf
    | unshare =>
      obtain ⟨h, e, _⟩ := Atomic.unshare_ne_none hn
      simp only [flat, flatStep, access, logs_some e, Option.map_some] at hf; cases hf

private theorem alloc_project {v : Val 𝔸} {b : 𝔸}
    (hs : (RAV.mach 𝔸).ActStep ⟨.alloc, (v, V)⟩ m B (b, U) n) :
    (flat 𝔸).ActStep ⟨.inl .alloc, v⟩ (logs m) B b (logs n) := by
  obtain ⟨O, he, hm, hb, _⟩ := hs
  obtain ⟨rfl, hf, hv, _, t, ht, _, rfl⟩ := alloc_mem he hm hb
  rw [logs_wr]
  have hl : b ∉ supp (𝔸 := 𝔸) (logs m) := fun h => hf (supp_logs m h)
  refine ⟨_, rfl, ⟨b, hl, hv, rfl⟩, ?_, Finset.disjoint_singleton_left.mpr hl⟩
  erw [supp_prod, supp_name]
  exact Finset.subset_union_left

/-- S2. The RA step keeps its entire reply and binder in SC♭.
Consecutiveness forces every read-modify-write to use the last slot. -/
theorem flat_project (hc : Atomic.Chain m) {b : (Atomic.asig 𝔸).Ret k}
    (hs : (Atomic.mach 𝔸).ActStep ⟨k, (a, V)⟩ m B (b, U) n) :
    (flat 𝔸).ActStep ⟨k, a⟩ (logs m) B b (logs n) := by
  obtain ⟨O, he, hm, hb, hd⟩ := hs
  have hn : (Atomic.mach 𝔸).step ⟨k, (a, V)⟩ m ≠ none := by rw [he]; exact Option.some_ne_none _
  cases k with
  | inl k =>
    cases k with
    | alloc => exact alloc_project ⟨O, he, hm, hb, hd⟩
    | flip =>
      obtain ⟨rfl, _, rfl⟩ := flip_mem (u := a) he hm hb
      exact ⟨_, rfl, ⟨_, rfl⟩, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
    | read =>
      obtain ⟨h, e, _⟩ := read_ne_none hn
      obtain ⟨_, rfl, rfl, _, hmn⟩ := read_mem e he hm hb
      subst n
      exact take (R := Val 𝔸) (f := fun r => {(r.last, logs m)}) (logs_some e) rfl
    | write =>
      obtain ⟨l, v⟩ := a
      obtain ⟨h, e, _⟩ := write_ne_none hn
      obtain ⟨_, rfl, t, ht, _, _, _, rfl⟩ := write_mem e he hm hb
      erw [logs_wr]
      exact take (R := PUnit.{1}) (f := fun _ => {(.unit, (logs m).insert l ⟨Trail.one v⟩)}) (logs_some e) rfl
    | free =>
      obtain ⟨h, e, _⟩ := free_ne_none hn
      obtain ⟨_, rfl, _, rfl⟩ := free_mem e he hm hb
      erw [logs_remove]
      exact take (R := PUnit.{1}) (f := fun _ => {(.unit, (logs m).erase a)}) (logs_some e) rfl
  | inr k =>
    cases k with
    | allocAt => exact alloc_project ⟨O, he, hm, hb, hd⟩
    | cas =>
      obtain ⟨l, w, u⟩ := a
      obtain ⟨h, e, _⟩ := Atomic.cas_ne_none hn
      obtain ⟨_, rfl, t, p, hr, hh⟩ := Atomic.cas_mem e he hm hb
      refine (flat_cas (logs_some e)).mpr ⟨rfl, ?_⟩
      rcases hh with ⟨hne, rfl, _, rfl⟩ | ⟨eq, free, rfl, _, rfl⟩
      · exact .inl ⟨_, trail_member hr.1, hne, rfl⟩
      · obtain ⟨rfl, rfl⟩ := (hc l h e).reads_eq_last hr free
        rw [logs_insert, trail_append]
        exact .inr ⟨eq, rfl⟩
    | xchg =>
      obtain ⟨l, u⟩ := a
      obtain ⟨h, e, _⟩ := Atomic.xchg_ne_none hn
      obtain ⟨_, rfl, t, p, hr, free, rfl, _, rfl⟩ := Atomic.xchg_mem e he hm hb
      obtain ⟨rfl, rfl⟩ := (hc l h e).reads_eq_last hr free
      rw [logs_insert, trail_append]
      exact take (R := Val 𝔸) (f := fun r => {(r.last, (logs m).insert l ⟨r.push u⟩)}) (logs_some e) rfl
    | unshare =>
      obtain ⟨h, e, _⟩ := Atomic.unshare_ne_none hn
      obtain ⟨_, rfl, t, p, t', ht, hr, free, _, _, rfl, _, rfl⟩ := Atomic.unshare_mem e he hm hb
      obtain ⟨_, rfl⟩ := (hc a h e).reads_eq_last hr free
      erw [logs_wr]
      exact take (R := Val 𝔸) (f := fun r => {(r.last, (logs m).insert a ⟨Trail.one r.last⟩)}) (logs_some e) rfl

end Silmaril.Proofs.SSA.MixedSCBounds
