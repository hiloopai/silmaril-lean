module

public import Silmaril.SSA.RAPrograms.Defs

public section

namespace SSA.RAF.Program.Proofs

open Nom
variable {A : Type} {J K : Archive A} {U V : RAV.Views A} {L R : Table A A}
  {W Z : RA.View A}

theorem zero : Views J .zero .zero := ⟨fun _ h => (h rfl).elim, fun _ _ => rfl⟩

theorem paired_init : Paired J (.init .zero) (.init .zero) := by
  have h : Tables J (FMap.empty : Table A A) .empty := ⟨fun _ => Iff.rfl, fun he => by cases he⟩
  exact ⟨zero, h, h⟩

private theorem lookup (p : Tables J L R) (i : A) :
    Views J ((L.val i).getD .zero) ((R.val i).getD .zero) := by
  cases hl : L.val i with
  | none => rw [(p.absent i).mp hl]; exact zero
  | some u =>
    cases hr : R.val i with
    | none => cases hl.symm.trans ((p.absent i).mpr hr)
    | some v => exact p.present hl hr

theorem thread (p : Paired J U V) (i : Thr A) : Views J (U.view i) (V.view i) := by
  cases i with
  | inl j => exact lookup p.threads j
  | inr _ => exact p.main

theorem lock (p : Paired J U V) (x : A) : Views J (U.lock x) (V.lock x) := lookup p.locks x

theorem grow (g : Extends J K) (p : Paired J U V) : Paired K U V :=
  ⟨views_mono g p.main, ⟨p.threads.absent, fun a b => views_mono g (p.threads.present a b)⟩,
    ⟨p.locks.absent, fun a b => views_mono g (p.locks.present a b)⟩⟩

variable [DecidableEq A]

private theorem put (h : Tables J L R) (x : A) (k : Views J W Z) :
    Tables J (L.insert x W) (R.insert x Z) := by
  constructor
  · intro j
    by_cases e : j = x
    · subst j; simp
    · simpa [e] using h.absent j
  · intro j u v hu hv
    by_cases e : j = x
    · subst j
      simp only [FMap.val_insert_self, Option.some.injEq] at hu hv
      rwa [← hu, ← hv]
    · simp only [FMap.val_insert_of_ne _ e] at hu hv
      exact h.present hu hv

private theorem remove (h : Tables J L R) (x : A) : Tables J (L.erase x) (R.erase x) := by
  constructor
  · intro j
    by_cases e : j = x
    · subst j; simp
    · simpa [e] using h.absent j
  · intro j u v hu hv
    by_cases e : j = x
    · subst j; simp at hu
    · rw [FMap.val_erase_of_ne _ e] at hu hv
      exact h.present hu hv

theorem setView (h : Paired J U V) (i : Thr A) (k : Views J W Z) :
    Paired J (U.setView i W) (V.setView i Z) := by
  cases i with
  | inl j => exact ⟨h.main, put h.threads j k, h.locks⟩
  | inr _ => exact ⟨k, h.threads, h.locks⟩

theorem setLock (h : Paired J U V) (x : A) (k : Views J W Z) :
    Paired J (U.setLock x W) (V.setLock x Z) := ⟨h.main, h.threads, put h.locks x k⟩

theorem dropLock (h : Paired J U V) (x : A) : Paired J (U.dropLock x) (V.dropLock x) :=
  ⟨h.main, h.threads, remove h.locks x⟩

theorem dropThr (h : Paired J U V) (x : A) : Paired J (U.dropThr x) (V.dropThr x) :=
  ⟨h.main, remove h.threads x, h.locks⟩

variable [Infinite A] {D E B : Finset A} {m : RAV.Mem A}

theorem widen (h : Related D J m) (he : D ⊆ E) : Related E J m :=
  ⟨h.bound, h.cell, fun x hx => h.unused x fun hy => hx (he hy), h.names.trans he⟩

private theorem ref_names (h : Related D J m) (k : Views J W Z) : supp (𝔸 := A) W ⊆ D := by
  intro x hx
  by_contra hn
  have hb := view_bound k.justified (h.bound x)
  rw [h.unused x hn] at hb
  exact RA.View.mem_supp.mp hx (Nat.le_zero.mp hb)

private theorem table_names (h : Related D J m) (k : Tables J L R) {x : A} (hx : x ∉ D) :
    x ∈ supp (𝔸 := A) L ↔ x ∈ supp (𝔸 := A) R := by
  have dom : x ∈ L.dom ↔ x ∈ R.dom := by rw [L.hdom, R.hdom, ne_eq, ne_eq, k.absent]
  rw [FMap.mem_supp, FMap.mem_supp, dom]
  constructor
  · rintro (hd | ⟨j, u, hu, hs⟩)
    · exact .inl hd
    · have hv := lookup k j
      rw [hu] at hv
      exact (hx (ref_names h hv hs)).elim
  · rintro (hd | ⟨j, v, hv, hs⟩)
    · exact .inl hd
    · have hu := lookup k j
      rw [hv] at hu
      exact (hx (view_names h hu hs)).elim

theorem fresh_views (h : Related D J m) (k : Paired J U V) (hd : Disjoint B D) :
    Disjoint B (supp U) ↔ Disjoint B (supp V) := by
  have eqv {x : A} (hx : x ∈ B) : x ∈ supp U ↔ x ∈ supp V := by
    have hn := Finset.disjoint_left.mp hd hx
    have hu : x ∉ supp U.main := fun hs => hn (ref_names h k.main hs)
    have hv : x ∉ supp V.main := fun hs => hn (view_names h k.main hs)
    simp only [RAV.Views.supp_eq, Finset.mem_union, hu, hv, false_or,
      table_names h k.threads hn, table_names h k.locks hn]
  rw [Finset.disjoint_left, Finset.disjoint_left]
  exact ⟨fun h _ hx hy => h hx ((eqv hx).mpr hy), fun h _ hx hy => h hx ((eqv hx).mp hy)⟩

theorem records_erase (h : Related D J m) : records J (RAV.erase m) := by
  intro x
  cases h.cell x with
  | vacant e hm => simp [RAV.erase_val, hm, e, Log.empty, Log.tip, RA.Hist.empty]
  | retired he hm => obtain ⟨_, e⟩ := he; simp [RAV.erase_val, hm, e]
  | current _ _ e _ hm => simp [RAV.erase_val, hm, e]

end SSA.RAF.Program.Proofs
