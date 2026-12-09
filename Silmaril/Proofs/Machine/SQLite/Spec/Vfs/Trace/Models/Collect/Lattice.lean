module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models.Collect.Defs
public import Mathlib.Order.GaloisConnection.Defs
public import Mathlib.Data.Set.Lattice.Indexed

public section

namespace Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Models

open Silmaril.Machine.SQLite.Spec.Vfs
open Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models

variable {σ N : Type}

theorem gc_postSet (R : σ → Trace N → σ → Prop) (T : TraceSet N) :
    GaloisConnection (postSet R T) (wlp R T) := by
  intro S Q
  constructor
  · intro h s hs tr htr t ht
    exact h ⟨s, hs, tr, htr, ht⟩
  · rintro h t ⟨s, hs, tr, htr, ht⟩
    exact h hs tr htr t ht

theorem gc_post_traces (R : σ → Trace N → σ → Prop) (s : σ) :
    GaloisConnection (fun T => post R T s) (traceWlp R s) := by
  intro T Q
  constructor
  · intro h tr htr t ht
    exact h ⟨tr, htr, ht⟩
  · rintro h t ⟨tr, htr, ht⟩
    exact h htr t ht

theorem post_union (R : σ → Trace N → σ → Prop) (T U : TraceSet N) (s : σ) :
    post R (T ∪ U) s = post R T s ∪ post R U s :=
  (gc_post_traces R s).l_sup

theorem post_iUnion {ι : Sort*} (R : σ → Trace N → σ → Prop) (T : ι → TraceSet N) (s : σ) :
    post R (⋃ i, T i) s = ⋃ i, post R (T i) s :=
  (gc_post_traces R s).l_iSup

theorem post_empty (R : σ → Trace N → σ → Prop) (s : σ) : post R ∅ s = ∅ :=
  (gc_post_traces R s).l_bot

theorem post_mono (R : σ → Trace N → σ → Prop) {T U : TraceSet N} (h : T ⊆ U) (s : σ) :
    post R T s ⊆ post R U s :=
  (gc_post_traces R s).monotone_l h

theorem postSet_eq_biUnion (R : σ → Trace N → σ → Prop) (T : TraceSet N) (S : Set σ) :
    postSet R T S = ⋃ s ∈ S, post R T s := by
  ext t
  simp [postSet, post]

theorem post_seq {R : σ → Trace N → σ → Prop} {unit : σ → σ → Prop}
    (hR : Compositional R unit) (T U : TraceSet N) (s : σ) :
    post R (TraceSet.concat T U) s = ⋃ m ∈ post R T s, post R U m := by
  ext t
  simp only [post, TraceSet.concat, Set.mem_image2, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, h⟩
    obtain ⟨m, hum, hvm⟩ := (hR.append s u v t).1 h
    exact ⟨m, ⟨u, hu, hum⟩, v, hv, hvm⟩
  · rintro ⟨m, ⟨u, hu, hum⟩, v, hv, hvm⟩
    exact ⟨u ++ v, ⟨u, hu, v, hv, rfl⟩, (hR.append s u v t).2 ⟨m, hum, hvm⟩⟩

theorem postSet_seq {R : σ → Trace N → σ → Prop} {unit : σ → σ → Prop}
    (hR : Compositional R unit) (T U : TraceSet N) (S : Set σ) :
    postSet R (TraceSet.concat T U) S = postSet R U (postSet R T S) := by
  ext t
  simp only [postSet_eq_biUnion, post_seq hR, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨s, hs, m, hm, ht⟩
    exact ⟨m, ⟨s, hs, hm⟩, ht⟩
  · rintro ⟨m, ⟨s, hs, hm⟩, ht⟩
    exact ⟨s, hs, m, hm, ht⟩

theorem post_nil {R : σ → Trace N → σ → Prop} {unit : σ → σ → Prop}
    (hR : Compositional R unit) (s : σ) : post R TraceSet.unit s = {t | unit s t} := by
  ext t
  simp [post, TraceSet.unit, hR.nil]

theorem wlp_seq {R : σ → Trace N → σ → Prop} {unit : σ → σ → Prop}
    (hR : Compositional R unit) (T U : TraceSet N) (Q : Set σ) :
    wlp R (TraceSet.concat T U) Q = wlp R T (wlp R U Q) := by
  ext s
  simp only [wlp, TraceSet.concat, Set.mem_image2, Set.mem_ofPred_eq]
  constructor
  · intro h u hu m hm v hv t ht
    exact h _ ⟨u, hu, v, hv, rfl⟩ t ((hR.append s u v t).2 ⟨m, hm, ht⟩)
  · rintro h _ ⟨u, hu, v, hv, rfl⟩ t ht
    obtain ⟨m, hm, hmt⟩ := (hR.append s u v t).1 ht
    exact h u hu m hm v hv t hmt

theorem post_nonempty_iff (R : σ → Trace N → σ → Prop) (T : TraceSet N) (s : σ) :
    (post R T s).Nonempty ↔ ∃ tr ∈ T, Compatible R s tr := by
  constructor
  · rintro ⟨t, tr, htr, ht⟩
    exact ⟨tr, htr, t, ht⟩
  · rintro ⟨tr, htr, t, ht⟩
    exact ⟨t, tr, htr, ht⟩

/-- For a relation with at most one end, the may and must readings agree on
compatible starts. -/
theorem exists_iff_wlp_of_unique {R : σ → Trace N → σ → Prop}
    (hdet : ∀ s tr t t', R s tr t → R s tr t' → t = t') {s : σ} {tr : Trace N}
    (hc : Compatible R s tr) (Q : Set σ) :
    (∃ t ∈ Q, R s tr t) ↔ s ∈ wlp R {tr} Q := by
  obtain ⟨t₀, h₀⟩ := hc
  constructor
  · rintro ⟨t, hQ, ht⟩ _ rfl t' ht'
    exact hdet _ _ _ _ ht ht' ▸ hQ
  · intro h
    exact ⟨t₀, h tr rfl t₀ h₀, h₀⟩

end Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Models
