module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models.Collect.Defs
public import Mathlib.Order.GaloisConnection.Defs
public import Mathlib.Data.Set.Lattice.Indexed
import Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.Collect.Lattice

@[expose] public section

/-! # Lattice laws of collecting semantics -/

namespace Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models

variable {σ N : Type}

/-- Collecting ends from a set of starts is left adjoint to the universal reading. -/
theorem gc_postSet (R : σ → Trace N → σ → Prop) (T : TraceSet N) :
    GaloisConnection (postSet R T) (wlp R T) :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.gc_postSet R T

/-- For a fixed start, collecting ends is left adjoint in the trace set. -/
theorem gc_post_traces (R : σ → Trace N → σ → Prop) (s : σ) :
    GaloisConnection (fun T => post R T s) (traceWlp R s) :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.gc_post_traces R s

theorem post_union (R : σ → Trace N → σ → Prop) (T U : TraceSet N) (s : σ) :
    post R (T ∪ U) s = post R T s ∪ post R U s :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.post_union R T U s

theorem post_iUnion {ι : Sort*} (R : σ → Trace N → σ → Prop) (T : ι → TraceSet N) (s : σ) :
    post R (⋃ i, T i) s = ⋃ i, post R (T i) s :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.post_iUnion R T s

theorem post_empty (R : σ → Trace N → σ → Prop) (s : σ) : post R ∅ s = ∅ :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.post_empty R s

theorem post_mono (R : σ → Trace N → σ → Prop) {T U : TraceSet N} (h : T ⊆ U) (s : σ) :
    post R T s ⊆ post R U s :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.post_mono R h s

theorem postSet_eq_biUnion (R : σ → Trace N → σ → Prop) (T : TraceSet N) (S : Set σ) :
    postSet R T S = ⋃ s ∈ S, post R T s :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.postSet_eq_biUnion R T S

theorem post_nil {R : σ → Trace N → σ → Prop} {unit : σ → σ → Prop}
    (hR : Compositional R unit) (s : σ) : post R TraceSet.unit s = {t | unit s t} :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.post_nil hR s

/-- Concatenating trace sets is relational composition of collected ends. -/
theorem post_seq {R : σ → Trace N → σ → Prop} {unit : σ → σ → Prop}
    (hR : Compositional R unit) (T U : TraceSet N) (s : σ) :
    post R (TraceSet.concat T U) s = ⋃ m ∈ post R T s, post R U m :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.post_seq hR T U s

theorem postSet_seq {R : σ → Trace N → σ → Prop} {unit : σ → σ → Prop}
    (hR : Compositional R unit) (T U : TraceSet N) (S : Set σ) :
    postSet R (TraceSet.concat T U) S = postSet R U (postSet R T S) :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.postSet_seq hR T U S

theorem wlp_seq {R : σ → Trace N → σ → Prop} {unit : σ → σ → Prop}
    (hR : Compositional R unit) (T U : TraceSet N) (Q : Set σ) :
    wlp R (TraceSet.concat T U) Q = wlp R T (wlp R U Q) :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.wlp_seq hR T U Q

/-- Some end exists iff some trace of the set is compatible with the start. -/
theorem post_nonempty_iff (R : σ → Trace N → σ → Prop) (T : TraceSet N) (s : σ) :
    (post R T s).Nonempty ↔ ∃ tr ∈ T, Compatible R s tr :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.post_nonempty_iff R T s

/-- For deterministic relations the may and must readings agree on compatible starts. -/
theorem exists_iff_wlp_of_unique {R : σ → Trace N → σ → Prop}
    (hdet : ∀ s tr t t', R s tr t → R s tr t' → t = t') {s : σ} {tr : Trace N}
    (hc : Compatible R s tr) (Q : Set σ) :
    (∃ t ∈ Q, R s tr t) ↔ s ∈ wlp R {tr} Q :=
  Proofs.Machine.SQLite.Spec.Vfs.Trace.Models.exists_iff_wlp_of_unique hdet hc Q

end Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models
