module

public import Silmaril.Logic.Hoare.Transport.Defs

/-! # Consequence and weakest preconditions under typed transport -/

public section

namespace Silmaril.Logic.Hoare.Transport

open Typed

variable {P Q R : Program} {S : HoareLogic P} {T : HoareLogic Q} {U : HoareLogic R}
  {i : P.Input} {o : P.Output} {p : S.Pre i} {c : P.Code i o} {q : S.Post i o}

theorem Exact.id (S : HoareLogic P) : Exact (Refinement.id S) :=
  ⟨fun h => h, fun h => h⟩

theorem Exact.comp {f : Refinement S T} {g : Refinement T U}
    (hf : Exact f) (hg : Exact g) : Exact (f.comp g) :=
  ⟨fun h => hf.reflectPartial (hg.reflectPartial h),
    fun h => hf.reflectTotal (hg.reflectTotal h)⟩

section Partial

theorem Exact.partial_iff {f : Refinement S T} (hf : Exact f) :
    PartialCorrectness T (f.pre p) (f.code c) (f.post q) ↔ PartialCorrectness S p c q :=
  ⟨hf.reflectPartial, f.mapPartial⟩

/-- Strengthen the translated precondition and weaken the translated postcondition. -/
theorem Refinement.partial_conseq (f : Refinement S T) [WLP T] [PostMono T]
    {p' : T.Pre (f.input i)} {q' : T.Post (f.input i) (f.output o)}
    (h : PartialCorrectness S p c q) (hp : p' ≤ f.pre p) (hq : f.post q ≤ q') :
    PartialCorrectness T p' (f.code c) q' :=
  (f.mapPartial h).conseq hp hq

variable [WLP S] [WLP T]

/-- For fixed code and postcondition, one comparison suffices for *all* preconditions. -/
theorem Translation.preserves_partial_iff (f : Translation S T) (c : P.Code i o)
    (q : S.Post i o) :
    (∀ p, PartialCorrectness S p c q →
      PartialCorrectness T (f.pre p) (f.code c) (f.post q)) ↔
    f.pre (wlp S c q) ≤ wlp T (f.code c) (f.post q) :=
  ⟨fun h => partial_iff_le_wlp.mp (h _ wlp_valid),
    fun h _ e => partial_iff_le_wlp.mpr ((f.pre_mono (partial_iff_le_wlp.mp e)).trans h)⟩

theorem Refinement.wlp_le (f : Refinement S T) (c : P.Code i o) (q : S.Post i o) :
    f.pre (wlp S c q) ≤ wlp T (f.code c) (f.post q) :=
  partial_iff_le_wlp.mp (f.mapPartial wlp_valid)

/-- Exactness compares validity against every translated precondition. -/
theorem Exact.le_wlp_iff {f : Refinement S T} (hf : Exact f) :
    f.pre p ≤ wlp T (f.code c) (f.post q) ↔ p ≤ wlp S c q :=
  partial_iff_le_wlp.symm.trans (hf.partial_iff.trans partial_iff_le_wlp)

end Partial

section Total

theorem Exact.total_iff {f : Refinement S T} (hf : Exact f) :
    TotalCorrectness T (f.pre p) (f.code c) (f.post q) ↔ TotalCorrectness S p c q :=
  ⟨hf.reflectTotal, f.mapTotal⟩

/-- Strengthen the translated precondition and weaken the translated postcondition. -/
theorem Refinement.total_conseq (f : Refinement S T) [WP T] [PostMono T]
    {p' : T.Pre (f.input i)} {q' : T.Post (f.input i) (f.output o)}
    (h : TotalCorrectness S p c q) (hp : p' ≤ f.pre p) (hq : f.post q ≤ q') :
    TotalCorrectness T p' (f.code c) q' :=
  (f.mapTotal h).conseq hp hq

variable [WP S] [WP T]

/-- For fixed code and postcondition, one comparison suffices for *all* preconditions. -/
theorem Translation.preserves_total_iff (f : Translation S T) (c : P.Code i o)
    (q : S.Post i o) :
    (∀ p, TotalCorrectness S p c q →
      TotalCorrectness T (f.pre p) (f.code c) (f.post q)) ↔
    f.pre (wp S c q) ≤ wp T (f.code c) (f.post q) :=
  ⟨fun h => total_iff_le_wp.mp (h _ wp_valid),
    fun h _ e => total_iff_le_wp.mpr ((f.pre_mono (total_iff_le_wp.mp e)).trans h)⟩

theorem Refinement.wp_le (f : Refinement S T) (c : P.Code i o) (q : S.Post i o) :
    f.pre (wp S c q) ≤ wp T (f.code c) (f.post q) :=
  total_iff_le_wp.mp (f.mapTotal wp_valid)

/-- Exactness compares validity against every translated precondition. -/
theorem Exact.le_wp_iff {f : Refinement S T} (hf : Exact f) :
    f.pre p ≤ wp T (f.code c) (f.post q) ↔ p ≤ wp S c q :=
  total_iff_le_wp.symm.trans (hf.total_iff.trans total_iff_le_wp)

end Total

/-- A pair of predicate-transformer comparisons constructs the arrow. -/
@[expose] def Translation.ofWP (f : Translation S T) [WLP S] [WLP T] [WP S] [WP T]
    (liberal : ∀ {i o} (c : P.Code i o) (q : S.Post i o),
      f.pre (wlp S c q) ≤ wlp T (f.code c) (f.post q))
    (total : ∀ {i o} (c : P.Code i o) (q : S.Post i o),
      f.pre (wp S c q) ≤ wp T (f.code c) (f.post q)) : Refinement S T where
  toTranslation := f
  mapPartial := (f.preserves_partial_iff _ _).mpr (liberal _ _) _
  mapTotal := (f.preserves_total_iff _ _).mpr (total _ _) _

end Silmaril.Logic.Hoare.Transport
