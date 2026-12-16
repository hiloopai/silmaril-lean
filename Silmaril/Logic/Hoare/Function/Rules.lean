module

public import Silmaril.Logic.Hoare.Function.Defs

/-! # Function contracts, weakest preconditions and calls in a fragment -/

@[expose] public section

namespace Silmaril.Logic.Hoare.Function

open Typed
open Fragment.Algebra (out)
open Fragment.Rules (Compatible partial_seq total_seq)

variable {F P : Program} [Fragment.Algebra P] {K : Sort _} {abi : K} {A : Algebra F P abi}
  {L : HoareLogic P} (C : CallingConvention A L) {i : F.Input} {o : F.Output}
  {p : Set (C.Args i)} {f : F.Code i o} {q : C.Args i → C.Exit o → Prop}

theorem partial_iff : PartialCorrectness (logic C) p f q ↔
    ∀ g ∈ p, C.admitted g ∧ PartialCorrectness L (C.pre g) (realize A f) (C.post g (q g)) :=
  Iff.rfl

theorem total_iff : TotalCorrectness (logic C) p f q ↔
    ∀ g ∈ p, C.admitted g ∧ TotalCorrectness L (C.pre g) (realize A f) (C.post g (q g)) :=
  ⟨fun h g hg => ⟨(h.1 g hg).1, (h.1 g hg).2, (h.2 g hg).2⟩,
    fun h => ⟨fun g hg => ⟨(h g hg).1, (h g hg).2.1⟩, fun g hg => ⟨(h g hg).1, (h g hg).2.2⟩⟩⟩

instance [PostMono L] : PostMono (logic C) where
  mono h le g hg := ⟨(h g hg).1, PostMono.mono (h g hg).2 (C.post_mono g (le g))⟩

/-- Even a fragment logic without representable weakest preconditions gives
a pointwise function logic. With representability use fragment entailment. -/
theorem wlp_iff [WLP L] (g : C.Args i) :
    g ∈ (show Set (C.Args i) from wlp (logic C) f q) ↔
      C.admitted g ∧ C.pre g ≤ wlp L (realize A f) (C.post g (q g)) :=
  and_congr_right' partial_iff_le_wlp

theorem wp_iff [WP L] (g : C.Args i) :
    g ∈ (show Set (C.Args i) from wp (logic C) f q) ↔
      C.admitted g ∧ C.pre g ≤ wp L (realize A f) (C.post g (q g)) := by
  rw [← total_iff_le_wp]
  exact ⟨fun ⟨⟨h, a⟩, _, t⟩ => ⟨h, a, t⟩, fun ⟨h, a, t⟩ => ⟨⟨h, a⟩, h, t⟩⟩

/-- A derivation for each admitted caller can be supplied by a
fragment proof system. Its completeness is not required. -/
def proofs (D : ProofSystem L) : ProofSystem (logic C) where
  partialDeriv {i _} p f q := ∀ g ∈ (show Set (C.Args i) from p),
    C.admitted g ∧ D.partialDeriv (C.pre g) (realize A f) (C.post g (q g))
  totalDeriv {i _} p f q := ∀ g ∈ (show Set (C.Args i) from p),
    C.admitted g ∧ D.totalDeriv (C.pre g) (realize A f) (C.post g (q g))

instance (D : ProofSystem L) [Sound D] : Sound (proofs C D) where
  partial_sound h := (partial_iff C).mpr fun g hg => ⟨(h g hg).1, Sound.partial_sound (h g hg).2⟩
  total_sound h := (total_iff C).mpr fun g hg => ⟨(h g hg).1, Sound.total_sound (h g hg).2⟩

section Plan

variable [Fragment.Rules L] {s t : P.Input} (k : Plan P s t)
  {e : L.Pre s} {b : L.Pre k.bodyIn} {z : L.Pre k.bodyOut}
  {u : L.Post s (out k.bodyIn)} {v : L.Post k.bodyIn (out k.bodyOut)}
  {w : L.Post k.bodyOut (out t)} {tail : L.Post k.bodyIn (out t)} {last : L.Post s (out t)}

theorem Plan.partial_code (he : PartialCorrectness L e k.entry u) (hb : PartialCorrectness L b k.body v)
    (hz : PartialCorrectness L z k.exit w) (finish : Compatible v z w tail) (enter : Compatible u b tail last) :
    PartialCorrectness L e k.code last :=
  partial_seq he (partial_seq hb hz finish) enter

theorem Plan.total_code (he : TotalCorrectness L e k.entry u) (hb : TotalCorrectness L b k.body v)
    (hz : TotalCorrectness L z k.exit w) (finish : Compatible v z w tail) (enter : Compatible u b tail last) :
    TotalCorrectness L e k.code last :=
  total_seq he (total_seq hb hz finish) enter

end Plan

variable [Fragment.Rules L] {t : P.Output} {next : P.Code (A.resume o) t}
  {u : L.Pre (A.resume o)} {v : L.Post (A.resume o) t} {last : L.Post (A.src i) t} {g : C.Args i}

/-- Instantiate the continuation contract at the same logical caller.
Compatibility must account for all exits bypassing the continuation. -/
theorem partial_callThen (call : PartialCorrectness (logic C) p f q) (hg : g ∈ p)
    (cont : PartialCorrectness L u next v) (link : Compatible (C.post g (q g)) u v last) :
    PartialCorrectness L (C.pre g) (callThen A f next) last :=
  partial_seq ((partial_iff C).mp call g hg).2 cont link

theorem total_callThen (call : TotalCorrectness (logic C) p f q) (hg : g ∈ p)
    (cont : TotalCorrectness L u next v) (link : Compatible (C.post g (q g)) u v last) :
    TotalCorrectness L (C.pre g) (callThen A f next) last :=
  total_seq ((total_iff C).mp call g hg).2 cont link

end Silmaril.Logic.Hoare.Function
