module

public import Silmaril.Logic.Hoare.Typed.Defs

/-! # Weakest preconditions, entailment and proof soundness -/

public section

namespace Silmaril.Logic.Hoare.Typed

variable {P : Program} {L : HoareLogic P} {i : P.Input} {o : P.Output}
  {p q : L.Pre i} {c : P.Code i o} {r s : L.Post i o}

theorem TotalCorrectness.toPartial (h : TotalCorrectness L p c r) : PartialCorrectness L p c r :=
  h.1

theorem TotalCorrectness.must (h : TotalCorrectness L p c r) : L.must p c :=
  h.2

theorem partial_iff_le_wlp [WLP L] : PartialCorrectness L p c r ↔ p ≤ wlp L c r :=
  WLP.spec p c r

theorem total_iff_le_wp [WP L] : TotalCorrectness L p c r ↔ p ≤ wp L c r :=
  WP.spec p c r

theorem wlp_valid [WLP L] : PartialCorrectness L (wlp L c r) c r :=
  partial_iff_le_wlp.mpr le_rfl

theorem wp_valid [WP L] : TotalCorrectness L (wp L c r) c r :=
  total_iff_le_wp.mpr le_rfl

theorem wp_le_wlp [WLP L] [WP L] : wp L c r ≤ wlp L c r :=
  partial_iff_le_wlp.mp wp_valid.toPartial

theorem le_wp_iff [WLP L] [WP L] : p ≤ wp L c r ↔ p ≤ wlp L c r ∧ L.must p c :=
  total_iff_le_wp.symm.trans (and_congr_left' partial_iff_le_wlp)

theorem wlp_le_wp_iff [WLP L] [WP L] : wlp L c r ≤ wp L c r ↔ L.must (wlp L c r) c :=
  le_wp_iff.trans (and_iff_right le_rfl)

theorem PartialCorrectness.conseq [PostMono L] [WLP L]
    (h : PartialCorrectness L p c r) (pre : q ≤ p) (post : r ≤ s) :
    PartialCorrectness L q c s :=
  partial_iff_le_wlp.mpr (pre.trans (partial_iff_le_wlp.mp (PostMono.mono h post)))

theorem TotalCorrectness.conseq [PostMono L] [WP L]
    (h : TotalCorrectness L p c r) (pre : q ≤ p) (post : r ≤ s) :
    TotalCorrectness L q c s :=
  total_iff_le_wp.mpr (pre.trans (total_iff_le_wp.mp ⟨PostMono.mono h.1 post, h.2⟩))

theorem wlp_mono [PostMono L] [WLP L] (h : r ≤ s) : wlp L c r ≤ wlp L c s :=
  partial_iff_le_wlp.mp (PostMono.mono wlp_valid h)

theorem wp_mono [PostMono L] [WP L] (h : r ≤ s) : wp L c r ≤ wp L c s :=
  total_iff_le_wp.mp (wp_valid.conseq le_rfl h)

/-- Taking the weaker postcondition to be truth gives the usual
intersection law for WP, without requiring a lattice of assertions. -/
theorem wp_glb [PostMono L] [WLP L] [WP L] (h : r ≤ s) :
    p ≤ wp L c r ↔ p ≤ wlp L c r ∧ p ≤ wp L c s :=
  ⟨fun e => ⟨e.trans wp_le_wlp, e.trans (wp_mono h)⟩,
    fun e => le_wp_iff.mpr ⟨e.1, (total_iff_le_wp.mpr e.2).must⟩⟩

/-- Each representative of the weakest precondition entails every other
representative. Equality would additionally require antisymmetry. -/
theorem wlp_unique [WLP L] (spec : ∀ q, PartialCorrectness L q c r ↔ q ≤ p) :
    p ≤ wlp L c r ∧ wlp L c r ≤ p :=
  ⟨partial_iff_le_wlp.mp ((spec p).mpr le_rfl), (spec _).mp wlp_valid⟩

theorem wp_unique [WP L] (spec : ∀ q, TotalCorrectness L q c r ↔ q ≤ p) :
    p ≤ wp L c r ∧ wp L c r ≤ p :=
  ⟨total_iff_le_wp.mp ((spec p).mpr le_rfl), (spec _).mp wp_valid⟩

variable {D : ProofSystem L} [Sound D]

theorem ProofSystem.le_wlp [WLP L] (d : D.partialDeriv p c r) : p ≤ wlp L c r :=
  partial_iff_le_wlp.mp (Sound.partial_sound d)

theorem ProofSystem.le_wp [WP L] (d : D.totalDeriv p c r) : p ≤ wp L c r :=
  total_iff_le_wp.mp (Sound.total_sound d)

end Silmaril.Logic.Hoare.Typed
