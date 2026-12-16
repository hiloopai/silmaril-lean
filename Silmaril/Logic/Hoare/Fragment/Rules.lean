module

public import Silmaril.Logic.Hoare.Fragment.Defs

@[expose] public section

namespace Silmaril.Logic.Hoare.Fragment

open Typed

open Algebra

variable {P : Program} [Algebra P] {L : HoareLogic P} {i j : P.Input} {o : P.Output}
  {a : P.Code i (out j)} {b : P.Code j o} {p : L.Pre i} {q : L.Post i (out j)}
  {r : L.Pre j} {s : L.Post j o} {t : L.Post i o}

theorem Respects.total_iff [Lawful P] [Respects L] {c d : P.Code i o}
    (e : Lawful.equiv.r c d) : TotalCorrectness L p c t ↔ TotalCorrectness L p d t :=
  and_congr (Respects.partial_iff e) (Respects.must_iff e)

theorem IdentityRules.total_skip [IdentityRules L] (pre : L.Pre i) :
    TotalCorrectness L pre (skip i) (IdentityRules.idPost pre) :=
  ⟨IdentityRules.partial_skip pre, IdentityRules.must_skip pre⟩

variable [Rules L]

/-- Only fallthrough must reach the second precondition. -/
theorem Rules.total_seq (ha : TotalCorrectness L p a q) (hb : TotalCorrectness L r b s)
    (h : Rules.Compatible q r s t) : TotalCorrectness L p (seq a b) t :=
  ⟨Rules.partial_seq ha.1 hb.1 h, Rules.must_seq ha.1 ha.2 hb.2 h⟩

/-- A sufficient precondition. The reverse implication needs an exact
decomposition of the semantics and a sufficiently expressive assertion language. -/
theorem le_wlp_seq [WLP L] (h : Rules.Compatible q (wlp L b s) s t) :
    wlp L a q ≤ wlp L (seq a b) t :=
  partial_iff_le_wlp.mp (Rules.partial_seq wlp_valid wlp_valid h)

theorem le_wp_seq [WP L] (h : Rules.Compatible q (wp L b s) s t) :
    wp L a q ≤ wp L (seq a b) t :=
  total_iff_le_wp.mp (Rules.total_seq wp_valid wp_valid h)

end Silmaril.Logic.Hoare.Fragment
