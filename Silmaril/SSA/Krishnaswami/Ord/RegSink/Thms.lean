module

public import Silmaril.SSA.Krishnaswami.Ord.RegRel.Thms
public import Silmaril.SSA.Krishnaswami.Ord.Sink.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Ord.RegSink

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/RegSink.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# A sink step does not change the region (ssa.md §4.3, (H2))

Let `D'` be the tree `D` with the children `C` of `a` moved under their sibling `b`
(`Flow.IsSink`).  Then the region of a derivation over `D` and the region of a derivation over
`D'` are `≈` (`Iface.Der.reg_eqv_of_sink`).

At `a` this is (H2), `lvl_hoist`: the derivation over `D'` is its left side and the derivation
over `D` its right side, up to the order in which the children are listed.  The subtrees of the
blocks of `C`, of the other children of `a` and of the children of `b` are the same in the two
trees, so their regions are related by (T), `RelAt.of_agree`; and (T) again carries the result
from `a` to the root.
-/

@[expose] public section

namespace SSA.Ord

open Flow

variable {S : Sig}

/-! ## The tree after a sink step -/

namespace Flow

variable {B X Y : Type} {F : Flow B X Y} {D D' : B → Option B} {a : Option B} {b : B} {C : Set B}

theorem not_anc_child {n m : Option B} {x : B} (hx : D x = n) (hn : ¬ Anc D n m) :
    ¬ Anc D (some x) m :=
  proof_not_anc_child hx hn

theorem IsSink.par_b' (h : F.IsSink D D' a b C) : D' b = a :=
  IsSink.proof_par_b' h

theorem IsSink.ne (h : F.IsSink D D' a b C) (hroot : Rooted D) : a ≠ some b :=
  IsSink.proof_ne h hroot

theorem IsSink.new_eq_a_iff (h : F.IsSink D D' a b C) (hroot : Rooted D) {x : B} :
    D' x = a ↔ D x = a ∧ x ∉ C :=
  IsSink.proof_new_eq_a_iff h hroot

theorem IsSink.new_eq_b_iff (h : F.IsSink D D' a b C) {x : B} :
    D' x = some b ↔ D x = some b ∨ x ∈ C :=
  IsSink.proof_new_eq_b_iff h

theorem IsSink.not_child_b_of_mem (h : F.IsSink D D' a b C) (hroot : Rooted D) {x : B}
    (hx : x ∈ C) : D x ≠ some b :=
  IsSink.proof_not_child_b_of_mem h hroot hx

/-- A node whose subtree has neither `a` nor `b` has the same children in the two trees. -/
theorem IsSink.agree_of_not_anc (h : F.IsSink D D' a b C) {n : Option B} (ha : ¬ Anc D n a)
    (hb : ¬ Anc D n (some b)) (x : B) : D x = n ↔ D' x = n :=
  IsSink.proof_agree_of_not_anc h ha hb x

/-- The subtree of a child of `a` other than `b` has neither `a` nor `b`. -/
theorem IsSink.child_a (h : F.IsSink D D' a b C) (hroot : Rooted D) {x : B} (hx : D x = a)
    (hxb : x ≠ b) : ¬ Anc D (some x) a ∧ ¬ Anc D (some x) (some b) :=
  IsSink.proof_child_a h hroot hx hxb

/-- The subtree of a child of `b` has neither `a` nor `b`. -/
theorem IsSink.child_b (h : F.IsSink D D' a b C) (hroot : Rooted D) {x : B}
    (hx : D x = some b) : ¬ Anc D (some x) a ∧ ¬ Anc D (some x) (some b) :=
  IsSink.proof_child_b h hroot hx

/-- After the step, a child of `a` other than `b` is not strictly above a block that was a child
of `a`. -/
theorem IsSink.not_sanc_sibling (h : F.IsSink D D' a b C) (hroot' : Rooted D') {x y : B}
    (hx : D' x = a) (hxb : x ≠ b) (hy : D y = a) : ¬ SAnc D' (some x) (some y) :=
  IsSink.proof_not_sanc_sibling h hroot' hx hxb hy

end Flow

namespace Iface

variable {Γ L : Ctx S} {P : Iface S Γ L} {keep : Lab P.N → Prop} {G : Prog P}
  {D D' : P.KLab keep → Option (P.KLab keep)} {a : Option (P.KLab keep)} {b : P.KLab keep}
  {Cs : Set (P.KLab keep)}

/-- Derivations at a node whose subtree has neither `a` nor `b` are related: the two trees are the
same there. -/
theorem relAt_sink_sub (hs : (P.flowOn keep).IsSink D D' a b Cs) (hroot' : Rooted D')
    {n : Option (P.KLab keep)} (ha : ¬ Anc D n a) (hb : ¬ Anc D n (some b)) : RelAt G D D' n :=
  proof_relAt_sink_sub hs hroot' ha hb

/-- The sink step, at the node `a` whose children are moved: (H2). -/
theorem relAt_sink (hs : (P.flowOn keep).IsSink D D' a b Cs) (hroot : Rooted D)
    (hroot' : Rooted D') : RelAt G D D' a :=
  proof_relAt_sink hs hroot hroot'

/-- A sink step does not change the region, for derivations at the root. -/
theorem relAt_sink_root (hs : (P.flowOn keep).IsSink D D' a b Cs) (hroot : Rooted D)
    (hroot' : Rooted D') : RelAt G D D' none :=
  proof_relAt_sink_root hs hroot hroot'

/-- (H2) for derivations: a sink step does not change `reg(D)`. -/
theorem Der.reg_eqv_of_sink (h : (P.flowOn keep).Sink D D') (hroot : Rooted D)
    (hroot' : Rooted D') (d : P.Der keep D Γ P.inpName L P.exitName none)
    (d' : P.Der keep D' Γ P.inpName L P.exitName none) : Rgn.Eqv (d.reg G) (d'.reg G) :=
  Der.proof_reg_eqv_of_sink h hroot hroot' d d'

end Iface

end SSA.Ord
