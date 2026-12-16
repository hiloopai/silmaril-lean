module

public import Silmaril.SSA.RAOrder.Defs
import Silmaril.Proofs.SSA.RAOrder.Contracts
import Silmaril.Proofs.SSA.RAOrder.Frames
import Silmaril.SSA.SeparationComparison.Refinement.Thms

/-! Separating parallel contexts on Neel Krishnaswami's RA machine.
New Silmaril proofs for *ssa-v2*, parallel §9.5(g). See NOTICES/KrishnaswamiSSA. -/

public section
namespace SSA.RAOrder.Proofs
open Nom SepAlg Machine RA
open scoped Pointwise

variable {A V X Y : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X] [Nominal A Y]
  {c d : Tree (raSig A V).R X} {t u : Tree (raSig A V).R Y} {h : WStore A V}
  {P Q : Set (WStore A V)}

theorem refines_bind {f f' : X → Tree (raSig A V).R Y} {R : Set (X × WStore A V)}
    {a b : Finset A} (sc : Tree.FinSupp A c) (sf : FunSupports (↑a : Set A) f')
    (sr : Supports (↑b : Set A) R) (tr : (raW A V).Triple d P R)
    (r : (raW A V).Refines c d P)
    (next : ∀ x, (raW A V).Refines (f x) (f' x) {k | (x, k) ∈ R}) :
    (raW A V).Refines (c.bind f) (d.bind f') P := by
  obtain ⟨_, hs⟩ := sc
  exact (Refines.bind_post raW_equivariant hs sf sr (r.triple tr) next).trans
    (raW_refines_bind hs sf r (fun _ _ => RefAt.refl ..))

theorem inter_supported (sc : Tree.FinSupp A c) (st : Tree.FinSupp A t) :
    Tree.FinSupp A (raWSched.inter c t) := by
  obtain ⟨s, hs⟩ := sc
  obtain ⟨r, hr⟩ := st
  refine ⟨s ∪ r, fun π fix => ?_⟩
  rw [Sched.smul_inter, hs π (fun a ha => fix a (Finset.mem_union_left _ ha)),
    hr π (fun a ha => fix a (Finset.mem_union_right _ ha))]

theorem refines_inter (sc : Tree.FinSupp A c) (sd : Tree.FinSupp A d)
    (st : Tree.FinSupp A t) (su : Tree.FinSupp A u)
    (l : (raW A V).Refines c d P) (r : (raW A V).Refines t u Q)
    (safe : ∀ h ∈ P, ¬ (raW A V).Faults d h) (peer : ∀ k ∈ Q, ¬ (raW A V).Faults u k) :
    (raW A V).Refines (raWSched.inter c t) (raWSched.inter d u) (star P Q) := by
  rintro _ ⟨h, k, ph, qk, split⟩ g w j
  obtain ⟨_, jk, jh⟩ := join_assoc split j
  obtain ⟨a, ca⟩ := sc
  obtain ⟨b, db⟩ := sd
  obtain ⟨e, te⟩ := st
  obtain ⟨f, uf⟩ := su
  let D := a ∪ b ∪ e ∪ f ∪ supp w
  have left : Known D c t w := ⟨ca.mono (by intro z hz; simp [D, hz]),
    te.mono (by intro z hz; simp [D, hz]), Finset.subset_union_right⟩
  have right : Known D d u w := ⟨db.mono (by intro z hz; simp [D, hz]),
    uf.mono (by intro z hz; simp [D, hz]), Finset.subset_union_right⟩
  exact SeparationComparison.raW_inter_both (l.mono (Set.singleton_subset_iff.mpr ph))
    (r.mono (Set.singleton_subset_iff.mpr qk)) (safe h ph) (peer k qk) jk jh left right

/-- Projecting the first result retracts interleaving with a finished peer. -/
private theorem reflect_ret (sc : Tree.FinSupp A c)
    (r : (raW A V).RefAt (raWSched.inter c (Tree.ret ())) (raWSched.inter d (Tree.ret ())) h) :
    (raW A V).RefAt c d h := by
  obtain ⟨_, hs⟩ := inter_supported sc (Tree.finSupp_ret ())
  let fst : X × Unit → Tree (raSig A V).R X := fun p => Tree.ret p.1
  have sf : FunSupports (↑(∅ : Finset A) : Set A) fst := fun π _ p => Tree.smul_ret π p.1
  have e := r.bind_left raW_equivariant raW_noInvent hs sf
  simpa only [Sched.inter_ret_right, Tree.bind_assoc, Tree.ret_bind, fst, Tree.bind_ret] using e

theorem refines_iff_peers (sc : Tree.FinSupp A c) (sd : Tree.FinSupp A d)
    (safe : ¬ (raW A V).Faults d h) :
    (raW A V).Refines c d {h} ↔
      ∀ (Z : Type) [Nominal A Z] (p : Tree (raSig A V).R Z) (k w : WStore A V),
        Tree.FinSupp A p → ¬ (raW A V).Faults p k → Join h k w →
        Contracts (raWSched.inter c p) (raWSched.inter d p) w := by
  constructor
  · intro r Z _ p k w sp ok j
    have mono := refines_inter sc sd sp sp r (Refines.refl p {k})
      (by rintro _ rfl; exact safe) (by rintro _ rfl; exact ok)
    exact (refAt_iff_contracts (inter_supported sc sp) (inter_supported sd sp)).mp
      (mono w ⟨h, k, rfl, rfl, j⟩ _ _ (join_emp w))
  intro tests
  have sp : Tree.FinSupp A (Tree.ret () : Tree (raSig A V).R Unit) := Tree.finSupp_ret ()
  have obs := tests Unit (Tree.ret ()) emp h sp (raW A V).not_faults_ret (join_emp h)
  exact (refines_iff_refAt sc sd safe).mpr (reflect_ret sc
    ((refAt_iff_contracts (inter_supported sc sp) (inter_supported sd sp)).mpr obs))

end SSA.RAOrder.Proofs
