module

public import Silmaril.SSA.SignatureRestriction.Action.Thms
public import Silmaril.SSA.KrishnaswamiRuns.RA.RelabelPool.Thms

/-! Restrict both machines of Krishnaswami's RA overlay, preserving the memory algebra. -/

public section

namespace SSA.SignatureRestriction.Viewed.Proofs

open Nom RAV SepAlg Machine

variable {𝔸 W Mem : Type} [DecidableEq 𝔸] [Infinite 𝔸]
  [NomSepAlg 𝔸 W] [NomSepAlg 𝔸 Mem] {S U : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (U.Arg k)] [∀ k, Nominal 𝔸 (U.Ret k)]
  {M : Machine 𝔸 U W} {f : ActSig.Hom 𝔸 S U} (hf : f.RetBij) (R : Over M Mem)
  (k : S.Kind) (a : S.Arg k) {V : RA.View 𝔸} {m : Mem}
  {B : Finset 𝔸} {b : S.Ret k} {V' : RA.View 𝔸} {m' : Mem}

local notation "arg" => (ActSig.Act.mk k (a, V) : ActSig.Act (S.withView 𝔸))

include hf in
theorem erase_step (hs : (R.MR.restrict f.withView).ActStep arg m B (b, V') m') :
    (M.restrict f).ActStep ⟨k, a⟩ (R.erase m) B b (R.erase m') ∧ V ≤ V' := by
  obtain ⟨r, rfl⟩ := (hf k).2 b
  have ht := (restrict_actStep hf.withView (a := arg) (b' := (r, V'))).mp hs
  obtain ⟨hr, hv⟩ := R.act_erase (f.kind k) (f.arg k a) V m B r V' m' ht
  exact ⟨(restrict_actStep hf).mpr hr, hv⟩

include hf in
theorem lift_step {w' : W} (ok : (R.MR.restrict f.withView).step arg m ≠ none)
    (hs : (M.restrict f).ActStep ⟨k, a⟩ (R.erase m) B b w')
    (ha : Disjoint B (supp a)) (hv : Disjoint B (supp V)) (hm : Disjoint B (supp m)) :
    ∃ V' m', (R.MR.restrict f.withView).ActStep arg m B (b, V') m' ∧ R.erase m' = w' := by
  obtain ⟨r, rfl⟩ := (hf k).2 b
  obtain ⟨U', u, ht, he⟩ := R.act_lift (f.kind k) (f.arg k a) V m
    (mt (R.MR.restrict_step_eq_none f.withView arg m).mpr ok)
    B r w' ((restrict_actStep hf).mp hs)
    (ha.mono_right (supp_map_subset (f.arg k) (fun π => f.arg_smul π k) a)) hv hm
  exact ⟨U', u, (restrict_actStep hf.withView (a := arg) (b' := (r, U'))).mpr ht, he⟩

include hf in
theorem current_step {p g : Mem} (hc : R.Cur V p) (hj : Join p g m)
    (ok : (M.restrict f).step ⟨k, a⟩ (R.erase p) ≠ none)
    (hs : (R.MR.restrict f.withView).ActStep arg m B (b, V') m') :
    ∃ p', Join p' g m' ∧ R.Cur V' p' ∧ supp (𝔸 := 𝔸) V' ⊆ supp a ∪ supp V ∪ supp b ∧
      supp (𝔸 := 𝔸) p' ⊆ supp a ∪ supp V ∪ supp p ∪ supp b := by
  obtain ⟨r, rfl⟩ := (hf k).2 b
  have ht := (restrict_actStep hf.withView (a := arg) (b' := (r, V'))).mp hs
  obtain ⟨q, hj', hq, hv, hu⟩ := R.act_cur (f.kind k) (f.arg k a) hc hj
    (mt (M.restrict_step_eq_none f ⟨k, a⟩ _).mpr ok) B r V' m' ht
  have ha := supp_map_subset (f.arg k) (fun π => f.arg_smul π k) a
  rw [f.supp_ret hf]
  exact ⟨q, hj', hq, hv.trans (Finset.union_subset_union (Finset.union_subset_union ha subset_rfl)
    subset_rfl), hu.trans (Finset.union_subset_union (Finset.union_subset_union
    (Finset.union_subset_union ha subset_rfl) subset_rfl) subset_rfl)⟩

end SSA.SignatureRestriction.Viewed.Proofs
