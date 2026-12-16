module

public import Silmaril.SSA.HeapLocal.Predicate.Defs

public section

namespace Silmaril.SSA.HeapLocal.Predicate.Proofs

open _root_.SSA _root_.SSA.SepAlg
variable {W U V Z : Type}

theorem ret_bind (x : U) (f : U → Prog W V) : bind (ret x) f = f x := by
  ext w p; simp [bind, ret]

theorem bind_ret (c : Prog W U) : bind c ret = c := by
  ext w ⟨h, x⟩; simp [bind, ret]

theorem bind_assoc (c : Prog W U) (f : U → Prog W V) (g : V → Prog W Z) :
    bind (bind c f) g = bind c (fun x => bind (f x) g) := by
  ext w p
  exact ⟨fun ⟨u, y, ⟨v, x, a, b⟩, d⟩ => ⟨v, x, a, u, y, b, d⟩,
    fun ⟨v, x, a, u, y, b, d⟩ => ⟨u, y, ⟨v, x, a, b⟩, d⟩⟩

theorem keep_ret (x : U) (y : V) : keep x (ret y : Prog W V) = ret (x, y) := by
  ext w ⟨v, a, b⟩; simp [keep, ret, and_left_comm]

theorem keep_bind (x : U) (c : Prog W V) (g : V → Prog W Z) :
    keep x (bind c g) = bind (keep x c) (fun p => keep p.1 (g p.2)) := by
  ext w ⟨u, a, z⟩
  exact ⟨fun ⟨e, v, y, hc, hg⟩ => ⟨v, (x, y), ⟨rfl, hc⟩, e, hg⟩,
    fun ⟨v, p, ⟨e, hc⟩, d, hg⟩ => ⟨d.trans e, v, p.2, hc, hg⟩⟩

theorem keep_natural {U' V' : Type} (f : U → U') (g : V → V') (x : U) (d : Prog W V) :
    reindex (Prod.map f g) (keep x d) = keep (f x) (reindex g d) := by
  ext w ⟨v, a, b⟩
  simp [reindex, keep, bind, ret]
  aesop

theorem keep_unitor (d : Prog W V) : reindex Prod.snd (keep () d) = d := by
  ext w ⟨h, y⟩
  simp [reindex, bind, keep, ret]

theorem keep_assoc (x : U) (y : V) (d : Prog W Z) :
    reindex (fun p : (U × V) × Z => (p.1.1, (p.1.2, p.2))) (keep (x, y) d) = keep x (keep y d) := by
  ext w ⟨h, a, b, z⟩
  simp [reindex, bind, keep, ret]
  aesop

variable [SepAlg W]

theorem wp_ret (P : U → Set W) (x : U) : P x ⊆ wp (ret x) P := by
  intro h hh g w hj
  refine ⟨⟨_, rfl⟩, ?_⟩
  rintro k y e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  exact ⟨h, hh, hj⟩

theorem wp_bind (c : Prog W U) (f : U → Prog W V) (P : U → Set W) (Q : V → Set W)
    (hf : ∀ x, P x ⊆ wp (f x) Q) : wp c P ⊆ wp (bind c f) Q := by
  intro h hc g w hj
  obtain ⟨⟨⟨k, x⟩, hx⟩, he⟩ := hc g w hj
  obtain ⟨v, hv, hjv⟩ := he _ _ hx
  obtain ⟨p, hp⟩ := (hf x hv g k hjv).1
  refine ⟨⟨p, k, x, hx, hp⟩, ?_⟩
  rintro u y ⟨m, a, ha, hy⟩
  obtain ⟨r, hr, hjr⟩ := he _ _ ha
  exact (hf a hr g m hjr).2 u y hy

theorem wp_frame (c : Prog W U) (P : U → Set W) (F : Set W) :
    star (wp c P) F ⊆ wp c (fun x => star (P x) F) := by
  rintro h ⟨u, v, hc, hv, huv⟩ g w hj
  obtain ⟨vg, hvg, he⟩ := join_assoc huv hj
  obtain ⟨hn, hp⟩ := hc vg w he
  refine ⟨hn, fun k x hx => ?_⟩
  obtain ⟨r, hr, hrv⟩ := hp k x hx
  obtain ⟨rv, hrv, he⟩ := join_assoc' hrv hvg
  exact ⟨rv, ⟨r, v, hr, hv, hrv⟩, he⟩

theorem wp_keep (d : Prog W V) (P : U → Set W) (Q : V → Set W) (x : U) :
    star (P x) (wp d Q) ⊆ wp (keep x d) (post P Q) := by
  rintro h ⟨u, v, hu, hv, hj⟩ g w hw
  obtain ⟨⟨⟨m, y⟩, hy⟩, hp⟩ := wp_frame d Q (P x) ⟨v, u, hv, hu, join_comm hj⟩ g w hw
  refine ⟨⟨(m, (x, y)), rfl, hy⟩, ?_⟩
  rintro k ⟨x', y'⟩ ⟨e, hy'⟩
  change x' = x at e
  subst x'
  obtain ⟨r, ⟨a, b, ha, hb, hab⟩, he⟩ := hp _ _ hy'
  exact ⟨r, ⟨b, a, hb, ha, join_comm hab⟩, he⟩

theorem wp_forward (c : Prog W U) (d : Prog W V) (P : U → Set W) (Q : V → Set W) :
    star (wp c P) (wp d Q) ⊆ wp (forward c d) (post P Q) := by
  exact (wp_frame c P (wp d Q)).trans (wp_bind _ _ _ _ (wp_keep d P Q))

theorem wp_backward (c : Prog W U) (d : Prog W V) (P : U → Set W) (Q : V → Set W) :
    star (wp c P) (wp d Q) ⊆ wp (backward c d) (post P Q) := by
  rintro h ⟨u, v, hu, hv, hj⟩ g w hw
  obtain ⟨⟨⟨m, y, x⟩, hy⟩, hp⟩ := wp_forward d c Q P ⟨v, u, hv, hu, join_comm hj⟩ g w hw
  refine ⟨⟨(m, (x, y)), hy⟩, ?_⟩
  rintro k ⟨x', y'⟩ hy'
  obtain ⟨r, ⟨a, b, ha, hb, hab⟩, he⟩ := hp _ _ hy'
  exact ⟨r, ⟨b, a, hb, ha, join_comm hab⟩, he⟩

end Silmaril.SSA.HeapLocal.Predicate.Proofs
