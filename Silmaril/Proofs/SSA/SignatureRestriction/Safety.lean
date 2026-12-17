module

public import Silmaril.SSA.SignatureRestriction.Order.Thms

/-! Safety with precise release. Reflection needs support at the root only. -/

public section

namespace SSA.SignatureRestriction.Proofs

open Nom SepAlg Pool
open scoped ProdAlg

universe u

variable {𝔸 W F X : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 F] [Nominal 𝔸 X] {S U : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (U.Arg k)] [∀ k, Nominal 𝔸 (U.Ret k)]
  {f : ActSig.Hom 𝔸 S U} (hf : f.RetBij)
  {M : Machine 𝔸 U W} {sem : F → Set (Part 𝔸 W F)}

variable {Q : Finset 𝔸 → Set (X × Part 𝔸 W F)} {Sp : Finset 𝔸 → Set (Part 𝔸 W F)}
  {D : Finset 𝔸} {c d : Tree (thrSigF 𝔸 F S).R X} {p : Part 𝔸 W F}

/-- One unfolding, shared by ordinary safety and the effect clause. -/
theorem mapSafeF {R : SafeRelD 𝔸 S W F X} (H : (M.restrict f).SafeDFRev sem R Q Sp D c p) :
    M.SafeDFRev sem (fun Q Sp D d p => ∃ c, R Q Sp D c p ∧ Tree.relabel f hf c = d)
      Q Sp D (Tree.relabel f hf c) p := by
  refine ⟨Tree.relabel_supports H.sup, fun x e => H.ret x (Tree.relabel_eq_ret.mp e), ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro κ he
    obtain ⟨η, e, _⟩ := Tree.relabel_eq_thr he
    exact H.stop η e
  · intro k v κ he g w hj
    obtain ⟨l, a, η, rfl⟩ := base_back hf he
    rw [Tree.relabel_act] at he
    obtain rfl := Sum.inl.inj (congrArg ActSig.Act.kind (Tree.node_act_inj he))
    obtain rfl := eq_of_heq (ActSig.Act.mk.inj (Tree.node_act_inj he)).2
    obtain rfl := Tree.node_inj he
    obtain ⟨hn, hh⟩ := H.base l a η rfl g w hj
    refine ⟨mt (M.restrict_step_eq_none f ⟨l, a⟩ w).mpr hn, ?_⟩
    intro B b w' hb hd
    obtain ⟨h', hj', hr⟩ := hh B _ w' ((Machine.restrict_actStep hf).mpr hb) hd
    rw [supp_reply hf] at hr
    exact ⟨h', hj', _, hr, rfl⟩
  · intro P Qf κ he
    obtain ⟨η, e, rfl⟩ := Tree.relabel_eq_thr he
    obtain ⟨hp, pc, pp, hm, hj, hb⟩ := H.fork P Qf η e
    exact ⟨hp, pc, pp, hm, hj, fun a ha =>
      ⟨⟨_, (hb a ha).1, rfl⟩, fun _ h => ⟨_, (hb a ha).2 _ h, rfl⟩⟩⟩
  · intro a κ he
    obtain ⟨η, e, rfl⟩ := Tree.relabel_eq_thr he
    obtain ⟨q, p₀, hj, hb⟩ := H.join a η e
    exact ⟨q, p₀, hj, fun _ h _ h' => ⟨_, hb _ h _ h', rfl⟩⟩
  · intro a κ he
    obtain ⟨η, e, rfl⟩ := Tree.relabel_eq_thr he
    obtain ⟨q, p₀, hj, hm, hb⟩ := H.detach a η e
    exact ⟨q, p₀, hj, hm, _, hb, rfl⟩
  · intro r κ he
    obtain ⟨η, e, rfl⟩ := Tree.relabel_eq_thr he
    obtain ⟨hp, pr, p₀, hm, hj, hb⟩ := H.newlock r η e
    exact ⟨hp, pr, p₀, hm, hj, fun _ h _ h' => ⟨_, hb _ h _ h', rfl⟩⟩
  · intro a κ he
    obtain ⟨η, e, rfl⟩ := Tree.relabel_eq_thr he
    obtain ⟨cl, p₀, hh, hj, hb⟩ := H.acquire a η e
    exact ⟨cl, p₀, hh, hj, fun _ h _ _ h' h'' => ⟨_, hb _ h _ _ h' h'', rfl⟩⟩
  · intro a κ he
    obtain ⟨η, e, rfl⟩ := Tree.relabel_eq_thr he
    obtain ⟨cl, p₀, pr, p₁, hh, hp, hj, hm, hj', hb⟩ := H.release a η e
    exact ⟨cl, p₀, pr, p₁, hh, hp, hj, hm, hj', fun _ h => ⟨_, hb _ h, rfl⟩⟩
  · intro a κ he
    obtain ⟨η, e, rfl⟩ := Tree.relabel_eq_thr he
    obtain ⟨r, p₀, hj, hb⟩ := H.destroy a η e
    exact ⟨r, p₀, hj, fun _ h _ h' => ⟨_, hb _ h _ h', rfl⟩⟩

theorem safe (h : (M.restrict f).SafeDRev sem Q Sp D c p) :
    M.SafeDRev sem Q Sp D (Tree.relabel f hf c) p := by
  let R : SafeRelD 𝔸 U W F X := fun Q Sp D d p =>
    ∃ c, (M.restrict f).SafeDRev sem Q Sp D c p ∧ Tree.relabel f hf c = d
  refine ⟨R, ⟨c, h, rfl⟩, ?_⟩
  rintro Q Sp D _ p ⟨c, hs, rfl⟩
  exact mapSafeF hf hs.unfold

theorem safe_back (hc : Supports (↑D : Set 𝔸) c)
    (h : M.SafeDRev sem Q Sp D (Tree.relabel f hf c) p) :
    (M.restrict f).SafeDRev sem Q Sp D c p := by
  let R : SafeRelD 𝔸 S W F X := fun Q Sp D c p =>
    Supports (↑D : Set 𝔸) c ∧ M.SafeDRev sem Q Sp D (Tree.relabel f hf c) p
  refine ⟨R, ⟨hc, h⟩, ?_⟩
  rintro Q Sp D c p ⟨hc, hs⟩
  have H := hs.unfold
  refine ⟨hc, fun x e => H.ret x (Tree.relabel_eq_ret.mpr e), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro κ rfl
    exact H.stop _ (Tree.relabel_thr f hf .stop _ κ)
  · rintro k v κ rfl g w hj
    obtain ⟨hn, hb⟩ := H.base _ _ _ (Tree.relabel_act f hf k v κ) g w hj
    refine ⟨mt (M.restrict_step_eq_none f _ w).mp hn, ?_⟩
    intro B b w' ha hd
    have hsub : D ⊆ D ∪ supp w ∪ supp (b, w') :=
      Finset.subset_union_left.trans Finset.subset_union_left
    have hr : Supports (↑(D ∪ supp w ∪ supp (b, w')) : Set 𝔸) b :=
      supports_mono (by
        rw [supp_prod]
        exact Finset.subset_union_left.trans Finset.subset_union_right) (supp_supports b)
    have hc' := Tree.supports_sub_of_supports hc hsub hr
    obtain ⟨r, rfl⟩ := (hf k).2 b
    obtain ⟨u, hu, hs'⟩ := hb B r w' ((Machine.restrict_actStep hf).mp ha) hd
    exact ⟨u, hu, hc', by rw [supp_reply hf]; exact hs'⟩
  · rintro P Qf κ rfl
    obtain ⟨hp, pc, pp, hm, hj, hb⟩ := H.fork P Qf _ (Tree.relabel_thr f hf .fork _ κ)
    refine ⟨hp, pc, pp, hm, hj, fun a ha => ?_⟩
    obtain ⟨hl, hr⟩ := hb a ha
    refine ⟨⟨?_, hl⟩, fun _ h => ⟨?_, hr _ h⟩⟩
    · exact Tree.supports_sub_of_supports hc (Finset.subset_insert _ _) (fun _ _ => rfl)
    · exact Tree.supports_sub_of_supports hc (Finset.subset_insert _ _)
        (fun _ h => congrArg Sum.inl (h a (Finset.mem_insert_self a D)))
  · rintro a κ rfl
    obtain ⟨q, p₀, hj, hb⟩ := H.join a _ (Tree.relabel_thr f hf .join _ κ)
    exact ⟨q, p₀, hj, fun _ h _ h' =>
      ⟨Tree.supports_sub_of_supports hc Finset.subset_union_left (fun _ _ => rfl), hb _ h _ h'⟩⟩
  · rintro a κ rfl
    obtain ⟨q, p₀, hj, hm, hb⟩ := H.detach a _ (Tree.relabel_thr f hf .detach _ κ)
    exact ⟨q, p₀, hj, hm, Tree.supports_sub_of_supports hc subset_rfl (fun _ _ => rfl), hb⟩
  · rintro r κ rfl
    obtain ⟨hp, pr, p₀, hm, hj, hb⟩ := H.newlock r _ (Tree.relabel_thr f hf .newlock _ κ)
    exact ⟨hp, pr, p₀, hm, hj, fun a h _ h' =>
      ⟨Tree.supports_sub_of_supports hc (Finset.subset_insert _ _)
        (fun _ h => h a (Finset.mem_insert_self a D)), hb a h _ h'⟩⟩
  · rintro a κ rfl
    obtain ⟨cl, p₀, hh, hj, hb⟩ := H.acquire a _ (Tree.relabel_thr f hf .acquire _ κ)
    exact ⟨cl, p₀, hh, hj, fun _ h _ _ h' h'' =>
      ⟨Tree.supports_sub_of_supports hc Finset.subset_union_left (fun _ _ => rfl), hb _ h _ _ h' h''⟩⟩
  · rintro a κ rfl
    obtain ⟨cl, p₀, pr, p₁, hh, hp, hj, hm, hj', hb⟩ := H.release a _ (Tree.relabel_thr f hf .release _ κ)
    exact ⟨cl, p₀, pr, p₁, hh, hp, hj, hm, hj', fun _ h =>
      ⟨Tree.supports_sub_of_supports hc subset_rfl (fun _ _ => rfl), hb _ h⟩⟩
  · rintro a κ rfl
    obtain ⟨r, p₀, hj, hb⟩ := H.destroy a _ (Tree.relabel_thr f hf .destroy _ κ)
    exact ⟨r, p₀, hj, fun _ h _ h' =>
      ⟨Tree.supports_sub_of_supports hc Finset.subset_union_left (fun _ _ => rfl), hb _ h _ h'⟩⟩

/-- Exact safety criterion for a possibly many-to-one change of action signatures. -/
theorem safe_iff : (M.restrict f).SafeDRev sem Q Sp D c p ↔
    Supports (↑D : Set 𝔸) c ∧ M.SafeDRev sem Q Sp D (Tree.relabel f hf c) p := by
  exact ⟨fun h => ⟨h.unfold.sup, safe hf h⟩, fun h => safe_back hf h.1 h.2⟩

/-- The two root supports are the exact extra conditions for safe order. -/
theorem le_iff : LeSRev (M.restrict f) sem Sp D c d p ↔
    Supports (↑D : Set 𝔸) c ∧ Supports (↑D : Set 𝔸) d ∧
    LeSRev M sem Sp D (Tree.relabel f hf c) (Tree.relabel f hf d) p := by
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨a.unfold.sup, b.unfold.sup, safe hf a, safe hf b, (showsLe_iff hf).mpr h⟩
  · rintro ⟨hc, hd, a, b, h⟩
    exact ⟨safe_back hf hc a, safe_back hf hd b, (showsLe_iff hf).mp h⟩

end SSA.SignatureRestriction.Proofs
