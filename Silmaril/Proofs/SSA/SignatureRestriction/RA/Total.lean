module

public import Silmaril.SSA.SignatureRestriction.Pool.Thms
public import Silmaril.SSA.KrishnaswamiBridge.RA.Atomic.Relabel.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.SafeTot.Thms

/-! Ordinal stages of RA safety with levels and precise release. -/

public section

namespace SSA.SignatureRestriction.Viewed.Proofs

open Nom SepAlg Pool Machine RAV
open scoped ProdAlg

variable {𝔸 W F X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 F] [Nominal 𝔸 X] {S U : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (U.Arg k)] [∀ k, Nominal 𝔸 (U.Ret k)]
  {f : ActSig.Hom 𝔸 S U} (hf : f.RetBij)
  {M : Machine 𝔸 (U.withView 𝔸) W} {sem : RSem 𝔸 W F}

variable {Q : RPostQT 𝔸 W F X} {Sp : RPostST 𝔸 W F} {tot : Prop} {lvl : F → ℕ}
  {D : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 F S).R X} {p : Part 𝔸 W F}
  {m : WithTop ℕ} {O : Finset ℕ} {α : Ordinal.{0}}

private theorem stage (h : RSafeDTO (M.restrict f.withView) tot sem lvl α Q Sp D V c p m O) :
    RSafeDTO M tot sem lvl α Q Sp D V (Tree.relabel f hf c) p m O := by
  induction α using WellFoundedLT.induction generalizing Q Sp D V c p m O
  rename_i α ih
  obtain ⟨β, hβ, H⟩ := rSafeDTO_iff.mp h
  refine rSafeDTO_iff.mpr ⟨β, hβ, ?_⟩
  refine ⟨Tree.relabel_supports H.sup, H.view, fun e => H.bot (Tree.relabel_eq_bot.mp e), fun x e => H.ret x (Tree.relabel_eq_ret.mp e), ?_, ?_,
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
    obtain ⟨hn, he, hh⟩ := H.base l a η rfl g w hj
    refine ⟨mt (M.restrict_step_eq_none f.withView ⟨l, (a, V)⟩ w).mpr hn,
      fun t => mt (M.restrict_step_eq_some_empty f.withView ⟨l, (a, V)⟩ w).mpr (he t), ?_⟩
    intro B b V' w' hb hd
    obtain ⟨h', hj', hr⟩ := hh B _ V' w'
      ((restrict_actStep hf.withView (a := ⟨l, (a, V)⟩) (b' := (b, V'))).mpr hb) hd
    rw [supp_prod, supp_prod, f.supp_ret hf, ← supp_prod, ← supp_prod] at hr
    exact ⟨h', hj', ih β hβ hr⟩
  · intro P Qf κ he
    obtain ⟨η, e, rfl⟩ := Tree.relabel_eq_thr he
    obtain ⟨hp, pc, pp, hm, hj, ht, hb⟩ := H.fork P Qf η e
    exact ⟨hp, pc, pp, hm, hj, ht, fun a ha =>
      ⟨ih β hβ (hb a ha).1, fun _ h => ih β hβ ((hb a ha).2 _ h)⟩⟩
  · intro a κ he
    obtain ⟨η, e, rfl⟩ := Tree.relabel_eq_thr he
    obtain ⟨q, p₀, hj, ht, hb⟩ := H.join a η e
    exact ⟨q, p₀, hj, ht, fun _ _ h _ h' => ih β hβ (hb _ _ h _ h')⟩
  · intro a κ he
    obtain ⟨η, e, rfl⟩ := Tree.relabel_eq_thr he
    obtain ⟨q, p₀, hj, hm, hb⟩ := H.detach a η e
    exact ⟨q, p₀, hj, hm, ih β hβ hb⟩
  · intro r κ he
    obtain ⟨η, e, rfl⟩ := Tree.relabel_eq_thr he
    obtain ⟨hp, pr, p₀, hm, hj, ht, hb⟩ := H.newlock r η e
    exact ⟨hp, pr, p₀, hm, hj, ht, fun _ h _ h' => ih β hβ (hb _ h _ h')⟩
  · intro a κ he
    obtain ⟨η, e, rfl⟩ := Tree.relabel_eq_thr he
    obtain ⟨cl, p₀, hh, hj, ht, hb⟩ := H.acquire a η e
    exact ⟨cl, p₀, hh, hj, ht, fun _ _ h _ _ h' h'' => ih β hβ (hb _ _ h _ _ h' h'')⟩
  · intro a κ he
    obtain ⟨η, e, rfl⟩ := Tree.relabel_eq_thr he
    obtain ⟨cl, p₀, pr, p₁, hh, hp, hj, hm, hj', ht, hb⟩ := H.release a η e
    exact ⟨cl, p₀, pr, p₁, hh, hp, hj, hm, hj', ht, fun _ h => ih β hβ (hb _ h)⟩
  · intro a κ he
    obtain ⟨η, e, rfl⟩ := Tree.relabel_eq_thr he
    obtain ⟨r, p₀, hj, hb⟩ := H.destroy a η e
    exact ⟨r, p₀, hj, fun _ _ h _ h' => ih β hβ (hb _ _ h _ h')⟩

private theorem stage_back (hc : Supports (↑D : Set 𝔸) c)
    (h : RSafeDTO M tot sem lvl α Q Sp D V (Tree.relabel f hf c) p m O) :
    RSafeDTO (M.restrict f.withView) tot sem lvl α Q Sp D V c p m O := by
  induction α using WellFoundedLT.induction generalizing Q Sp D V c p m O
  rename_i α ih
  obtain ⟨β, hβ, H⟩ := rSafeDTO_iff.mp h
  refine rSafeDTO_iff.mpr ⟨β, hβ, ?_⟩
  refine ⟨hc, H.view, fun e => H.bot (Tree.relabel_eq_bot.mpr e), fun x e => H.ret x (Tree.relabel_eq_ret.mpr e), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro κ rfl
    exact H.stop _ (Tree.relabel_thr f hf .stop _ κ)
  · rintro k v κ rfl g w hj
    obtain ⟨hn, he, hb⟩ := H.base _ _ _ (Tree.relabel_act f hf k v κ) g w hj
    refine ⟨mt (M.restrict_step_eq_none f.withView ⟨k, (v, V)⟩ w).mp hn,
      fun t => mt (M.restrict_step_eq_some_empty f.withView ⟨k, (v, V)⟩ w).mp (he t), ?_⟩
    intro B b V' w' ha hd
    have hsub : D ⊆ D ∪ supp w ∪ supp ((b, V'), w') :=
      Finset.subset_union_left.trans Finset.subset_union_left
    have hr : Supports (↑(D ∪ supp w ∪ supp ((b, V'), w')) : Set 𝔸) b :=
      supports_mono (by
        rw [supp_prod, supp_prod]
        exact Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_right)) (supp_supports b)
    have hc' := Tree.supports_sub_of_supports hc hsub hr
    obtain ⟨r, rfl⟩ := (hf k).2 b
    obtain ⟨u, hu, hs'⟩ := hb B r V' w'
      ((restrict_actStep hf.withView (a := ⟨k, (v, V)⟩) (b' := (r, V'))).mp ha) hd
    exact ⟨u, hu, ih β hβ hc' (by
      rw [supp_prod, supp_prod, f.supp_ret hf, ← supp_prod, ← supp_prod]
      exact hs')⟩
  · rintro P Qf κ rfl
    obtain ⟨hp, pc, pp, hm, hj, ht, hb⟩ := H.fork P Qf _ (Tree.relabel_thr f hf .fork _ κ)
    refine ⟨hp, pc, pp, hm, hj, ht, fun a ha => ?_⟩
    obtain ⟨hl, hr⟩ := hb a ha
    refine ⟨ih β hβ ?_ hl, fun _ h => ih β hβ ?_ (hr _ h)⟩
    · exact Tree.supports_sub_of_supports hc (Finset.subset_insert _ _) (fun _ _ => rfl)
    · exact Tree.supports_sub_of_supports hc (Finset.subset_insert _ _)
        (fun _ h => congrArg Sum.inl (h a (Finset.mem_insert_self a D)))
  · rintro a κ rfl
    obtain ⟨q, p₀, hj, ht, hb⟩ := H.join a _ (Tree.relabel_thr f hf .join _ κ)
    exact ⟨q, p₀, hj, ht, fun _ _ h _ h' =>
      ih β hβ (Tree.supports_sub_of_supports hc (Finset.subset_union_left.trans Finset.subset_union_left)
        (fun _ _ => rfl)) (hb _ _ h _ h')⟩
  · rintro a κ rfl
    obtain ⟨q, p₀, hj, hm, hb⟩ := H.detach a _ (Tree.relabel_thr f hf .detach _ κ)
    exact ⟨q, p₀, hj, hm, ih β hβ (Tree.supports_sub_of_supports hc subset_rfl (fun _ _ => rfl)) hb⟩
  · rintro r κ rfl
    obtain ⟨hp, pr, p₀, hm, hj, ht, hb⟩ := H.newlock r _ (Tree.relabel_thr f hf .newlock _ κ)
    exact ⟨hp, pr, p₀, hm, hj, ht, fun a h _ h' =>
      ih β hβ (Tree.supports_sub_of_supports hc (Finset.subset_insert _ _)
        (fun _ h => h a (Finset.mem_insert_self a D))) (hb a h _ h')⟩
  · rintro a κ rfl
    obtain ⟨cl, p₀, hh, hj, ht, hb⟩ := H.acquire a _ (Tree.relabel_thr f hf .acquire _ κ)
    exact ⟨cl, p₀, hh, hj, ht, fun _ _ h _ _ h' h'' =>
      ih β hβ (Tree.supports_sub_of_supports hc (Finset.subset_union_left.trans Finset.subset_union_left)
        (fun _ _ => rfl)) (hb _ _ h _ _ h' h'')⟩
  · rintro a κ rfl
    obtain ⟨cl, p₀, pr, p₁, hh, hp, hj, hm, hj', ht, hb⟩ := H.release a _ (Tree.relabel_thr f hf .release _ κ)
    exact ⟨cl, p₀, pr, p₁, hh, hp, hj, hm, hj', ht, fun _ h =>
      ih β hβ (Tree.supports_sub_of_supports hc subset_rfl (fun _ _ => rfl)) (hb _ h)⟩
  · rintro a κ rfl
    obtain ⟨r, p₀, hj, hb⟩ := H.destroy a _ (Tree.relabel_thr f hf .destroy _ κ)
    exact ⟨r, p₀, hj, fun _ _ h _ h' =>
      ih β hβ (Tree.supports_sub_of_supports hc (Finset.subset_union_left.trans Finset.subset_union_left)
        (fun _ _ => rfl)) (hb _ _ h _ h')⟩

/-- Even the ordinal stage is unchanged, for both modes and every lockset. -/
theorem stage_iff : RSafeDTO (M.restrict f.withView) tot sem lvl α Q Sp D V c p m O ↔
    Supports (↑D : Set 𝔸) c ∧ RSafeDTO M tot sem lvl α Q Sp D V (Tree.relabel f hf c) p m O := by
  constructor
  · intro hs
    obtain ⟨_, _, H⟩ := rSafeDTO_iff.mp hs
    exact ⟨H.sup, stage hf hs⟩
  · rintro ⟨hc, hs⟩
    exact stage_back hf hc hs

theorem total_iff : RSafeDTot (M.restrict f.withView) tot sem lvl Q Sp D V c p m O ↔
    Supports (↑D : Set 𝔸) c ∧ RSafeDTot M tot sem lvl Q Sp D V (Tree.relabel f hf c) p m O := by
  constructor
  · rintro ⟨α, hs⟩
    obtain ⟨hc, ht⟩ := (stage_iff hf).mp hs
    exact ⟨hc, α, ht⟩
  · rintro ⟨hc, α, hs⟩
    exact ⟨α, stage_back hf hc hs⟩

end SSA.SignatureRestriction.Viewed.Proofs
