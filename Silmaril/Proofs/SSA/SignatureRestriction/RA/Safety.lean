module

public import Silmaril.SSA.SignatureRestriction.RA.Safety.Defs

/-! Reflection for the RA clauses of Neel Krishnaswami's thread safety. -/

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

variable {Q : RPostQ 𝔸 W F X} {Sp : RPostS 𝔸 W F}
  {D : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 F S).R X} {p : Part 𝔸 W F}

private theorem unfold_back {R : RSafeRel 𝔸 U W F X} (hc : Supports (↑D : Set 𝔸) c)
    (H : RSafeDF M sem R Q Sp D V (Tree.relabel f hf c) p) :
    RSafeDF (M.restrict f.withView) sem
      (fun Q Sp D V c p => Supports (↑D : Set 𝔸) c ∧ R Q Sp D V (Tree.relabel f hf c) p)
      Q Sp D V c p := by
  refine ⟨hc, H.view, fun x e => H.ret x (Tree.relabel_eq_ret.mpr e), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro κ rfl
    exact H.stop _ (Tree.relabel_thr f hf .stop _ κ)
  · rintro k v κ rfl g w hj
    obtain ⟨hn, hb⟩ := H.base _ _ _ (Tree.relabel_act f hf k v κ) g w hj
    refine ⟨mt (M.restrict_step_eq_none f.withView ⟨k, (v, V)⟩ w).mp hn, ?_⟩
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
    exact ⟨u, hu, hc', by
      rw [supp_prod, supp_prod, f.supp_ret hf, ← supp_prod, ← supp_prod]
      exact hs'⟩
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
    exact ⟨q, p₀, hj, fun _ _ h _ h' =>
      ⟨Tree.supports_sub_of_supports hc (Finset.subset_union_left.trans Finset.subset_union_left)
        (fun _ _ => rfl), hb _ _ h _ h'⟩⟩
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
    exact ⟨cl, p₀, hh, hj, fun _ _ h _ _ h' h'' =>
      ⟨Tree.supports_sub_of_supports hc (Finset.subset_union_left.trans Finset.subset_union_left)
        (fun _ _ => rfl), hb _ _ h _ _ h' h''⟩⟩
  · rintro a κ rfl
    obtain ⟨cl, p₀, pr, p₁, hh, hp, hj, hm, hj', hb⟩ := H.release a _ (Tree.relabel_thr f hf .release _ κ)
    exact ⟨cl, p₀, pr, p₁, hh, hp, hj, hm, hj', fun _ h =>
      ⟨Tree.supports_sub_of_supports hc subset_rfl (fun _ _ => rfl), hb _ h⟩⟩
  · rintro a κ rfl
    obtain ⟨r, p₀, hj, hb⟩ := H.destroy a _ (Tree.relabel_thr f hf .destroy _ κ)
    exact ⟨r, p₀, hj, fun _ _ h _ h' =>
      ⟨Tree.supports_sub_of_supports hc (Finset.subset_union_left.trans Finset.subset_union_left)
        (fun _ _ => rfl), hb _ _ h _ h'⟩⟩

/-- Exact criterion at a fixed view and part. No overlay is required. -/
theorem safe_iff : RSafeD (M.restrict f.withView) sem Q Sp D V c p ↔
    Supports (↑D : Set 𝔸) c ∧ RSafeD M sem Q Sp D V (Tree.relabel f hf c) p := by
  refine ⟨fun h => ⟨h.unfold.sup, h.relabel hf⟩, fun h => ?_⟩
  exact RSafeD.coind (R := fun Q Sp D V c p => Supports (↑D : Set 𝔸) c ∧
    RSafeD M sem Q Sp D V (Tree.relabel f hf c) p)
    (fun _ _ _ _ _ _ hx => unfold_back hf hx.1 hx.2.unfold) h

/-- For extra clauses, only test opcodes in the image. -/
theorem safeX_iff {E : XFam 𝔸 U W F}
    (he : ∀ k C, E (f.kind k) = some C → RecordsReply C) :
    RSafeX (M.restrict f.withView) sem (XFam.comap f E) Q Sp D V c p ↔
      Supports (↑D : Set 𝔸) c ∧ RSafeX M sem E Q Sp D V (Tree.relabel f hf c) p := by
  refine ⟨fun h => ⟨h.unfold.sup, h.relabel hf⟩, fun h => ?_⟩
  refine RSafeX.coind (R := fun Q Sp D V c p => Supports (↑D : Set 𝔸) c ∧
    RSafeX M sem E Q Sp D V (Tree.relabel f hf c) p) ?_ h
  rintro Q Sp D V c p ⟨hc, hs⟩
  have H := hs.unfold
  refine ⟨hc, H.view, fun ho => unfold_back hf hc (H.old ?_), ?_⟩
  · intro k v κ e
    obtain ⟨l, a, η, rfl⟩ := base_back hf e
    rw [Tree.relabel_act] at e
    obtain rfl := Sum.inl.inj (congrArg ActSig.Act.kind (Tree.node_act_inj e))
    exact Option.map_eq_none_iff.mp (ho l a η rfl)
  · rintro k a κ _ rfl hC
    obtain ⟨C, heq, rfl⟩ := Option.map_eq_some_iff.mp hC
    have ht := H.extra _ _ _ C (Tree.relabel_act f hf k a κ) heq
    refine C.mono ?_ (C.grow (he k C heq ht))
    rintro D' V' b p' ⟨hd, hb, h'⟩
    rw [← f.supp_ret hf k b] at hb
    have hs' : Supports (↑D' : Set 𝔸) (f.ret k b) := supports_mono hb (supp_supports _)
    exact ⟨Tree.supports_sub_of_supports hc hd hs', h'⟩

end SSA.SignatureRestriction.Viewed.Proofs
