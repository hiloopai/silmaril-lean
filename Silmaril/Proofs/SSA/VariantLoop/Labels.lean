module

public import Silmaril.Proofs.SSA.VariantLoop.Loop

/-! # Uniform loop witnesses from decreasing ghost variants

Independent results for **Neel Krishnaswami**'s *ssa-v2*,
`notes/concurrent/total-runs.md` (O1) at
`d074be4b2ee66ad5192b7889c8ffc0100a9e300d`.
See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.Pool.VariantLoop.Proofs
open Designated Designated.Ref Designated.SC Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {l k : S.LTy} {ι : Type}
variable (hW : NomSepAlg.W1 A W) (hE : I.mach.Equivariant)
  (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a)
  {s : Finset A} {K : PostL T l} {J : ι → PostL T k}
  {c : I.lab k → T.Tr (I.lab (.prod l k))} {p : Plan T l k ι}

include hW hE hI hL in
theorem uniform (hs : p.Supported s) (hc : FunSupports (↑s : Set A) c)
    (hm : ∀ n, PostSupp s (post p.less K J n)) (cov : p.Covers J) (rd : p.Rounds s c K J)
    (x : I.lab k) (P : Set (LPart A W T.Fml)) (en : P.Nonempty → ∃ n, P ⊆ J n x) :
    TotalBounds.Uniform K (s ∪ supp x) (Tree.dagger c x) P := by
  by_cases h : P.Nonempty
  · obtain ⟨n, incl⟩ := en h
    refine ⟨p.tree n x, fun q hq D hD hp => ?_⟩
    exact bound hW hE hI hL hs hc hm cov rd n x q (incl hq) D
      (Finset.subset_union_left.trans hD) (Finset.subset_union_right.trans hD) hp
  · exact ⟨⊥, fun q hq => (h ⟨q, hq⟩).elim⟩

variable {Γ : Ctx S} {ξ : Comp Γ} {j : S.LTy} {B : S.Ty}
  {F : LTyR T.parts Γ j} {H : LTyR T.parts Γ l} {V : LTyR T.parts (B :: Γ) k}
  {a : CTm T Γ ξ j (.lab l)} {b : CTm T Γ ξ (.prod l k) (.lab k)}

theorem rounds_of_lower (γ : I.env Γ) (g : Plan T l k (T.parts.ty B))
    (hr : ∀ (π : FinPerm A) m n, g.less m n → g.less (π • m) (π • n))
    (upper : ∀ n x q, q ∈ V.at (γ, n) x → ∀ D, supp (𝔸 := A) ((γ, n) : I.env (B :: Γ)) ∪ supp x ⊆ D →
      supp q.1 ⊆ D → TotalBounds.Bounds ((LTyR.prod H.wk (V.lower g.less hr)).at (γ, n)) D
        (b.wkG.den (γ, n) x) (g.body n x) q) :
    g.Rounds (supp γ) (b.den γ) (H.at γ) (fun n => V.at (γ, n)) := by
  intro n x q mem D hD hx hq
  refine ⟨supp n, ?_⟩
  have hres : supp (𝔸 := A) ((γ, n) : I.env (B :: Γ)) ∪ supp x ⊆ D ∪ supp n := by
    rw [supp_cons]
    exact Finset.union_subset (Finset.union_subset_union_left hD) (hx.trans Finset.subset_union_left)
  have t := upper n x q mem _ hres (hq.trans Finset.subset_union_left)
  have eq : (LTyR.prod H.wk (V.lower g.less hr)).at (γ, n) =
      post g.less (H.at γ) (fun m => V.at (γ, m)) n := by
    funext y
    cases y with
    | inl v => exact LTyR.at_wk H _ v
    | inr v => exact LTyR.at_lower g.less hr V γ n v
  rwa [CTm.den_wkG, eq] at t

include hW hE hI hL in
theorem finish {γ : I.env Γ} {x : I.lab k} {P : Set (LPart A W T.Fml)}
    (h : TotalBounds.Uniform (H.at γ) (supp γ ∪ supp x) (Tree.dagger (b.den γ) x) P)
    {d : I.lab l → T.Tr (I.lab j)} (hd : FunSupports (↑(supp (𝔸 := A) γ) : Set A) d)
    (he : ∀ y u, u ∈ H.at γ y → ∀ D, supp γ ∪ supp y ⊆ D → supp u.1 ⊆ D →
      TotalBounds.Bounds (F.at γ) D (a.den γ y) (d y) u) :
    TotalBounds.Uniform (F.at γ) (supp γ ∪ supp x) ((CTm.fix a b).den γ x) P := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t.bind d, fun q hq D hD hp => ?_⟩
  have init := ht q hq D hD hp
  have hs := Finset.subset_union_left.trans hD
  exact bind hW hE hI hL (a.funSupports_den γ) hd (postSupp_at H γ) hs hp init.1 init.2
    (fun y u E he' hy hu mem => he y u mem E (Finset.union_subset (hs.trans he') hy) hu)

include hW hE hI hL in
theorem fixLab
    (exit : ∀ γ : I.env Γ, ∃ d : I.lab l → T.Tr (I.lab j), FunSupports (↑(supp (𝔸 := A) γ) : Set A) d ∧
      ∀ x q, q ∈ H.at γ x → ∀ D, supp γ ∪ supp x ⊆ D → supp q.1 ⊆ D →
        TotalBounds.Bounds (F.at γ) D (a.den γ x) (d x) q)
    (body : ∀ γ, ∃ g : Plan T l k (T.parts.ty B), g.Supported (supp γ) ∧
      (∀ n, PostSupp (supp γ) (post g.less (H.at γ) (fun m => V.at (γ, m)) n)) ∧
      g.Covers (fun n => V.at (γ, n)) ∧ g.Rounds (supp γ) (b.den γ) (H.at γ) (fun n => V.at (γ, n)))
    (entry : ∀ γ x, (V.ex.at γ x).Nonempty → ∃ n, V.ex.at γ x ⊆ V.at (γ, n) x) :
    TotalBounds.Lab F (.fix a b) V.ex := by
  intro γ x
  obtain ⟨d, hd, he⟩ := exit γ
  obtain ⟨g, hg, hm, cov, rd⟩ := body γ
  exact finish hW hE hI hL (uniform hW hE hI hL hg (b.funSupports_den γ) hm cov rd x _ (entry γ x)) hd he

end SSA.Pool.VariantLoop.Proofs
