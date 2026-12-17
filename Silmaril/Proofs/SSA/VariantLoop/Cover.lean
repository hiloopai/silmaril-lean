module

public import Silmaril.Proofs.SSA.VariantLoop.Labels
public import Silmaril.Proofs.SSA.VariantLoop.Selection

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

open TotalBounds

/-- The set of covering indices is invariant on argument orbits. Choose
from that set, never from the witnesses of a particular holding. -/
private theorem choose_next {s : Finset A} {J : ι → PostL T k} {r : ι → ι → Prop}
    (hJ : ∀ n, PostSupp s (J n))
    (covers : ∀ n x, ∃ t, ∀ m, r m n → ∀ q ∈ J m x, r t n ∧ q ∈ J t x) :
    ∃ f : ι → I.lab k → ι,
      (∀ π : FinPerm A, (∀ a ∈ s, π a = a) → ∀ n x, f n (π • x) = f n x) ∧
      (∀ n m, r m n → ∀ x q, q ∈ J m x → r (f n x) n ∧ q ∈ J (f n x) x) := by
  let candidates (n : ι) (x : I.lab k) : Set ι :=
    {t | ∀ m, r m n → ∀ q ∈ J m x, r t n ∧ q ∈ J t x}
  have mem (n : ι) (x : I.lab k) : (candidates n x).Nonempty := covers n x
  have shift (π : FinPerm A) (hp : ∀ a ∈ s, π a = a) (n : ι) (x : I.lab k) :
      candidates n x ⊆ candidates n (π • x) := by
    intro t ht m hm q hq
    have h := hJ m π⁻¹ (fun a ha => FinPerm.inv_apply_of_fixes (hp a ha)) _ _ hq
    rw [inv_smul_smul] at h
    obtain ⟨lt, val⟩ := ht m hm _ h
    exact ⟨lt, by simpa only [smul_inv_smul] using hJ t π hp x _ val⟩
  refine ⟨fun n x => (mem n x).choose, ?_, fun n m lt x q h => (mem n x).choose_spec m lt q h⟩
  intro π hp n x
  have inv := shift π⁻¹ (fun a ha => FinPerm.inv_apply_of_fixes (hp a ha)) n (π • x)
  rw [inv_smul_smul] at inv
  simp only [Set.Subset.antisymm inv (shift π hp n x)]

variable {Γ : Ctx S} {ξ : Comp Γ} {j : S.LTy} {B : S.Ty}
  {F : LTyR T.parts Γ j} {H : LTyR T.parts Γ l} {V : LTyR T.parts (B :: Γ) k}
  {a : CTm T Γ ξ j (.lab l)} {b : CTm T Γ ξ (.prod l k) (.lab k)}
  {r : T.parts.ty B → T.parts.ty B → Prop}
  {hr : ∀ (π : FinPerm A) m n, r m n → r (π • m) (π • n)}

/-- Restrict the recursion to known indices. A smaller witness from the
full type, even one naming private atoms, can be replaced in the lower post. -/
private theorem covered_plan (he : I.mach.Equivariant) (rk : Rigid A (I.lab k)) (wf : WellFounded r)
    (body : Lab (LTyR.prod H.wk (V.lower r hr)) b.wkG V)
    {γ : I.env Γ} {C : Set (T.parts.ty B)} (cover : Feedback V r γ C) :
    ∃ p : Plan T l k C, p.Supported (supp γ) ∧ p.Covers (fun m => V.at (γ, m.val)) ∧
      (∀ n, PostSupp (supp γ) (post p.less (H.at γ) (fun m => V.at (γ, m.val)) n)) ∧
      p.Rounds (supp γ) (b.den γ) (H.at γ) (fun m => V.at (γ, m.val)) := by
  let lt (t n : C) := r t.val n.val
  let J (n : C) : PostL T k := V.at (γ, n.val)
  have names (n : C) : supp (𝔸 := A) ((γ, n.val) : I.env (B :: Γ)) = supp γ := by
    rw [supp_cons, Finset.union_eq_left.mpr (cover.known n.val n.property)]
  have hj (n : C) : PostSupp (T := T) (l := k) (supp γ) (J n) := (names n) ▸ postSupp_at V (γ, n.val)
  have hm (n : C) := post_supported lt (postSupp_at H γ) hj n
  have fb (n : C) (x : I.lab k) : ∃ t : C, ∀ m : C, lt m n → ∀ q ∈ J m x, lt t n ∧ q ∈ J t x := by
    obtain ⟨t, ht, hc⟩ := cover.feedback n.val n.property x
    exact ⟨⟨t, ht⟩, fun m => hc m.val⟩
  obtain ⟨next, hnext, hn⟩ := choose_next hj fb
  have same (n : C) :
      (LTyR.prod H.wk (V.lower r hr)).at (γ, n.val) = post lt (H.at γ) J n := by
    funext y
    cases y with
    | inl v => exact LTyR.at_wk H _ v
    | inr v =>
      change (V.lower r hr).at (γ, n.val) v = _
      rw [LTyR.at_lower]
      ext q
      constructor
      · rintro ⟨m, lt', mem⟩
        obtain ⟨t, ht, hc⟩ := cover.feedback n.val n.property v
        exact ⟨⟨t, ht⟩, hc m lt' q mem⟩
      · rintro ⟨m, lt', mem⟩
        exact ⟨m.val, lt', mem⟩
  have all (n : C) (x : I.lab k) :
      Uniform (post lt (H.at γ) J n) (supp γ ∪ supp x) (b.den γ x) (J n x) := by
    have h := body (γ, n.val) x
    rwa [names, same, CTm.den_wkG] at h
  choose d hd good using fun n => family he (hm n) (hj n) (b.funSupports_den γ) rk (all n)
  let p : Plan T l k C := ⟨lt, wf.onFun, next, d⟩
  refine ⟨p, ⟨hd, hnext⟩, hn, hm, ?_⟩
  intro n x q h D hs hx hq
  exact ⟨∅, by rw [Finset.union_empty]; exact good n x q h D (Finset.union_subset hs hx) hq⟩

theorem fix_on (hW : NomSepAlg.W1 A W) (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a)
    (rl : Rigid A (I.lab l)) (rk : Rigid A (I.lab k)) (wf : WellFounded r)
    (exit : Lab F a H) (body : Lab (LTyR.prod H.wk (V.lower r hr)) b.wkG V)
    {γ : I.env Γ} {C : Set (T.parts.ty B)} (cover : Feedback V r γ C)
    (x : I.lab k) (P : Set (LPart A W T.Fml)) (entry : P.Nonempty → ∃ n ∈ C, P ⊆ V.at (γ, n) x) :
    Uniform (F.at γ) (supp γ ∪ supp x) ((CTm.fix a b).den γ x) P := by
  obtain ⟨p, hs, cov, hm, rd⟩ := covered_plan hE rk wf body cover
  obtain ⟨d, hd, he⟩ := family hE (postSupp_at F γ) (postSupp_at H γ) (a.funSupports_den γ) rl (exit γ)
  have en : P.Nonempty → ∃ n : C, P ⊆ V.at (γ, n.val) x := by
    intro mem
    obtain ⟨n, hn, hi⟩ := entry mem
    exact ⟨⟨n, hn⟩, hi⟩
  exact finish hW hE hI hL (uniform hW hE hI hL hs (b.funSupports_den γ) hm cov rd x P en) hd he

theorem fix_covered (hW : NomSepAlg.W1 A W) (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a)
    (rl : Rigid A (I.lab l)) (rk : Rigid A (I.lab k)) (wf : WellFounded r)
    (exit : Lab F a H) (body : Lab (LTyR.prod H.wk (V.lower r hr)) b.wkG V)
    (cover : ∀ γ, ∃ C, Cover V r γ C) :
    Lab F (.fix a b) V.ex := by
  intro γ x
  obtain ⟨C, hC⟩ := cover γ
  exact fix_on hW hE hI hL rl rk wf exit body hC.toFeedback x _ (hC.entry x)

theorem fix_pointwise (hW : NomSepAlg.W1 A W) (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a)
    (rl : Rigid A (I.lab l)) (rk : Rigid A (I.lab k)) (wf : WellFounded r)
    (exit : Lab F a H) (body : Lab (LTyR.prod H.wk (V.lower r hr)) b.wkG V)
    {γ : I.env Γ} {C : Set (T.parts.ty B)} (cover : Feedback V r γ C) (x : I.lab k)
    (entry : ∀ q ∈ V.ex.at γ x, ∃ n ∈ C, q ∈ V.at (γ, n) x) :
    Pointwise (F.at γ) (supp γ ∪ supp x) ((CTm.fix a b).den γ x) (V.ex.at γ x) := by
  intro q hq
  obtain ⟨n, hn, hv⟩ := entry q hq
  obtain ⟨t, ht⟩ := fix_on hW hE hI hL rl rk wf exit body cover x _ (fun _ => ⟨n, hn, Set.Subset.rfl⟩)
  exact ⟨t, ht q hv⟩

end SSA.Pool.VariantLoop.Proofs
