module

public import Silmaril.SSA.LocalDivergence.Standard.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Standard.Live
import Silmaril.Proofs.SSA.LocalDivergence.Standard.Syntax
import Silmaril.SSA.Krishnaswami.Std.EqTEqEff.Thms
import Silmaril.SSA.Krishnaswami.Par.ActsLoop.Thms
import Silmaril.SSA.Krishnaswami.Tree.DaggerLaws.Thms

/-!
# Divergence at a standard label

The invariant construction adapts Neel Krishnaswami's
`lean/SSA/Thread/PoolUnifEq.lean`, as in `PoolTraces.Comparison.Labels`.
See NOTICES/KrishnaswamiSSA and docs/ssa/guides/ssa-pool-comparison.md.
The proof with finite choices and no retention hypothesis is new.
-/

namespace SSA.LocalDivergence.Standard.Proofs
open Nom Pool Ref SSA.Std
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {Γ : Ctx sig}
  {l k m m' : sig.LTy} {L : LTyR (thr A).parts Γ l} {K : LTyR (thr A).parts Γ k}
  {M : LTyR (thr A).parts Γ m} {M' : LTyR (thr A).parts Γ m'}
  {s : CTm (thr A) Γ l (.lab k)} {h : CTm (thr A) Γ m' (.lab m)}
  {t : CTm (thr A) Γ (.prod k m) (.lab m)} {t' : CTm (thr A) Γ (.prod k m') (.lab m')}
  {γ : (model A).env Γ} {e : (model A).lab m} {p : LPart A (Heap A) (Fml A)}
  {D : Finset A} {i : A} {T : Tbl A (Heap A) (Fml A)} {o : Option (Fml A)}

public theorem valid {s : CTm (thr A) Γ l (.lab k)}
    (hs : CDer (specs A) (eff A) (ax A) (.lab .part L s K)) : CValidLab L s K :=
  (CDer.valid_std equivariant noInvent Heap.w1 w2 localAct specs_valid (teqEq A)
    sat_teqEq_inner keepsEff_teqEq hs).1

private theorem invariant (ht : CValidLab (.prod K M) t M) (b : Obs)
    (hD : supp γ ⊆ D) (he : Supports (↑D : Set A) (Tree.ret e : (thr A).Tr ((model A).lab m)))
    {r : Part A (Heap A) (Fml A)} (hr : (e, r) ∈ Machine.namesPost (postD M γ b) D) :
    (model A).Mt.SafeD (thr A).sem
      (fun D => sumPost Set.univ (Machine.namesPost (postD M γ b) D)) (fun _ => ∅)
      D (t.den γ e) r := by
  obtain ⟨⟨O, hO⟩, hrD⟩ := hr
  have hs := (ht γ e (r, b.set O) hO D
    (Finset.union_subset hD (supp_of_supports_ret he)) hrD).names equivariant Heap.w1 hD hrD
  refine hs.conseq ?_ (fun _ => Set.Subset.rfl)
  rintro D' ⟨x | y, u⟩ ⟨⟨O', hu⟩, huD⟩
  · exact trivial
  · rw [Obs.set_set] at hu
    exact ⟨⟨O', hu⟩, huD⟩

variable {τ : (model A).lab m → (model A).lab m'}

private theorem unif (ht : CValidLab (.prod K M) t M) (ht' : CValidLab (.prod K M') t' M')
    (hh : CValidLab M' h M) (b : Obs) (hτ : ∀ x, h.den γ x = Tree.ret (τ x))
    (hτs : FunSupports (↑(supp (𝔸 := A) γ) : Set A) τ) :
    UnifHyp (model A).Mt (thr A).sem (Machine.namesPost (postD M γ b))
      (Machine.namesPost (postD M' γ b)) (supp γ) (t.den γ) (t'.den γ) τ where
  hW := Heap.w1
  hM := Model.mt_persAct localAct Heap.w1
  hE := Model.mt_equivariant equivariant
  hI := Model.mt_noInvent noInvent Heap.w1
  hsem := (thr A).sem_smul
  hJ := monotone_namesPost _
  hJ' := monotone_namesPost _
  hcs := t.funSupports_den γ
  hcs' := t'.funSupports_den γ
  hτs := hτs
  hc := fun _ _ _ h1 h2 h3 => invariant ht b h1 h2 h3
  hc' := fun _ _ _ h1 h2 h3 => invariant ht' b h1 h2 h3
  hτJ := by
    rintro _ x r ⟨⟨O, hO⟩, hr⟩
    have hs := hh γ x (r, b.set O) hO (supp r ∪ (supp γ ∪ supp x))
      Finset.subset_union_right Finset.subset_union_left
    unfold SafeAt at hs
    rw [hτ] at hs
    have hm := hs.unfold.ret _ rfl
    rw [postD_set] at hm
    exact ⟨hm, hr⟩

private theorem projection (hτ : ∀ x, h.den γ x = Tree.ret (τ x)) :
    (CTm.pair (.fst .stoup) (h.ssubst (.snd .stoup)) :
      CTm (thr A) Γ (.prod k m') (.lab (.prod k m))).den γ = Tree.rmap τ := by
  funext x
  cases x with
  | inl _ => rfl
  | inr y =>
    show (h.ssubst (.snd .stoup)).den γ y = _
    rw [CTm.den_ssubst_lab, hτ, Tree.ret_bind]
    rfl

private theorem dagger_iff
    (ht : CValidLab (.prod K M) t M) (ht' : CValidLab (.prod K M') t' M')
    (hh : CValidLab M' h M) (hτ : ∀ x, h.den γ x = Tree.ret (τ x))
    (hτs : FunSupports (↑(supp (𝔸 := A) γ) : Set A) τ)
    (he : CEqLab (poolEq A) (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M)
    (ft : FiniteGhosts t) (ft' : FiniteGhosts t')
    (hp : p ∈ M.at γ e) (hD : supp γ ∪ supp e ⊆ D)
    {E : Pool.Env A (Heap A) (Fml A) ((model A).lab k)} [MulAction (FinPerm A) E.Q] {q q' : E.Q}
    (hs : Start E D T i p.1 o q)
    (hf : Fits (thr A).sem (Cfg.one T i (Tree.dagger (t.den γ) e) p.1 o) (E.part q)) :
    DivAt (model A).Mt (thr A).sem E D (Cfg.one T i (Tree.dagger (t.den γ) e) p.1 o) q q' ↔
    DivAt (model A).Mt (thr A).sem E D (Cfg.one T i (Tree.dagger (t'.den γ) (τ e)) p.1 o) q q' := by
  have H := unif ht ht' hh p.2 hτ hτs
  have hround : ∀ D' x r, supp γ ⊆ D' →
      Supports (↑D' : Set A) (Tree.ret x : (thr A).Tr ((model A).lab m)) →
      (x, r) ∈ Machine.namesPost (postD M γ p.2) D' →
      Pool.Equiv (model A).Mt (thr A).sem D' (Tree.bind (t.den γ x) (Tree.rmap τ)) (t'.den γ (τ x)) r := by
    rintro D' x r hγ hx ⟨⟨O, hO⟩, hr⟩
    have hx' := he γ x (r, p.2.set O) hO D' (Finset.union_subset hγ (supp_of_supports_ret hx)) hr
    rw [CTm.den_ssubst_lab, CTm.den_ssubst_lab, hτ, Tree.ret_bind, projection hτ] at hx'
    exact hx'.2.2
  have hd := Finset.subset_union_left.trans hD
  have hx : Supports (↑D : Set A) (Tree.ret e : (thr A).Tr ((model A).lab m)) :=
    supports_ret_of (Finset.subset_union_right.trans hD)
  obtain ⟨O, hO⟩ := p.2.exists_set
  have hj : (e, p.1) ∈ Machine.namesPost (postD M γ p.2) D := ⟨⟨O, by rw [hO]; exact hp⟩, hs.part⟩
  constructor
  · exact transfer H (fun D' x r h1 h2 h3 => (hround D' x r h1 h2 h3).1)
      (Machine.Acts.dagger (label ft γ) e) (fun a => Machine.Acts.dagger (label ft' γ) (τ a))
      hd hx hj hs hf
  · have hb := Pool.Le.unif' H (fun D' x r h1 h2 h3 => (hround D' x r h1 h2 h3).2) hd hx hj
    exact hb.shows.divAt E D q i T o (Finset.Subset.refl _) hs
      (by cases o <;> simp [StopOk]) (fits_one_iff.mp hf) q'

/-- Run the exit continuation on the left and leave feedback untouched. -/
private def after (s : CTm (thr A) Γ l (.lab k)) (m : sig.LTy) :
    CTm (thr A) Γ (.prod l m) (.lab (.prod k m)) :=
  .pair (.slet (.fst .stoup) s) (.snd .stoup)

private theorem after_valid (hs : CValidLab L s K) (M : LTyR (thr A).parts Γ m) :
    CValidLab (.prod L M) (after s m) (.prod K M) :=
  .pair (.slet equivariant Heap.w1 (CValidLab.stoup _).fst hs) (CValidLab.stoup _).snd

private theorem fix_eq :
    (CTm.fix s t).den γ e = Tree.dagger ((CTm.slet (after s m) t).den γ) e := by
  have hf : (after s m).den γ = Sum.elim (fun y => Tree.bind (s.den γ y) fun z => Tree.ret (Sum.inl z))
      (fun x => Tree.ret (Sum.inr x)) := by
    funext x
    cases x <;> rfl
  change Tree.bind (Tree.dagger (t.den γ) e) (s.den γ) =
    Tree.dagger (fun x => Tree.bind (t.den γ x) ((after s m).den γ)) e
  rw [hf, Tree.dagger_bind]

private theorem commute (x : (model A).lab (.prod k m)) :
    Tree.bind ((after s m).den γ x) (Tree.rmap τ) =
      Tree.bind (Tree.rmap τ x) ((after s m').den γ) := by
  cases x with
  | inl x =>
    change Tree.bind (Tree.bind (s.den γ x) _) _ = Tree.bind (Tree.ret _) _
    rw [Tree.bind_assoc, Tree.ret_bind]
    congr 1
    funext y
    exact Tree.ret_bind _ _
  | inr x =>
    change Tree.bind (Tree.ret _) _ = Tree.bind (Tree.ret _) _
    rw [Tree.ret_bind, Tree.ret_bind]
    rfl

private theorem after_round (hs : CValidLab L s K) (hp : h.Pure)
    (he : CEqLab (poolEq A) (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M) :
    CEqLab (poolEq A) (.prod L M')
      ((CTm.slet (after s m) t).ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup))))
      (h.ssubst (.slet (after s m') t')) M := by
  intro γ x r hr D hD hrD
  obtain ⟨τ, hτ, _⟩ := hp.exists_map γ
  have hx := ((CEqLab.refl equivariant Heap.w1 (after_valid hs M')).slet he) γ x r hr D hD hrD
  change RelAt _ _ _ _ (Tree.bind _ _) (Tree.bind _ _) _ at hx
  rw [CTm.den_ssubst_lab, CTm.den_ssubst_lab, projection hτ, hτ, Tree.ret_bind] at hx ⊢
  change RelAt _ _ _ _ (Tree.bind (Tree.bind _ _) _) (Tree.bind _ _) _
  rw [Tree.bind_assoc] at hx ⊢
  rw [show (fun y => Tree.bind ((after s m).den γ y) (Tree.rmap τ)) =
    (fun y => Tree.bind (Tree.rmap τ y) ((after s m').den γ)) from funext commute]
  exact hx

variable {E : Pool.Env A (Heap A) (Fml A) ((model A).lab l)} [MulAction (FinPerm A) E.Q]
  {q q' : E.Q}

public theorem fix_divAt (hp : h.Pure)
    (hs : CValidLab L s K) (ht : CValidLab (.prod K M) t M)
    (ht' : CValidLab (.prod K M') t' M') (hh : CValidLab M' h M)
    (he : CEqLab (poolEq A) (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M)
    (fs : FiniteGhosts s) (ft : FiniteGhosts t) (ft' : FiniteGhosts t')
    (hm : p ∈ M.at γ e) (hD : supp γ ∪ supp e ⊆ D) (ha : Start E D T i p.1 o q)
    (hf : Fits (thr A).sem (Cfg.one T i ((CTm.fix s t).den γ e) p.1 o) (E.part q)) :
    DivAt (model A).Mt (thr A).sem E D (Cfg.one T i ((CTm.fix s t).den γ e) p.1 o) q q' ↔
    DivAt (model A).Mt (thr A).sem E D (Cfg.one T i ((h.ssubst (.fix s t')).den γ e) p.1 o) q q' := by
  obtain ⟨τ, hτ, hτs⟩ := hp.exists_map γ
  rw [CTm.den_ssubst_lab, hτ, Tree.ret_bind, fix_eq, fix_eq]
  rw [fix_eq] at hf
  exact dagger_iff (.slet equivariant Heap.w1 (after_valid hs M) ht)
    (.slet equivariant Heap.w1 (after_valid hs M') ht') hh hτ hτs (after_round hs hp he)
    ⟨⟨⟨trivial, fs⟩, trivial⟩, ft⟩ ⟨⟨⟨trivial, fs⟩, trivial⟩, ft'⟩ hm hD ha hf

end SSA.LocalDivergence.Standard.Proofs
