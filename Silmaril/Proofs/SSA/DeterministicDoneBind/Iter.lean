module

public import Silmaril.SSA.DeterministicDoneBind.Bind.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidLoop.Thms
public import Silmaril.SSA.DeterministicThrough.Base.Thms

/-! Independent proof for Neel Krishnaswami's *ssa-v2*,
`notes/concurrent/invariant-safety.md` §7.14 (H7)
at `eeb02c8ddbaf9f1044e4d16e05d08fde39321044`.
See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Pool.DoneBind.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F Y Z : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A Y] [Nominal A Z]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Env A W F Y} [MulAction (FinPerm A) E.Q]
  {d : Z → Tree (thrSigF A F S).R Y} {G D K : Finset A}

variable {T : Tbl A W F} {t : A} {o : Option F} {q : E.Q}
  {p r : Part A W F} {c : Tree (thrSigF A F S).R Z} {z : Z}
  {Mid : Finset A → Set (Z × Part A W F)} {Post : Finset A → Set (Y × Part A W F)}

omit [∀ k, Nominal A (S.Arg k)] [Nominal A Y] [MulAction (FinPerm A) E.Q] in
theorem no_bottom_end :
    ¬ ∃ σ q', Ends M sem E G (Cfg.one T t (⊥ : Tree (thrSigF A F S).R Y) p o) q σ q' := by
  rintro ⟨σ, q', empty, L, run⟩
  have out := reach_keeps_bot run (FMap.val_single_self t (⊥, p))
  have missing : σ.pool.val t = none := FMap.val_eq_none (by simp [empty])
  cases missing.symm.trans out

variable {b : Z → Tree (thrSigF A F S).R (Y ⊕ Z)}
  {J : Finset A → Set (Z × Part A W F)} {sd : Finset A} {a : Z}
  (hW : NomSepAlg.W1 A W) (hP : ∀ a, M.PersAct a) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))
  (body : FunSupports (↑sd : Set A) b)
  (valid : ∀ K a r, sd ⊆ K → Supports (↑K : Set A) (Tree.ret a : Tree (thrSigF A F S).R Z) →
    (a, r) ∈ J K → ValidRuns M sem (fun L => sumPost Set.univ (J L)) (fun _ => ∅) K (b a) r)
  (through : ∀ K a r, sd ⊆ K → Supports (↑K : Set A) (Tree.ret a : Tree (thrSigF A F S).R Z) →
    (a, r) ∈ J K → DetThruDone M sem K (b a) r)

include hW hP hE hI hsem body valid through

-- Only the end witness is cut off. Replay and the clean solo path concern the full loop.
theorem of_cut_end (n : ℕ) (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R Z)) (hm : (a, p) ∈ J D)
    (sub : D ⊆ G) (st : Start E G T t p o q) (fit : Fits sem (Cfg.one T t (Tree.dagger b a) p o) (E.part q))
    (he : ∃ σ q', Ends M sem E G (Cfg.one T t (Tree.cutOff b (fun _ => ⊥) n a) p o) q σ q') :
    ShowsReturn M sem E G q T t o (Tree.dagger b a) p := by
  have grow : ∀ D K : Finset A, D ⊆ K → (Set.univ : Set (Y × Part A W F)) ⊆ Set.univ :=
    fun _ _ _ => Set.Subset.refl _
  induction n generalizing D G a p with
  | zero =>
    have eq : Tree.cutOff b (fun _ => ⊥) 0 a = ⊥ := Tree.ret_bind _ _
    rw [eq] at he
    exact (no_bottom_end he).elim
  | succ n ih =>
    have fin := ValidRuns.cutOff hW hP hE hI hsem grow body valid (n + 1) hsd ha hm
    have full := ValidRuns.dagger hW hP hE hI hsem grow body valid hsd ha hm
    rw [Tree.cutOff_succ] at he fin
    rw [Tree.dagger_fix] at fit full ⊢
    have hbot : FunSupports (↑sd : Set A) (fun _ : Z => (⊥ : Tree (thrSigF A F S).R Y)) :=
      fun π _ _ => Tree.smul_bot π
    have hd := (funSupports_elim_ret (funSupports_cutOff body hbot n)).mono (Finset.coe_subset.mpr hsd)
    have hd' := (funSupports_elim_ret body.dagger).mono (Finset.coe_subset.mpr hsd)
    have v := valid D a p hsd ha hm
    have h := through D a p hsd ha hm
    have fitFin : Fits sem (Cfg.one T t (Tree.bind (b a)
        (Sum.elim Tree.ret (Tree.cutOff b (fun _ => ⊥) n))) p o) (E.part q) := fits_one_iff.mp fit
    obtain ⟨K, z, r, done⟩ := prefix_exists hW hP hE hI hsem (hd.mono (Finset.coe_subset.mpr sub))
      h sub st (fin.valid hW sub st (stopOk_empty o) fitFin).sound he
    obtain ⟨_, _, _, _, _, shFin, _⟩ := advance hW hP hE hI hsem hd v h fin sub st fitFin done
    obtain ⟨hm', hz, st', fit', path, sh, frozen⟩ := advance hW hP hE hI hsem hd' v h full sub st fit done
    apply prepend path sh frozen
    have he' := shows_end shFin he
    cases z with
    | inl y =>
      have hy : Supports (↑K : Set A) y := fun π hp => Sum.inl.inj (hz π hp)
      exact shows_return (DetThruDone.ret hW hE hsem hI hy) (Finset.Subset.refl _) st' fit' he'
    | inr j =>
      have hj : Supports (↑K : Set A) j := fun π hp => Sum.inr.inj (hz π hp)
      exact ih (hsd.trans (sub.trans (reach_names done.reach))) (Tree.supports_ret_iff.mpr hj)
        hm' (Finset.Subset.refl _) st' fit' he'

theorem dagger (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R Z)) (hm : (a, p) ∈ J D) :
    DetThruDone M sem D (Tree.dagger b a) p := by
  have hv := ValidRuns.dagger hW hP hE hI hsem (fun _ _ _ => Set.Subset.refl _) body valid hsd ha hm
  apply of_shows_return hW hE hsem hv.sup
  rintro E _ G q t T o sub st fit ⟨σ, q', empty, L, path⟩
  obtain ⟨n, τ, hr, eq⟩ := cut_reach_one (fun _ => ⊥) path
  rw [eq empty] at hr
  exact of_cut_end hW hP hE hI hsem body valid through n hsd ha hm sub st fit ⟨σ, q', empty, L, hr⟩

end SSA.Pool.DoneBind.Proofs
