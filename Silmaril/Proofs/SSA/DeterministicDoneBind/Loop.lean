module

public import Silmaril.SSA.DeterministicDoneBind.Localize.Thms
public import Silmaril.SSA.DeterministicDoneBind.Depth.Thms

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
  {G D : Finset A}

variable {T : Tbl A W F} {t : A} {o : Option F} {q : E.Q}
  {p : Part A W F} {Post : Finset A → Set (Y × Part A W F)}

variable {b : Z → Tree (thrSigF A F S).R (Y ⊕ Z)}
  {J : Finset A → Set (Z × Part A W F)} {D₀ : Finset A} {a : Z}
  (hW : NomSepAlg.W1 A W) (hP : ∀ a, M.PersAct a) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))
  (valid : ∀ K a r, D₀ ⊆ K → (a, r) ∈ J K →
    ValidRuns M sem (fun L => sumPost Set.univ (J L)) (fun _ => ∅) K (b a) r)
  (through : ∀ K a r, D₀ ⊆ K → (a, r) ∈ J K → DetThruDone M sem K (b a) r)

include hW valid

-- A silent round can reestablish the invariant at G even if the original
-- entry was known only at D. No monotonicity of J is used.
private theorem silent_post {a' : Z} (path : Tree.Silent b a a')
    (sub₀ : D₀ ⊆ D) (hm : (a, p) ∈ J D) (sub : D ⊆ G) (st : Start E G T t p o q)
    (fit : Fits sem (Cfg.one T t (Tree.dagger b a) p o) (E.part q)) :
    ∃ L, D₀ ⊆ L ∧ L ⊆ G ∧ (a', p) ∈ J L := by
  induction path generalizing D with
  | refl => exact ⟨D, sub₀, sub, hm⟩
  | @step i j _ eq _ ih =>
    have v := valid D i p sub₀ hm
    rw [eq] at v
    let H := Env.quiet A W F (Y ⊕ Z)
    have k : Start H G T t p o (E.part q) :=
      ⟨Env.quiet_named G, st.id, st.tbl, st.part, st.tok,
        supports_iff_supp.mpr (st.env.supp_part (Finset.Subset.refl _) st.state)⟩
    obtain ⟨g, hg⟩ := fit
    have h : FitsAt sem (Cfg.one T t (Tree.ret (Sum.inr j : Y ⊕ Z) : Tree (thrSigF A F S).R _) p o)
        (H.part (E.part q)) g := fitsAt_one_cast hg
    have after := (v.valid hW sub k (stopOk_empty o) ⟨g, h⟩).ret_out h (FMap.val_single_self _ _)
    have names := (k.known (v.sup.mono (Finset.coe_subset.mpr sub))).supp_whole h
    rw [Finset.union_empty, Finset.union_eq_left.mpr names] at after
    exact ih (sub₀.trans sub) after.2 (Finset.Subset.refl _) ⟨g, fitsAt_one_cast hg⟩

include hP hE hI hsem through

theorem of_depth_end (n : ℕ) (sub₀ : D₀ ⊆ D) (hm : (a, p) ∈ J D)
    (sub : D ⊆ G) (st : Start E G T t p o q)
    (full : Sound M sem E (G, Cfg.one T t (Tree.dagger b a) p o, q))
    (fixed : Sound M sem E.noMv (G, Cfg.one T t (Tree.dagger b a) p o, q))
    (he : ∃ σ q', Ends M sem E G (Cfg.one T t (takeActions n (Tree.dagger b a)) p o) q σ q') :
    ShowsReturn M sem E G q T t o (Tree.dagger b a) p := by
  induction n generalizing D G a p with
  | zero => exact (no_bottom_end he).elim
  | succ n ih =>
    have endFull := end_of_depth he
    have nonbot : Tree.dagger b a ≠ ⊥ := fun e => no_bottom_end (e ▸ endFull)
    obtain ⟨i, silent, active, same⟩ := Tree.dagger_ne_bot nonbot
    obtain ⟨L, subL, LG, mem⟩ := silent_post hW valid silent sub₀ hm sub st full.here.fits
    rw [same] at he full fixed endFull ⊢
    by_cases immediate : ∃ y, b i = Tree.ret (Sum.inl y)
    · obtain ⟨y, eq⟩ := immediate
      have ret : Tree.dagger b i = Tree.ret y := by rw [Tree.dagger_fix, eq, Tree.ret_bind]; rfl
      rw [ret] at full endFull ⊢
      have hy := Tree.supports_ret_iff.mp (full.here.sup _ _ _ (FMap.val_single_self t _))
      exact shows_return (DetThruDone.ret hW hE hsem hI hy) (Finset.Subset.refl _) st full.here.fits endFull
    have nonret : ∀ z, b i ≠ Tree.ret z := by
      rintro (y | j) eq
      · exact immediate ⟨y, eq⟩
      · exact active j eq
    have v := valid L i p subL mem
    have h := through L i p subL mem
    rw [Tree.dagger_fix] at full fixed he ⊢
    have sup := v.sup.mono (Finset.coe_subset.mpr LG)
    obtain ⟨k, hk, eq, agree⟩ := localize sup (full.here.sup _ _ _ (FMap.val_single_self t _))
    rw [← eq] at full fixed he ⊢
    -- The short comparison passes a decreasing end witness to the next
    -- round. The long comparison carries every observation of the loop.
    have hd : FunSupports (↑G : Set A) (fun z => takeActions n (k z)) :=
      fun π hp z => by rw [smul_take, hk π hp]
    have small := end_bounded_tail nonret he
    have hv := sound_bounded_tail hW n sup hk st full
    obtain ⟨K, z, r, done⟩ := prefix_exists hW hP hE hI hsem hd h LG st hv small
    obtain ⟨hm', hz, st', fit', path, sh, frozen⟩ :=
      advance_sound hW hP hE hI hsem hk v h LG st full fixed done
    have fin := prefix_shows hW hP hE hI hsem hd h LG st hv done (fits_one_iff.mp fit')
    have small' := shows_end fin small
    have end' := end_of_depth small'
    -- An ending continuation is never a discarded orbit.
    have keep := (agree z).resolve_right (fun e => no_bottom_end (e ▸ end'))
    apply prepend path sh frozen
    have hs := full.reach path.reach
    have path' : (sys M sem E.noMv).SReach (G, Cfg.one T t (Tree.bind (b i) k) p o, q)
        (K, Cfg.one T t (k z) r o, q) := change_observer path rfl
    have hf := fixed.reach path'.reach
    rw [keep] at hs hf fit' small' end' ⊢
    cases z with
    | inl y =>
      have hy : Supports (↑K : Set A) y := fun π hp => Sum.inl.inj (hz π hp)
      exact shows_return (DetThruDone.ret hW hE hsem hI hy) (Finset.Subset.refl _) st' fit' end'
    | inr j =>
      exact ih ((subL.trans LG).trans (reach_names done.reach)) hm' (Finset.Subset.refl _) st' hs hf small'

theorem loop (hm : (a, p) ∈ J D₀)
    (bound : ValidRuns M sem Post (fun _ => ∅) D₀ (Tree.dagger b a) p) :
    DetThruDone M sem D₀ (Tree.dagger b a) p := by
  apply of_shows_return hW hE hsem bound.sup
  rintro E _ G q t T o sub st fit ⟨σ, q', endRun⟩
  obtain ⟨n, hn⟩ := finite_depth endRun
  exact of_depth_end hW hP hE hI hsem valid through n (Finset.Subset.refl _) hm sub st
    (bound.valid hW sub st (stopOk_empty o) fit).sound
    (bound.valid hW sub st.noMv (stopOk_empty o) fit).sound ⟨σ, q', hn⟩

end SSA.Pool.DoneBind.Proofs
