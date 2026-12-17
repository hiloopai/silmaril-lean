module

public import Silmaril.SSA.DeterministicDoneBind.Anchor.Thms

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

theorem prepend {a b : Tree (thrSigF A F S).R Y}
    (path : (sys M sem E).SReach (G, Cfg.one T t a p o, q) (K, Cfg.one T t b r o, q))
    (sh : ShLeB387 M sem E G (G, Cfg.one T t a p o, q) (K, Cfg.one T t b r o, q))
    (frozen : ShLeB387 M sem E.noMv G (G, Cfg.one T t a p o, q) (K, Cfg.one T t b r o, q))
    (next : ShowsReturn M sem E K q T t o b r) : ShowsReturn M sem E G q T t o a p := by
  obtain ⟨L, y, s, solo, showE, showQ⟩ := next
  have sub := reach_names path.reach
  exact ⟨L, y, s, path.trans solo, sh.trans (showE.mono sub), frozen.trans (showQ.mono sub)⟩

variable (hW : NomSepAlg.W1 A W) (hP : ∀ a, M.PersAct a) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))

include hW hP hE hI hsem

theorem advance_sound (hdG : FunSupports (↑G : Set A) d)
    (valid : ValidRuns M sem Mid (fun _ => ∅) D c p)
    (through : DetThruDone M sem D c p)
    (sub : D ⊆ G) (hk : Start E G T t p o q)
    (hv : Sound M sem E (G, Cfg.one T t (Tree.bind c d) p o, q))
    (hv' : Sound M sem E.noMv (G, Cfg.one T t (Tree.bind c d) p o, q))
    (done : (sys M sem (Env.quiet A W F Z)).SReach (G, Cfg.one T t c p o, E.part q)
      (K, Cfg.oneRet T t z r o, E.part q)) :
    (z, r) ∈ Mid K ∧ Supports (↑K : Set A) z ∧ Start E K T t r o q ∧
    Fits sem (Cfg.one T t (d z) r o) (E.part q) ∧
    (sys M sem E).SReach (G, Cfg.one T t (Tree.bind c d) p o, q) (K, Cfg.one T t (d z) r o, q) ∧
    ShLeB387 M sem E G (G, Cfg.one T t (Tree.bind c d) p o, q) (K, Cfg.one T t (d z) r o, q) ∧
    ShLeB387 M sem E.noMv G (G, Cfg.one T t (Tree.bind c d) p o, q) (K, Cfg.one T t (d z) r o, q) := by
  have st : Start (Env.quiet A W F Z) G T t p o (E.part q) :=
    ⟨Env.quiet_named G, hk.id, hk.tbl, hk.part, hk.tok,
      supports_iff_supp.mpr (hk.env.supp_part (Finset.Subset.refl _) hk.state)⟩
  have fit : Fits sem (Cfg.one T t c p o) (E.part q) := by
    obtain ⟨g, hg⟩ := hv.here.fits
    exact ⟨g, fitsAt_one_cast hg⟩
  have kn := st.known (valid.sup.mono (Finset.coe_subset.mpr sub))
  have out : (Cfg.oneRet T t z r o : Cfg A S W F Z).out.val t = some (z, r) :=
    FMap.val_single_self t (z, r)
  have ok := valid.runs _ G _ t T o sub st (stopOk_empty o) fit _ _ _ done.reach
  obtain ⟨_, hz, hr⟩ := Cfg.supports_out (Known.reach hW done.reach kn).pool out
  have k := hk.mono (reach_names done.reach)
  have path := follow_done (d := d) (E := E) (q := q) hW done kn rfl
  have fits := (hv.reach path.reach).here.fits
  exact ⟨(ok.out _ _ _ out).2, supports_iff_supp.mpr hz, ⟨k.env, k.id, k.tbl, hr, k.tok, k.state⟩,
    fits, path, prefix_shows hW hP hE hI hsem hdG through sub hk hv done fits,
    prefix_shows hW hP hE hI hsem hdG through sub hk.noMv hv' done fits⟩

theorem advance (hd : FunSupports (↑D : Set A) d)
    (valid : ValidRuns M sem Mid (fun _ => ∅) D c p)
    (through : DetThruDone M sem D c p)
    (bound : ValidRuns M sem Post (fun _ => ∅) D (Tree.bind c d) p)
    (sub : D ⊆ G) (hk : Start E G T t p o q) (hf : Fits sem (Cfg.one T t (Tree.bind c d) p o) (E.part q))
    (done : (sys M sem (Env.quiet A W F Z)).SReach (G, Cfg.one T t c p o, E.part q)
      (K, Cfg.oneRet T t z r o, E.part q)) :
    (z, r) ∈ Mid K ∧ Supports (↑K : Set A) z ∧ Start E K T t r o q ∧
    Fits sem (Cfg.one T t (d z) r o) (E.part q) ∧
    (sys M sem E).SReach (G, Cfg.one T t (Tree.bind c d) p o, q) (K, Cfg.one T t (d z) r o, q) ∧
    ShLeB387 M sem E G (G, Cfg.one T t (Tree.bind c d) p o, q) (K, Cfg.one T t (d z) r o, q) ∧
    ShLeB387 M sem E.noMv G (G, Cfg.one T t (Tree.bind c d) p o, q) (K, Cfg.one T t (d z) r o, q) :=
  advance_sound hW hP hE hI hsem (hd.mono (Finset.coe_subset.mpr sub)) valid through sub hk
    (bound.valid hW sub hk (stopOk_empty o) hf).sound
    (bound.valid hW sub hk.noMv (stopOk_empty o) hf).sound done

theorem bind (hd : FunSupports (↑D : Set A) d)
    (valid : ValidRuns M sem Mid (fun _ => ∅) D c p)
    (through : DetThruDone M sem D c p)
    (next : ∀ K z r, D ⊆ K → Supports (↑K : Set A) z → supp r ⊆ K →
      (z, r) ∈ Mid K → DetThruDone M sem K (d z) r)
    (bound : ValidRuns M sem Post (fun _ => ∅) D (Tree.bind c d) p) :
    DetThruDone M sem D (Tree.bind c d) p := by
  apply of_shows_return hW hE hsem bound.sup
  intro E _ G q t T o sub st fit he
  obtain ⟨K, z, r, done⟩ := prefix_exists hW hP hE hI hsem (hd.mono (Finset.coe_subset.mpr sub))
    through sub st (bound.valid hW sub st (stopOk_empty o) fit).sound he
  obtain ⟨hm, hz, st', fit', path, sh, frozen⟩ :=
    advance hW hP hE hI hsem hd valid through bound sub st fit done
  have tail := next K z r (sub.trans (reach_names done.reach)) hz st'.part hm
  exact prepend path sh frozen (shows_return tail (Finset.Subset.refl _) st' fit' (shows_end sh he))

end SSA.Pool.DoneBind.Proofs
