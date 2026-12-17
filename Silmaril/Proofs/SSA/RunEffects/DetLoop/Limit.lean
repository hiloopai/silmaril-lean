module

public import Silmaril.SSA.RunEffects.DetLoop.Defs
public import Silmaril.SSA.RunEffects.DetLoop.Exit
public import Silmaril.SSA.RunEffects.DetLoop.Prefix
public import Silmaril.SSA.KrishnaswamiErasure.Thread.PoolLeRLoop.Thms
public import Silmaril.Proofs.SSA.RunEffects.DetLoop.Replay

/-!
Independent loop closure for **Neel Krishnaswami**'s SC run order.
An exiting bound is already sufficient. Otherwise a program that
releases the base part provides a common bound, even for infinite runs.
-/

public section

namespace SSA.RunEffects.DetLoop.Proofs

universe u

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {A F W X Y : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {p : Part A W F} {E : Pool.Env A W F Y}
  {T : Tbl A W F} {t : A} {o : Option F} {q : E.Q}
  {c : X → Tree (thrSigF A F S).R (Y ⊕ X)} {x : X}

open Pool.PoolTraces.History

variable [∀ k, Nominal A (S.Arg k)] [Nominal A Y] {b r : Tree S.R Y}

theorem nonexit_le (hw : NomSepAlg.W1 A W) (hp : Machine.Acts M.PersAct b)
    (h0 : ∀ a w, M.step a w ≠ some ∅)
    (hb : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D b.thrF p)
    (hr : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D r.thrF p)
    (nf : ¬ M.Faults b p.1) (ne : ∀ B y h, ¬ M.Exits b p.1 B y h)
    (release : Releases M sem D p r) : LeRet M sem D b.thrF r.thrF p := by
  refine ⟨hb, hr, showsLeS_iff.mpr ?_, ?_⟩
  · intro E _ K q t T o sub st _ fit
    have kn := st.known (hr.sup.mono sub)
    have fit' := fits_one_iff (c' := r.thrF) |>.mp fit
    exact replay hw kn fit' (release E K T t o q sub kn fit').reach
      (fun _ _ path => base_word hw hp (st.known (hb.sup.mono sub)) nf ne path)
  · intro E _ K q t T o sub st stop fit q' stuck
    exact (nbR_iff.mp (NbR.thrF hw h0 hb) E K q t T o sub st stop fit q' stuck).elim

theorem below_release (hw : NomSepAlg.W1 A W) (hp : Machine.Acts M.PersAct b)
    (valid : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c x) p)
    (cuts : ∀ n, LeRet M sem D (Tree.cutOff c (fun _ => ⊥) n x) b.thrF p)
    (nf : ¬ M.Faults b p.1) (ne : ∀ B y h, ¬ M.Exits b p.1 B y h)
    (release : Releases M sem D p b) : LeRet M sem D (Tree.dagger c x) b.thrF p := by
  have hb := (cuts 0).valid'
  refine ⟨valid, hb, showsLeS_iff.mpr ?_, ?_⟩
  · intro E _ K q t T o sub st stop fit
    have kn := st.known (hb.sup.mono sub)
    have fit' := fits_one_iff (c' := b.thrF) |>.mp fit
    apply replay hw kn fit' (release E K T t o q sub kn fit').reach
    rintro w ⟨L, σ, q'⟩ path
    obtain ⟨n, τ, pre, eq⟩ := cut_word (fun _ => ⊥) path
    have incl := (shows_iff.mp (cuts n).shows E K q t T o sub st stop (fits_one_iff.mp fit)).1
    obtain ⟨_, _, path'⟩ := incl.covers w L τ q' pre
    refine ⟨?_, (base_word hw hp kn nf ne path').2⟩
    intro done
    have empty : τ.pool.dom = ∅ := by rw [eq done]; exact done
    obtain ⟨_, hr⟩ := incl.ends w L τ q' pre empty
    exact (base_word hw hp kn nf ne hr).1 empty
  · intro E _ K q t T o sub st stop fit q' stuck
    obtain ⟨n, hn⟩ := stuck_cut (fun _ => ⊥) stuck
    exact (cuts n).stuck E K q t T o sub st stop (fits_one_iff.mp fit) q' hn

theorem of_cutoffs (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (he : M.Equivariant)
    (h0 : ∀ a w, M.step a w ≠ some ∅)
    (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))
    (vr : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D r.thrF p)
    (det : M.Det r {p.1}) (ne : ∀ B y h, ¬ M.Exits r p.1 B y h) (release : Releases M sem D p r)
    (valid : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c x) p)
    (vc : ∀ n, ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.cutOff c (fun _ => ⊥) n x) p)
    (dc : ∀ n, Pool.DetR M sem D (Tree.cutOff c (fun _ => ⊥) n x) p) :
    Pool.DetR M sem D (Tree.dagger c x) p := by
  classical
  have pers (b : Tree S.R Y) : Machine.Acts M.PersAct b :=
    (Machine.acts_true b).mono (fun a _ => hm a)
  choose s b sup hd le using dc
  have one n := hd n _ rfl _ _ (join_emp p.1)
  by_cases hex : ∃ n B y h, M.Exits (b n) p.1 B y h
  · obtain ⟨n, _, _, _, ex⟩ := hex
    exact ⟨s n, b n, sup n, hd n, below_of_exit hw (pers _) (valid.mono Finset.subset_union_left)
      (le n) (one n) ex⟩
  · have cuts : ∀ n, LeRet M sem D (Tree.cutOff c (fun _ => ⊥) n x) r.thrF p := by
      intro n
      have sub : D ⊆ D ∪ s n := Finset.subset_union_left
      have no : ∀ B y h, ¬ M.Exits (b n) p.1 B y h := fun B y h ex => hex ⟨n, B, y, h, ex⟩
      have rel := nonexit_le hw (pers _) h0 (le n).valid' (vr.mono sub) (one n).1 no
        (fun E _ K T t o q h => release E K T t o q (sub.trans h))
      exact LeR.forget hw he hs (vc n) vr ((le n).trans rel)
    have nf := (det _ rfl _ _ (join_emp p.1)).1
    have upper := below_release hw (pers r) valid cuts nf ne release
    exact ⟨∅, r, (Refinement.DeterministicPools.supports_base vr.sup).mono Finset.subset_union_left,
      det, upper.mono Finset.subset_union_left⟩

end SSA.RunEffects.DetLoop.Proofs
