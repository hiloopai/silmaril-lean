module

public import Silmaril.Proofs.SSA.RunEffects.DetLoop.Words

/-!
Independent replay for Neel Krishnaswami's SC runs. At each observer
move we use only the last transition of the matching finite history.
The table agrees by construction, and the replay knows a subset of
the original names. This preserves each mark on an infinite run.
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

variable [∀ k, Nominal A (S.Arg k)] [Nominal A Y] [MulAction (FinPerm A) E.Q]
  {d : Tree (thrSigF A F S).R Y} {b : Tree S.R Y}

theorem replay (hw : NomSepAlg.W1 A W)
    (known : Known E D (Cfg.one T t b.thrF p o) q)
    (fit : Fits sem (Cfg.one T t b.thrF p o) (E.part q))
    (release : (sys M sem E).Reach (D, Cfg.one T t b.thrF p o, q) (D, hole S Y T t p o, q))
    (words : ∀ w v, Along M sem E w (D, Cfg.one T t d p o, q) v →
      v.2.1.pool.dom ≠ ∅ ∧ LastMove S sem T t p o w) :
    PoolLe M sem E D (Cfg.one T t d p o) (Cfg.one T t b.thrF p o) q := by
  let U := sys M sem E
  let start := (D, Cfg.one T t d p o, q)
  let empty := (D, hole S Y T t p o, q)
  let R := fun (u v : Finset A × Cfg A S W F Y × E.Q) =>
    ∃ w, Along M sem E w start u ∧ v.2.1 = hole S Y (table T w) t p o ∧
      v.1 ⊆ u.1 ∧ v.2.2 = u.2.2 ∧ Fits sem v.2.1 (E.part v.2.2) ∧ Known E v.1 v.2.1 v.2.2
  have init : R start empty := ⟨[], .refl _, rfl, subset_rfl, rfl,
    (Refinement.DeterministicPools.reached_base fit release).1, Known.reach hw release known⟩
  have move : ∀ u v m u', R u v → U.move u m u' → ∃ v', U.move v m v' ∧ R u' v' := by
    rintro _ ⟨K, τ, r⟩ m _ ⟨w, pre, eq, sub, er, ⟨z', fit⟩, kn⟩ mv
    cases mv with
    | @mk L σ σ' s s' B N l z f ev act f' fresh =>
      dsimp only at er eq sub
      subst r τ
      let e : Event E := ⟨s, B, l, m, s'⟩
      have path := pre.move e (.mk f ⟨ev, rfl⟩ act f' fresh)
      obtain ⟨act', fit'⟩ := (words _ _ path).2 w e rfl
      have hz := kn.supp_whole fit
      have fresh' : Disjoint B (K ∪ supp z'.1) :=
        fresh.mono_right ((Finset.union_subset subset_rfl hz).trans (sub.trans Finset.subset_union_left))
      have mv' : U.move (K, hole S Y (table T w) t p o, s) m
          (K ∪ N ∪ supp z'.1, hole S Y (table T (w ++ [e])) t p o, s') :=
        .mk fit ev act' fit' fresh'
      exact ⟨_, mv', _, path, rfl,
        (Finset.union_subset (Finset.union_subset_union sub subset_rfl)
          (hz.trans (sub.trans Finset.subset_union_left))).trans Finset.subset_union_left,
        rfl, fit', Known.move kn mv'⟩
  have tr : ∀ u v u', R u v → U.tr u u' → ∃ v', U.Reach v v' ∧ R u' v' := by
    rintro u v u' rel (st | ⟨m, mv⟩)
    · obtain ⟨w, pre, eq, sub, er, fit, kn⟩ := rel
      have path := pre.step st
      cases st
      exact ⟨v, .refl _, w, path, eq,
        (sub.trans Finset.subset_union_left).trans Finset.subset_union_left, er, fit, kn⟩
    · obtain ⟨v', mv', rel'⟩ := move _ _ _ _ rel mv
      exact ⟨v', .move mv', rel'⟩
  have cover : ∀ r, Covers M sem E D (Cfg.one T t d p o) q r →
      DivAt M sem E D (Cfg.one T t b.thrF p o) q r := by
    rintro r ⟨K, σ, path⟩
    obtain ⟨⟨L, τ, s⟩, hr, w, _, eq, _, er, _⟩ := Sys.reach_of tr init path
    dsimp only at eq er
    subst τ s
    exact ⟨L, _, release.trans hr, ⟨U.bot, ⟨t, _, FMap.val_single_self ..⟩, fun _ h => .inl h⟩⟩
  constructor
  · rintro σ r ⟨endRun, K, hr⟩
    obtain ⟨w, path⟩ := reach_iff.mp hr
    exact ((words w _ path).1 endRun).elim
  · intro r h
    obtain ⟨K, σ, hr, _⟩ := cover r h
    exact ⟨K, σ, hr⟩
  · rintro r ⟨K, σ, hr, _⟩
    exact cover r ⟨K, σ, hr⟩
  · intro h
    apply Sys.Inf.of_reach release
    refine Sys.inf_of (fun _ _ _ => Sys.reach_of tr) ?_ init h
    intro u v u' rel mv
    obtain ⟨v', mv', rel'⟩ := move _ _ _ _ rel mv
    exact ⟨v, v', .refl _, mv', rel'⟩

end SSA.RunEffects.DetLoop.Proofs
