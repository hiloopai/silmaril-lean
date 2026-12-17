module

public import Silmaril.SSA.RunEffects.Return.Defs
public import Silmaril.SSA.RunEffects.Reservation.Thms
public import Silmaril.SSA.RunEffects.Locks.Thms

public section

namespace SSA.RunEffects.Reserved

universe u

open Nom Pool Refinement
open scoped ProdAlg

variable {A F W X : Type u} [DecidableEq A] [Infinite A] [Nominal A F] {S : ActSig.{u}}
  [NomSepAlg A W] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Sp : Finset A → Set (Part A W F)} {D : Finset A}
  {c d : Tree (thrSigF A F S).R X} {p : Part A W F}

variable {K : Finset A} {x y : X} {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]
  {q : E.Q} {T : Tbl A W F} {t : A} {o : Option F}

namespace Proofs

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] in
theorem admits (st : Start E K T t p o q) (fit : Fits sem (Cfg.one T t c p o) (E.part q)) :
    Admits sem c p := by
  have st' := st.mono (show K ⊆ K ∪ supp (E.part q) from Finset.subset_union_left)
  exact ⟨_, E.part q, t, T, o, ⟨Pool.Env.still_named Finset.subset_union_right,
    st'.id, st'.tbl, st'.part, st'.tok, fun _ _ => rfl⟩, fit⟩

theorem finish (le : LeRet M sem D c (Tree.ret x) p) (sub : D ⊆ K)
    (st : Start E K T t p o q) (fit : Fits sem (Cfg.one T t c p o) (E.part q)) :
    ∃ K', (sys M sem E).SReach (K, Cfg.one T t c p o, q) (K', Cfg.oneRet T t x p o, q) :=
  NoFault.On.finish Observations.dead_laws.2 (RunOrder.of_leR le) le.valid'.sup sub st
    (stopOk_empty o) fit .refl

theorem mem_post {Q : Set (X × Part A W F)} (a : Admits sem c p)
    (le : LeRet M sem D c (Tree.ret x) p) (v : ValidRuns M sem (fun _ => Q) (fun _ => ∅) D c p) :
    (x,p) ∈ Q := by
  obtain ⟨K, g, t, T, o, st, fit⟩ := a
  have hk := st.mono (show K ⊆ D ∪ K from Finset.subset_union_right)
  obtain ⟨_, endRun⟩ := finish le Finset.subset_union_left hk fit
  have z := v.runs (Pool.Env.still X g) _ _ _ _ _ Finset.subset_union_left hk
    (stopOk_empty o) fit _ _ _ endRun.reach
  exact (z.out t x p (FMap.val_single_self ..)).2

theorem no_start (h : ¬ Admits sem c p) (hc : Supports (↑D : Set A) c)
    (hd : Supports (↑D : Set A) d) : LeRet M sem D c d p := by
  refine ⟨⟨hc, ?_⟩, ⟨hd, ?_⟩, showsLeS_iff.mpr ?_, ?_⟩
  · exact fun _ _ _ _ _ _ _ _ st _ fit => (h (admits st fit)).elim
  · exact fun _ _ _ _ _ _ _ _ st _ fit => (h (admits st (fits_one_iff.mp fit))).elim
  · exact fun _ _ _ _ _ _ _ _ st _ fit => (h (admits st fit)).elim
  · exact fun _ _ _ _ _ _ _ _ st _ fit => (h (admits st fit)).elim

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] in
theorem impossible_lock {ℓ : A} {R : F} (empty : sem R = ∅) :
    ¬ Admits sem c (cell W ℓ (LCell.full false R)) := by
  rintro ⟨_, _, t, T, o, _, _, fit⟩
  let k := cell W ℓ (LCell.full false R)
  have ht : (Cfg.one T t c k o).pool.val t = some (c, k) := FMap.val_single_self ..
  obtain ⟨_, _, hp⟩ := Cfg.take_thr fit.prod ht
  obtain ⟨_, free⟩ := free_of_full fit.agree (SepAlg.join_comm (SepAlg.join_emp k)) hp
  have bad := fit.good.free _ _ _ free
  rw [empty] at bad
  exact bad

end Proofs
end SSA.RunEffects.Reserved
