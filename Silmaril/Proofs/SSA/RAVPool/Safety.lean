module

public import Silmaril.Proofs.SSA.RAVPool.Simulation

public section

namespace SSA.RAV.OpenPool.Proofs

open Pool Nom SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {W U F X : Type} [NomSepAlg A W] [NomSepAlg A U] [Nominal A F] [Nominal A X]
  {M : Machine A S W}
  {H : Over M U} {sem : F → Set (Part A W F)} {E : Pool.Env A W F X} {x y : State S E U}

omit [Nominal A X] in
theorem parts (hv : Valid H E x) {J : Finset (Slot A)} {z : Part A W F}
    (hj : BigJoin (x.1.2.1.part (E.part x.1.2.2)) J z) :
    ∃ p, BigJoin (partAt E x) J p ∧ H.eraseP p = z := by
  induction hj with
  | empty => exact ⟨_, .empty, H.eraseP_emp⟩
  | @insert i _ _ _ hi _ hj ih =>
    obtain ⟨q, hq, he⟩ := ih
    have ei : H.eraseP (partAt E x i) = x.1.2.1.part (E.part x.1.2.2) i :=
      Prod.ext (hv i).erase rfl
    rw [← ei, ← he] at hj
    obtain ⟨p, hp, ep⟩ := H.join_of_eraseP hj
    exact ⟨p, .insert hi hq hp, ep⟩

variable [MulAction (FinPerm A) E.Q]

theorem preserved (hx : Calibrated H sem E x) (hr : (system H sem E).Reach x y) :
    Calibrated H sem E y := by
  induction hr with
  | refl => exact hx
  | tail _ h ih =>
    rcases h with hs | ⟨_, hm⟩
    · have h := stepErase hs
      exact ⟨hs.2.2, EStep.goodRev h ih.good, ih.known.step H.sc_w1 h⟩
    · have h := moveErase hm
      exact ⟨hm.2.2, EMove.goodRev h ih.good, ih.known.move h⟩

theorem baseSafe (hx : Calibrated H sem E x) {t : A} {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF A F S).R ⟨.inl k, v⟩ → Tree (thrSigF A F S).R X} {p : Part A W F} {m : U}
    (ht : x.1.2.1.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hj : BigJoin (fun i => (x.2 i).1) x.1.2.1.slots m) :
    H.MR.step ⟨k, (v, (x.2 (.thr t)).2)⟩ m ≠ none := by
  obtain ⟨_, _, hm⟩ := hj.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht))
  have h := hx.valid (.thr t)
  apply H.act_safe _ _ h.cur hm
  rw [h.erase, footprint, Cfg.part_thr_of ht]
  exact ((hx.good.safe _ _ _ ht).unfold.base k v κ rfl _ _ (join_emp _)).1

end SSA.RAV.OpenPool.Proofs
