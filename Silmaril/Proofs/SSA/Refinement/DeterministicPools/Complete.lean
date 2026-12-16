module

public import Silmaril.SSA.Refinement.NoFault.Rigidity.Thms
public import Silmaril.SSA.Krishnaswami.Thread.DetTotal.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridgeRun.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong4.Thms

/-!
# Autonomous completion beside an arbitrary observer

Independent proof for **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §§4.5(ii–iii),
revision `1df3cb17934d33043540b19d20eeca6dc938c1b3`.
Totality on runs permits completion after every finite prefix.
Freeze the observer to compare completed pools before it takes any move.
-/

public section

namespace SSA.Refinement.DeterministicPools.Proofs

universe u

open Nom Pool
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {s D : Finset A} {p : Part A W F} {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]
  {t : A} {q : E.Q} {T : Tbl A W F} {o : Option F}
  {Sp : Finset A → Set (Part A W F)}
  {c : Tree (thrSigF A F S).R X} {b : Tree S.R X}

variable (hW : NomSepAlg.W1 A W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))

abbrev State (S : ActSig.{u}) (E : Pool.Env A W F X) :=
  Finset A × Cfg A S W F X × E.Q

variable {v : State S E}

omit [∀ k, Nominal A (S.Arg k)] in
theorem complete (total : NoFault.RunTotal M sem Set.univ Sp s c p)
    (sub : s ⊆ D) (st : Start E D T t p o q) (stop : StopOk sem Sp o)
    (fit : Fits sem (Cfg.one T t c p o) (E.part q))
    (run : (sys M sem E).Reach (D, Cfg.one T t c p o, q) v) :
    ∃ w, (sys M sem E).SReach v w ∧ w.2.1.pool.dom = ∅ := by
  have avoid : NoFault.Avoids M sem {Observations.dead} Sp s c p := by
    rintro E _ D q t T o sub st stop fit _ rfl q'
    exact (total E D q t T o (Set.mem_univ _) sub st stop fit q').2
  by_contra no
  apply (total E D q t T o (Set.mem_univ _) sub st stop fit v.2.2).1
  refine ⟨_, _, run, (sys M sem E).SReach v, .refl, ?_⟩
  intro w pre
  by_cases bot : w.2.1.AtBot
  · exact .inl bot
  obtain ⟨w', step⟩ := NoFault.avoids_dead_iff.mp avoid E D q t T o sub st stop fit _
    (run.trans pre.reach) (fun e => no ⟨w, pre, e⟩) bot
  exact .inr ⟨w', step, pre.tail step⟩

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] [MulAction (FinPerm A) E.Q] in
private theorem freeze {σ : Cfg A S W F X} (run : (sys M sem E).SReach (D, σ, q) v) :
    (sys M sem (E.halt (fun _ => True))).Reach (D, σ, (q, true))
      (v.1, v.2.1, (v.2.2, true)) := by
  induction run with
  | refl => exact .refl _
  | tail _ hs ih =>
    cases hs with
    | mk hf st fresh => exact ih.trans (.step (.mk hf st fresh))

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] [MulAction (FinPerm A) E.Q] in
private theorem thaw {σ : Cfg A S W F X} {w : State S (E.halt (fun _ => True))}
    (run : (sys M sem (E.halt (fun _ => True))).Reach (D, σ, (q, true)) w) :
    w.2.2.2 = true ∧ (sys M sem E).SReach (D, σ, q) (w.1, w.2.1, w.2.2.1) := by
  induction run with
  | refl => exact ⟨rfl, .refl⟩
  | tail _ tr ih =>
    rcases tr with st | ⟨_, mv⟩
    · cases st with
      | mk hf st fresh => exact ⟨ih.1, ih.2.tail (.mk hf st fresh)⟩
    · cases mv with
      | mk _ offer _ _ _ => exact (Bool.noConfusion (ih.1.symm.trans offer.1))

omit [∀ k, Nominal A (S.Arg k)] in
theorem common_end {d : Tree (thrSigF A F S).R X} (le : ShowsLeS M sem Sp s c d p)
    (total : NoFault.RunTotal M sem Set.univ Sp s c p)
    (sub : s ⊆ D) (st : Start E D T t p o q) (stop : StopOk sem Sp o)
    (fit : Fits sem (Cfg.one T t c p o) (E.part q)) :
    ∃ K K' σ, σ.pool.dom = ∅ ∧
      (sys M sem E).SReach (D, Cfg.one T t c p o, q) (K, σ, q) ∧
      (sys M sem E).SReach (D, Cfg.one T t d p o, q) (K', σ, q) := by
  obtain ⟨⟨K, σ, q'⟩, run, empty⟩ := complete total sub st stop fit (.refl _)
  have eq : q' = q := sreach_env run
  subst q'
  have start : Start (E.halt (fun _ => True)) D T t p o (q, true) :=
    ⟨st.env.halt (fun _ _ _ _ => trivial), st.id, st.tbl, st.part, st.tok,
      fun π fix => Prod.ext (st.state π fix) rfl⟩
  obtain ⟨_, K', upper⟩ := le.ends (E.halt (fun _ => True)) D (q, true) t T o sub start stop fit σ (q, true)
    ⟨empty, K, freeze run⟩
  exact ⟨K, K', σ, empty, run, (thaw upper).2⟩

omit [Infinite A] in
theorem supports_base (hs : Supports (↑s : Set A) (Tree.thrF (𝔸 := A) (Fml := F) b)) :
    Supports (↑s : Set A) b :=
  fun π fix => Tree.thrF_injective ((Tree.smul_thrF π b).symm.trans (hs π fix))

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] [MulAction (FinPerm A) E.Q] in
theorem fits_reach {u : State S E} (run : (sys M sem E).Reach u v) (hf : Fits sem u.2.1 (E.part u.2.2)) :
    Fits sem v.2.1 (E.part v.2.2) := by
  induction run with
  | refl => exact hf
  | tail _ tr ih =>
    rcases tr with st | ⟨_, mv⟩
    · cases st with
      | mk _ step _ => exact step.fits ih
    · cases mv with
      | mk _ _ _ fit _ => exact fit

end SSA.Refinement.DeterministicPools.Proofs
