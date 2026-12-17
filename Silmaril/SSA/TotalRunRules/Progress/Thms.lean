module

public import Silmaril.SSA.TotalRunRules.Progress.Defs
public import Silmaril.SSA.KrishnaswamiPoolRunsTot.Thread.PoolTotDiv.Thms
public import Silmaril.SSA.DeterministicThrough.Inductive.Thms
public import Silmaril.SSA.KrishnaswamiPoolRunsRo.Thread.EffRLaws.Thms

/-! Silmaril proofs of Neel Krishnaswami's total-runs.md §6 (P3). -/

public section

namespace SSA.TotalRunRules

open Nom SepAlg Pool
open scoped ProdAlg
universe u
variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X]

variable {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Sp : Finset A → Set (Part A W F)} {D : Finset A}
  {c d : Tree (thrSigF A F S).R X} {p : Part A W F}

/-- Total safety for any contract rules out divergence even when tested at a different stop post. -/
theorem NoDivAt.of_total {lvl Q stops m O}
    (h : M.SafeDTotRev True sem lvl Q stops D c p m O) : NoDivAt M sem Sp D c p :=
  fun _ _ _ q t T o sub _ _ _ q' => h.not_divAt sub T t o q q'

/-- The observer's final state is unchanged by the refinement test. -/
theorem NoDivAt.of_le (h : NoDivAt M sem Sp D d p) (le : LeR M sem Sp D c d p) :
    NoDivAt M sem Sp D c p :=
  fun E _ K q t T o sub st ok fit q' div =>
    h E K q t T o sub st ok ⟨fit.choose, fitsAt_one_cast fit.choose_spec⟩ q'
      (le.shows.divAt E K q t T o sub st ok fit q' div)

omit [∀ k, Nominal A (S.Arg k)] in
/-- For a return-only thread all tokens pass the stop-post test. -/
theorem NoDivAt.quiet (h : NoDivAt M sem (fun _ => ∅) D c p) : Quiet M sem D c p :=
  fun K g t T o sub st fit div =>
    h (Env.quiet A W F X) K g t T o sub st (stopOk_empty o) fit g ⟨_, _, .refl _, div⟩

/-- With a start, a read-only tree that passes the quiet test refines a return. -/
theorem Quiet.ends (nd : Quiet M sem D c p) (ro : RoR M sem D c p)
    (start : HasStart S X sem D p) : ∃ x, LeRet M sem D c (Tree.ret x) p := by
  obtain ⟨K, g, t, T, o, sub, st, fit⟩ := start.quiet
  exact ro.resolve_right fun bot => nd K g t T o sub st (fit c) (bot.div_of_le_bot sub st (fit c))

variable (hw : NomSepAlg.W1 A W) (he : M.Equivariant) (hi : M.NoInvent)
  (hm : ∀ a, M.PersAct a)
  (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))

include hw he hi hm hs

/-- Reverse refinement below an inductively deterministic upper tree. -/
theorem det (h0 : ∀ a w, M.step a w ≠ some ∅) (le : LeRet M sem D c d p)
    (hd : V4b3f8f5b.SC.Pool.DetR M sem D d p) (nd : Quiet M sem D d p) :
    EquivRet M sem D c d p :=
  ⟨le, reverse_of_inductive hw he hs hi hm h0 le hd nd⟩

/-- Drop a read-only prefix even at resources admitting no fitting start.
The continuation may return a different type. -/
theorem discard {Y : Type u} [Nominal A Y] {r : Tree (thrSigF A F S).R Y}
    (ro : RoR M sem D c p) (nd : Quiet M sem D c p)
    (v : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c fun _ => r) p)
    (v' : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D r p) :
    EquivRet M sem D (Tree.bind c fun _ => r) r p := by
  by_cases st : HasStart S Y sem D p
  · exact EquivRet.discard_roR hw hm he hi hs (nd.ends ro st.cast) v v'
  · exact ⟨LeR.of_not_hasStart st v.sup v'.sup, LeR.of_not_hasStart st v'.sup v.sup⟩

end SSA.TotalRunRules
