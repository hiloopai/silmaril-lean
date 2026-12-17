module

import Silmaril.SSA.KrishnaswamiPoolScript.Thms
import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidSeq.Thms
import Silmaril.SSA.RoundSidesCut.Thms

/-! Named applications of Neel Krishnaswami's SC scripts and one-way sides.
The last client also applies Silmaril's independent path theorem. -/

namespace SSA.PoolScriptClient

open Nom Pool SC.Pool
open scoped Pointwise ProdAlg

universe u

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Pool.Env A W F X}
  {D : Finset A} {σ : Cfg A S W F X} {q : E.Q} {v : RoundSides.State S E}

omit [∀ k, Nominal A (S.Arg k)] in
/-- Use exactly the prefixes of the history chosen by the newer replay theorem. -/
theorem replay_prefixes (hkn : ∀ q B N l acc q', E.move q B N l acc q' → B ⊆ N)
    (hr : (sys M sem E).Reach (D, σ, q) v) :
    ∃ h, Script.Gen E q h v.2.2 ∧
      ∀ G, (sys M sem (Pool.Env.script G {k | k.Pre h})).Reach
        (D, σ, ⟨E.part q, []⟩) (v.1, v.2.1, h) := by
  obtain ⟨h, hg, _, run⟩ := SC.Pool.Script.replay hkn .nil hr
  exact ⟨h, hg, fun G => run G _ (fun _ pre => pre)⟩

omit [∀ k, Nominal A (S.Arg k)] in
/-- In the old interface choose the whole generated language in advance. -/
theorem replay_generated (G : Finset A) (hkn : ∀ q B N l acc q', E.move q B N l acc q' → B ⊆ N)
    (hr : (sys M sem E).Reach (D, σ, q) v) :
    ∃ h, Script.Gen E q h v.2.2 ∧ (sys M sem (Pool.Env.script G (Script.hists E q))).Reach
      (D, σ, ⟨E.part q, []⟩) (v.1, v.2.1, h) := by
  obtain ⟨h, hg, _, run⟩ := V289d585a.Pool.Script.replay (G := G) (H := Script.hists E q) hkn .nil hr
  exact ⟨h, hg, run fun _ pre => hg.pre pre⟩

variable [MulAction (FinPerm A) E.Q] {D₀ U : Finset A}
  {Sp : Finset A → Set (Part A W F)} {T : Tbl A W F} {b : A}
  {c c' : Tree (thrSigF A F S).R X} {p : Part A W F} {o : Option F}

/-- The observer discipline upgrades absence in the given names to absence
in the full label of this actual source move. -/
theorem protected_label (hW : NomSepAlg.W1 A W) (hI : M.NoInvent) (hM : ∀ a, M.PersAct a)
    (le : LeR M sem Sp D₀ c c' p) (sub : D₀ ⊆ D) (st : Start E D T b p o q) (stop : StopOk sem Sp o)
    (fit : Fits sem (Cfg.one T b c p o) (E.part q)) (known : U ⊆ D)
    {K : Finset A} (target : Supports (↑K : Set A) (Cfg.one T b c' p o)) (apart : Disjoint K U)
    (obs : ∀ q B N l acc q', E.move q B N l acc q' → ∀ a ∈ l.names, a ∈ U → a ∈ l.given)
    {D' B N : Finset A} {σ' : Cfg A S W F X} {u w : E.Q} {l : MvLbl A W F X} {acc : Bool}
    (hr : (sys M sem E).Reach (D, Cfg.one T b c p o, q) (D', σ, u))
    {z : Part A W F} (before : FitsAt sem σ (E.part u) z) (mv : E.move u B N l acc w)
    (act : Move sem σ (E.part u) l σ' (E.part w)) (after : Fits sem σ' (E.part w))
    (fresh : Disjoint B (D' ∪ supp z.1)) : Disjoint l.names U := by
  have no := le.given_apart hW hI hM sub st stop fit known target apart obs hr before mv act after fresh
  exact Finset.disjoint_left.mpr fun a ha hu => Finset.disjoint_left.mp no (obs _ _ _ _ _ _ mv a ha hu) hu

/-- Both conclusions hold at the same reachable endpoint. Only the
independent conclusion specifies the sets computed from this record. -/
theorem valid_suffix (hW : NomSepAlg.W1 A W) (named : TokNamed sem) (same : TokSame sem)
    {Post : Finset A → Set (X × Part A W F)} (valid : ValidRuns M sem Post Sp D₀ c p)
    (sub : D₀ ⊆ D) (st : Start E D T b p o q) (stop : StopOk sem Sp o)
    (fit : Fits sem (Cfg.one T b c p o) (E.part q))
    {s es} (cut : (sys M sem E).Reach (D, Cfg.one T b c p o, q) s)
    (sel : U ⊆ s.1) (path : RoundSides.Path M sem E s es v) :
    (∃ ids outside, U ⊆ ids ∧ (∀ a ∈ ids, a ∈ U ∨ a ∉ s.1) ∧ SidesOne sem E s.1 ids outside v) ∧
    RoundSides.Maintained sem E s.1 false (RoundSides.track (RoundSides.Sides.start U) es) v := by
  have known := Known.reach hW cut (st.known (valid.sup.mono (Finset.coe_subset.mpr sub)))
  refine ⟨SidesOne.reach_init named same hW known sel (RoundSides.reach_iff.mpr ⟨es, path⟩) ?_,
    RoundSides.Cut.valid_cut hW (RoundSides.named_of_tokens named) same valid sub st stop fit cut sel path⟩
  rintro ⟨K, τ, w⟩ hr a x r hit
  have atEnd := (valid.valid hW sub st stop fit).reach (cut.trans hr)
  rw [atEnd.ret_id hit]
  exact reach_names cut st.id

end SSA.PoolScriptClient
