module

import Silmaril.SSA.KrishnaswamiUnifPrefix.Thread.PoolUnifPrefix.Thms
import Silmaril.SSA.RoundDisclosure.Gate.Thms

/-! Clients of Neel Krishnaswami’s amended S2 at dc3d3179.
The hidden-table example is Silmaril’s independent RoundDisclosure test.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/krishnaswami-unif-prefix.md`. -/

universe u

namespace SSA.SC.Pool.UnifPrefixTests
open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section Round

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg A W] {F : Type u} [Nominal A F] {sem : F → Set (Part A W F)}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] {M : Machine A S W}
  {X Y Z : Type u} [Nominal A Y] [Nominal A Z]
  {c : X → Tree (thrSigF A F S).R (Y ⊕ X)} {b : Z → Tree (thrSigF A F S).R (Y ⊕ Z)}
  {τ : X → Z} {x : X} {p : Part A W F} {D₀ D D₁ sd s₀ : Finset A}
  {E : SSA.Pool.Env A W F (Y ⊕ Z)} [MulAction (FinPerm A) E.Q] {q q₁ : E.Q}
  {T : Tbl A W F} {t : A} {o : Option F} {σ₁ : Cfg A S W F (Y ⊕ Z)}

/-- One prefix suffices for all protected sets, both real contacts and arbitrary probe lists.
The hypotheses use just the remapped round at x. -/
theorem exclude_after_prefix (hW : NomSepAlg.W1 A W) (hI : M.NoInvent) (hM : ∀ a, M.PersAct a)
    (hb : FunSupports (↑sd : Set A) b)
    (square : EquivRet M sem D₀ ((c x).bind (Tree.rmap τ)) (b (τ x)) p)
    (sub : D₀ ⊆ D) (start : Start E D T t p o q) (stop : StopOk sem (fun _ => ∅) o)
    (fit : Fits sem (Cfg.one T t ((c x).bind (Tree.rmap τ)) p o) (E.part q))
    (id : t ∈ s₀) (table : Supports (↑s₀ : Set A) T) (tok : ∀ R, o = some R → supp R ⊆ s₀)
    (reach : (sys M sem E).Reach (D, Cfg.one T t ((c x).bind (Tree.rmap τ)) p o, q) (D₁, σ₁, q₁)) :
    ∃ h, Script.Gen E q h q₁ ∧ ∀ U : Finset A, U ⊆ D →
      Disjoint U (sd ∪ supp (τ x) ∪ supp p ∪ s₀) →
      (∀ a ∈ U, ∀ r ∈ h.recs, a ∈ r.lbl.names → a ∈ r.lbl.given) →
      (∀ B N l acc z q₂ σ₂, FitsAt sem σ₁ (E.part q₁) z → E.move q₁ B N l acc q₂ →
        Move sem σ₁ (E.part q₁) l σ₂ (E.part q₂) → Fits sem σ₂ (E.part q₂) →
        Disjoint B (D₁ ∪ supp z.1) → Disjoint l.given U) ∧
      (∀ (ps : List (SRec A W F (Y ⊕ Z))) r D₂ σ₂,
        let dst : SHist A W F (Y ⊕ Z) := ⟨h.init, h.recs ++ ps ++ [r]⟩
        let H := {k : SHist A W F (Y ⊕ Z) | k.Pre dst}
        Script.Ok D H → (sys M sem (Env.script D H)).Reach (D₁, σ₁, h) (D₂, σ₂, dst) →
        (∀ a ∈ U, ∀ r' ∈ ps, a ∈ r'.lbl.names → a ∈ r'.lbl.given) → Disjoint r.lbl.given U) := by
  obtain ⟨h, gen, next, probes⟩ :=
    EquivRet.round_given_named hW hI hM hb square sub start stop fit id table tok reach
  refine ⟨h, gen, ?_⟩
  intro U reserved outside prior
  constructor
  · intro B N l acc z q₂ σ₂ before mv actual after fresh
    refine Finset.disjoint_left.mpr fun a gave ha => ?_
    rcases next B N l acc z q₂ σ₂ before mv actual after fresh a gave (reserved ha) with
      inside | ⟨r, mem, named, withheld⟩
    · exact Finset.disjoint_left.mp outside ha inside
    · exact withheld (prior a ha r mem named)
  · intro ps r D₂ σ₂ dst H ok run previous
    refine Finset.disjoint_left.mpr fun a gave ha => ?_
    rcases probes ps r D₂ σ₂ ok run a gave (reserved ha) with inside | ⟨e, mem, named, withheld⟩
    · exact Finset.disjoint_left.mp outside ha inside
    rcases List.mem_append.mp mem with prefixMem | probeMem
    · exact withheld (prior a ha e prefixMem named)
    · exact withheld (previous a ha e probeMem named)

end Round

open RoundDisclosure.Gate

/-- The forgotten name in the independent counterexample must lie in every choice of s₀.
The only private step before the two outside takes has no such receipt. -/
theorem cached_name {s₀ : Finset ℕ} (cover : Supports (↑s₀ : Set ℕ) (table (.name 4))) :
    4 ∈ s₀ ∧ ¬ (release (.name 4)).took Std.Fml.sem 4 := by
  have job : (table (.name 4)).th.val 1 = some (result, .stopped (payload (.name 4))) :=
    FMap.val_insert_self ..
  have sub := ThrE.supp_of_stopped (Tbl.supports_th cover job).2.2
  rw [payload_names] at sub
  exact ⟨sub (by simp [Val.names]), no_receipt _ _⟩

theorem literal_exclusion_fails : ¬ RoundDisclosure.BeforeResult ℕ :=
  RoundDisclosure.not_beforeResult

end SSA.SC.Pool.UnifPrefixTests
