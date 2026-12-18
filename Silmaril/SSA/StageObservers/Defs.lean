module

public import Silmaril.SSA.StageForward.Defs

/-! Restrictions of the observer and scheduler for Neel Krishnaswami's
SC pools. See `docs/ssa/ssa-v2/comparisons/stage-observers.md`. -/

@[expose] public section

universe u

namespace SSA.Pool.StageObservers
open Nom SepAlg
open scoped Pointwise ProdAlg
open StageForward (Full)

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} {t : 𝔸} {s : Full S E}

/-- No observer move removes a pending result from the pool. -/
def Noncollecting (E : Env 𝔸 W Fml Y) : Prop :=
  ∀ x B N i y p tk m x', ¬ E.move x B N (.cont i y p tk) m x'

/-- In the waiting set, a non-collection move stays in the set and is unmarked.
This is just the `other` field of `StageDemand.WaitsForResult`. -/
def Waits (E : Env 𝔸 W Fml Y) (U : Set E.Q) : Prop :=
  ∀ q B N l b q', q ∈ U → E.move q B N l b q' →
    (∀ t y p tk, l ≠ .cont t y p tk) → q' ∈ U ∧ b = false

/-- Remove only result collection. States, parts and all other moves are unchanged. -/
abbrev withoutCollection (E : Env 𝔸 W Fml Y) : Env 𝔸 W Fml Y :=
  { E with move := fun q B N l b q' => E.move q B N l b q' ∧ ∀ i y p tk, l ≠ .cont i y p tk }

/-- A pool step witnessed by a scheduled thread other than `t`. -/
inductive PeerStep (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Env 𝔸 W Fml Y) (t : 𝔸) : Full S E → Full S E → Prop where
  | mk {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Y} {q : E.Q} {i : 𝔸} {B N : Finset 𝔸}
      {z : Part 𝔸 W Fml} :
      i ≠ t → FitsAt sem σ (E.part q) z → Step M sem σ (E.part q) i B N σ' →
      Disjoint B (D ∪ supp z.1) → PeerStep M sem E t (D, σ, q) (D ∪ N ∪ supp z.1, σ', q)

/-- Leave all observer moves available, including marked interactions with the table. -/
def peers (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Env 𝔸 W Fml Y) (t : 𝔸) : Sys (Full S E) :=
  { sys M sem E with step := PeerStep M sem E t }

/-- From no reachable state can infinitely many marks be obtained with only
peers scheduled. Use this with `Inf s` to exclude vacuous activity. -/
def NeedsPrincipal (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Env 𝔸 W Fml Y) (t : 𝔸) (s : Full S E) : Prop :=
  ∀ v, (sys M sem E).Reach s v → ¬ (peers M sem E t).Inf v

/-- Some finite number of rounds allows infinitely many marks even with
all further feedback replaced by bottom. The observer is unchanged. -/
def MarksAtCutoff {A : Type u} (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Env 𝔸 W Fml Y) (K : Finset 𝔸) (T : Tbl 𝔸 W Fml) (t : 𝔸)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (a : A) (p : Part 𝔸 W Fml) (tk : Option Fml) (q : E.Q) : Prop :=
  ∃ n, Infs M sem E K (Cfg.one T t (Tree.cutOff c (fun _ => ⊥) n a) p tk) q

end SSA.Pool.StageObservers
