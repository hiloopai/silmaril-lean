module

public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLeRFrame.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitPred.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/EffR.lean
   Revision 4b7f6b5085ac930ff26a10957c82338f8e0799eb. See docs/ssa/ssa-v2/krishnaswami-run-effects.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

section Defs

variable (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))

/-- Every fitting observer sees behavior below the same return or below bottom. -/
def RoR (D : Finset 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) : Prop :=
  (∃ e : X, LeRet M sem D c (Tree.ret e) p) ∨ LeRet M sem D c ⊥ p

/-- A deterministic base tree bounds the thread at a finite enlargement of the reservation. -/
def DetR (D : Finset 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) : Prop :=
  ∃ (s : Finset 𝔸) (c₀ : Tree S.R X), Supports (↑(D ∪ s) : Set 𝔸) c₀ ∧ M.Det c₀ {p.1} ∧
    LeRet M sem (D ∪ s) c (Tree.thrF c₀) p

/-- Compare joint deadlock against bottom using only the fifth observation. -/
def NbR (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D : Finset 𝔸)
    (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) : Prop :=
  ShowsStuckS M sem Sp D c ⊥ p

/-- Select the predicate promised by the given tag. -/
def UnitR (π : Pred) (D : Finset 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) :
    Prop :=
  match π with
  | .ro => RoR M sem D c p
  | .det => DetR M sem D c p
  | .nb => NbR M sem (fun _ => ∅) D c p

end Defs

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D D' : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

section Stuck

variable {E : Env 𝔸 W Fml X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem not_stuckAt_bot {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {p : Part 𝔸 W Fml}
    {o : Option Fml} {q q' : E.Q} :
    ¬ StuckAt M sem E D (Cfg.one T t (⊥ : Tree (thrSigF 𝔸 Fml S).R X) p o) q q' := by
  rintro ⟨D', σ', hr, -, hdead⟩
  exact hdead.1 ⟨t, p, reach_keeps_bot (t := t) (p := p) hr (FMap.val_single_self _ _)⟩

end Stuck

end Pool

end SSA
