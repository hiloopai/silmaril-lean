module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolRoCut.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.Ends.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiDet.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiNb.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Gen.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/UnitPred.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# The predicates of a unit, read on what the pool shows (notes/concurrent/hiding.md 1.5, (c1), (d))

The unit of a tree `c` at a part `p` is the pool that `c` makes when it runs as one thread with `p`.
A predicate of the unit is read on what that pool shows, and not on the first segment of `c`.  So a
thread that the unit forks and joins, a lock that it makes and destroys, are not seen.

* `RoU`: `c ≃ ret x` at `p` for one `x`, or `c ≃ ⊥` at `p`.
* `NbU`: beside every environment that the pool fits, if a run comes to a state of the environment
  then some run ends there, with no thread, or diverges there.  The clause on names is not here.
* `DetU`: `c ≃ c₀` at `p`, for a tree `c₀` of the model, with no thread node, that the names known
  support and that has `Ψ_det` at the state of the part.
* `EquivS.roU_iff`, `EquivS.nbU_iff`, `EquivS.detU_iff`: **`≃` keeps each** (hiding.md (d)).  For
  `NbU` what the two pools show is enough (`NbU.of_shows`).
* `RoU.of_roSeg`: **a tree whose first segment is read-only has `RoU`** (hiding.md (c1), `ro`).
* `DetU.of_ends`: **a tree whose first segment has `Ψ_det` and only exits has `DetU`** ((c1),
  `det`).
  The tree `c₀` is the first segment, `Tree.exits`.
* `nbU_ret`, `nbU_bot`, `RoU.nbU`: `ret x` and `⊥` have `NbU`, so a unit with `RoU` has `NbU`.
* `UnitP π`: the three, by the predicate.  `EquivS.unitP_iff`.
* `PiSafe.ends_exits`: each end of the first segment of a `π`-safe tree that does not stop, for
  generators of which no thread generator but `stop` has `π`, is an exit.
* `RoU.of_piSafe`, `DetU.of_piSafe`: **(c1) for `ro` and `det`**, from `π`-safety with the
  predicates `Ψ_ro` and `Ψ_det`
  of the machine.

Not here: `NbU` of a tree that is `nb`-safe and has a thread node.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

/-! ## The first segment of a tree whose ends are exits -/

namespace Tree

variable {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} {Fml : Type u} {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Fml] [Nominal 𝔸 X]

/-- An end of a first segment, as a tree of the model: an exit is its result, and a thread node is
`⊥`. -/
noncomputable def unEnd (e : Tree.End 𝔸 Fml S X) : Tree S.R X :=
  Sum.elim Tree.ret (fun _ => ⊥) e

/-- The first segment of `c`, with its exits as results: a tree of the model.  It is `c` when no
end of the first segment is a thread node. -/
noncomputable def exits (c : Tree (thrSigF 𝔸 Fml S).R X) : Tree S.R X :=
  Tree.bind (Tree.cut c) unEnd

end Tree

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

/-! ## The predicates -/

section Defs

variable (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
  (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D : Finset 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X)
  (p : Part 𝔸 W Fml)

/-- **`ro` of the unit**: the pool of `c` shows what the pool of one `ret x` shows, or what the pool
of `⊥` shows. -/
def RoU : Prop :=
  (∃ x : X, EquivSRev M sem Sp D c (Tree.ret x) p) ∨ EquivSRev M sem Sp D c ⊥ p

/-- **`nb` of the unit**: beside every environment with names that the pool fits, if some run comes
to the state `q'` of the environment (`A`), then some run ends there with no thread (`E`), or some
run comes there and then goes on for ever with no move of the environment, or has a thread at `⊥`
(`D`).  A run that is stuck is not seen, if another run to the same state ends or diverges. -/
def NbU : Prop :=
  ∀ (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D₁ : Finset 𝔸) (q : E.Q) (t : 𝔸)
    (T : Tbl 𝔸 W Fml) (o : Option Fml), D ⊆ D₁ → Start E D₁ T t p o q → StopOk sem Sp o →
    Fits sem (Cfg.one T t c p o) (E.part q) → ∀ q',
      Covers M sem E D₁ (Cfg.one T t c p o) q q' →
        (∃ σ', Ends M sem E D₁ (Cfg.one T t c p o) q σ' q') ∨
          DivAt M sem E D₁ (Cfg.one T t c p o) q q'

/-- **`det` of the unit**: the pool of `c` shows what the pool of a tree `c₀` of the model shows:
`c₀` has no thread node, the names known support it, and it has `Ψ_det` at the state of the
part. -/
def DetU : Prop :=
  ∃ c₀ : Tree S.R X, Supports (↑D : Set 𝔸) c₀ ∧ M.psiDet X D c₀ p.1 ∧
    EquivSRev M sem Sp D c (Tree.thrF c₀) p

end Defs

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-! ## The three, by the predicate -/

section ByPred

variable (M sem Sp) in
/-- The predicate `π` of the unit of `c` at `p`. -/
def UnitP (π : Pred) (D : Finset 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) : Prop :=
  match π with
  | .ro => RoU M sem Sp D c p
  | .det => DetU M sem Sp D c p
  | .nb => NbU M sem Sp D c p

end ByPred

end Pool

end SSA
