module

public import Silmaril.SSA.Krishnaswami.Par.Interleave.Thms
public import Silmaril.SSA.Krishnaswami.Tree.Fs.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Race.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# A thread that outlives its region (lab-assertions-par.md §10)

`spawn` is not a node of a tree either.  A region that spawns a thread returns, with its
result, the tree of the thread as it is when the region ends.

* `FsTree` (`Tree/Fs.lean`): the trees with a finite support.  They are a nominal set, so a tree can return
  one.  `Tree.fs` makes a tree into one (`⊥` if it has no finite support).
* `Sched.race t d`: interleave the thread `t` with the main tree `d`, until `d` ends with a
  result `z`; return `z` and what is left of `t`.
* `PUntil`: a run of the pool of `t` and `d` up to the step at which `d` ends.
* `exitsD_race_iff`: the runs of `race t d` that exit are these.
* `pExits_iff_until`: a run of the pool that exits is one of these, and then a run of what
  is left of `t`, to its end.
* `race_then_iff`: so "the region, and then what it left" has the runs of the pool.
* `PDivUntil`: the pool diverges before `d` ends.  `divD_race_iff`: `race t d` diverges exactly
  then.  `pDiv_iff_until`, `race_then_div_iff`: a pool diverges before `d` ends, or `d` ends and
  what is left of `t` diverges.
* `not_faults_race`: `race t d` does not fault, if no thread of the pool faults before `d` ends.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {U Z : Type u} [Nominal 𝔸 U] [Nominal 𝔸 Z]

/-! ## Steps of a side -/

section SideStep

variable {X Y V : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 V] {f : X → Y → V}
  {k : Tree S.R X → Tree S.R Y → Tree S.R V} {D : Finset 𝔸} {c₁ : Tree S.R X}
  {c₂ : Tree S.R Y} {w w' : W} {B : Finset 𝔸}

omit [Nominal 𝔸 Y] in
theorem Step.side {c₁' : Tree S.R X} (hs : M.Step c₁ w B c₁' w')
    (hsup : Supports (↑D : Set 𝔸) (Tree.side f k c₁ c₂)) (hBD : Disjoint B D) :
    M.Step (Tree.side f k c₁ c₂) w B (k c₁' c₂) w' := by
  obtain ⟨a, κ, O, b, rfl, hstep, hmem, hsub, -, hdis, rfl⟩ := hs
  exact ⟨a, _, O, b, Tree.side_node f k a κ c₂, hstep, hmem, hsub, ⟨D, hsup, hBD⟩, hdis, rfl⟩

end SideStep

namespace Sched

variable (𝒮 : M.Sched)

/-! ## The tree -/

open Classical in
/-- The choice, in the body of `race`. -/
noncomputable def raceN (p : Tree S.R U × Tree S.R Z) :
    Tree S.R ((Z × FsTree 𝔸 S U) ⊕ (Tree S.R U × Tree S.R Z)) :=
  Tree.node 𝒮.ch fun b =>
    if b = 𝒮.l then
      Tree.side (fun (u : U) (z : Z) => Sum.inl (z, Tree.fs 𝔸 (Tree.ret u)))
        (fun t d => Tree.ret (Sum.inr (t, d))) p.1 p.2
    else
      Tree.side (fun (z : Z) (_ : U) => Sum.inl (z, Tree.fs 𝔸 p.1))
        (fun d t => Tree.ret (Sum.inr (t, d))) p.2 p.1

/-- The body of `race`: stop if the main tree has ended; if the thread has ended, the main
tree runs to its end; if not, choose a side. -/
noncomputable def raceBody (p : Tree S.R U × Tree S.R Z) :
    Tree S.R ((Z × FsTree 𝔸 S U) ⊕ (Tree S.R U × Tree S.R Z)) :=
  p.2.elimRet (fun z => Tree.ret (Sum.inl (z, Tree.fs 𝔸 p.1)))
    (p.1.elimRet (fun u => p.2.bind fun z => Tree.ret (Sum.inl (z, Tree.fs 𝔸 (Tree.ret u))))
      (𝒮.raceN p))

/-- Interleave the thread `t` with the main tree `d` until `d` ends; return its result and
what is left of `t`. -/
noncomputable def race (t : Tree S.R U) (d : Tree S.R Z) : Tree S.R (Z × FsTree 𝔸 S U) :=
  Tree.dagger 𝒮.raceBody (t, d)

/-- The scheduler chose the thread. -/
noncomputable def raceL (t : Tree S.R U) (d : Tree S.R Z) : Tree S.R (Z × FsTree 𝔸 S U) :=
  Tree.side (fun (u : U) (z : Z) => (z, Tree.fs 𝔸 (Tree.ret u)))
    (fun (t' : Tree S.R U) (d' : Tree S.R Z) => 𝒮.race t' d') t d

/-- The scheduler chose the main tree. -/
noncomputable def raceR (t : Tree S.R U) (d : Tree S.R Z) : Tree S.R (Z × FsTree 𝔸 S U) :=
  Tree.side (fun (z : Z) (_ : U) => (z, Tree.fs 𝔸 t))
    (fun (d' : Tree S.R Z) (t' : Tree S.R U) => 𝒮.race t' d') d t

end Sched

/-! ## Runs of the pool up to the end of the main tree -/

variable (M) in
/-- A run of the pool of `t` and `d`, up to the step at which `d` ends. -/
inductive PUntil : Finset 𝔸 → Tree S.R U → Tree S.R Z → W → Finset 𝔸 → Tree S.R U → Z → W → Prop
  | done (D : Finset 𝔸) (t : Tree S.R U) (z : Z) (w : W) : PUntil D t (Tree.ret z) w ∅ t z w
  | left {D : Finset 𝔸} {t t₁ t' : Tree S.R U} {d : Tree S.R Z} {w w₁ w' : W} {B B' : Finset 𝔸}
      {z : Z} : M.Step t w B t₁ w₁ → (∀ z, d ≠ Tree.ret z) → Disjoint B D →
      PUntil (D ∪ B) t₁ d w₁ B' t' z w' → PUntil D t d w (B ∪ B') t' z w'
  | right {D : Finset 𝔸} {t t' : Tree S.R U} {d d₁ : Tree S.R Z} {w w₁ w' : W} {B B' : Finset 𝔸}
      {z : Z} : M.Step d w B d₁ w₁ → Disjoint B D →
      PUntil (D ∪ B) t d₁ w₁ B' t' z w' → PUntil D t d w (B ∪ B') t' z w'

variable (M) in
/-- The pool of `t` and `d` diverges before `d` ends: a thread is `⊥`, or the run is
infinite, and `d` is never at a result. -/
def PDivUntil (D : Finset 𝔸) (t : Tree S.R U) (d : Tree S.R Z) (w : W) : Prop :=
  ∃ I : Finset 𝔸 → Tree S.R U → Tree S.R Z → W → Prop, I D t d w ∧
    ∀ D t d w, I D t d w → (∀ z, d ≠ Tree.ret z) ∧ (t = ⊥ ∨ d = ⊥ ∨
      ∃ B t' d' w', M.PStep t d w B t' d' w' ∧ Disjoint B D ∧ I (D ∪ B) t' d' w')

end Machine

end SSA
