module

public import Silmaril.SSA.Krishnaswami.Seg.NamesLaws.Thms
public import Silmaril.SSA.Krishnaswami.Seg.Elgot.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/NamesMonad.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Segments with names: the complete Elgot monad of the families (model 5.8; (G1), (G2))

* `NSupp.nbind_param`: sequencing keeps the supports, the second map with a parameter.
* `NSeg δ X`: the carrier: the families over the positions with a finite support, uniform in the
  position, whose ends with no move keep the dead end of the position.  Its doc comment has the
  two counterexamples to associativity that the conditions exclude.
* `nseg 𝔸 δ : ElgotMonad 𝔸`: the families are a complete Elgot monad; the admissible Kleisli maps
  are those with a finite support.

The segments are the elements of `nseg 𝔸 δ` that are unchanged by waiting on each side
(`SSA/Seg/NamesWait.lean`).
-/

@[expose] public section

universe a u p l

namespace SSA.Seg

open Nom

variable {𝔸 : Type a} [DecidableEq 𝔸] [Infinite 𝔸]
  {P : Type p} [Nominal 𝔸 P] {L : Type l} [Nominal 𝔸 L]

/-- The nominal set with one element. -/
inductive Pt : Type u
  | pt

instance instNominalPt : Nominal 𝔸 Pt.{u} := Nominal.discrete 𝔸 Pt

theorem supp_pt (x : Pt.{u}) : supp (𝔸 := 𝔸) x = ∅ :=
  Finset.subset_empty.1 (supp_subset (t := ∅) fun _ _ => rfl)

/-! ## Sequencing with a parameter -/

section Param

variable {X : Type*} [Nominal 𝔸 X] {Y : Type*} [Nominal 𝔸 Y] {Z : Type*} [Nominal 𝔸 Z]

/-- A Kleisli map with a parameter, at one value of the parameter. -/
theorem NSupp.param {t : Finset 𝔸} {g : X → Y → P → NObs 𝔸 P L Z}
    (hg : NSupp t fun (q : X × Y) p => g q.1 q.2 p) (x : X) : NSupp (t ∪ supp x) (g x) :=
  hg.comp (t := fun y => (x, y)) fun π hπ y => by
    show (π • x, π • y) = (x, π • y)
    rw [smul_eq_of_fixes_supp hπ]

/-- A Kleisli map at one argument, as an element. -/
theorem NSupp.at {s : Finset 𝔸} {f : X → P → NObs 𝔸 P L Y} (hf : NSupp s f) (x : X) :
    NSupp (s ∪ supp x) fun (_ : Pt.{0}) p => f x p :=
  hf.comp (t := fun _ : Pt.{0} => x) (s' := supp x) fun _ hπ _ => smul_eq_of_fixes_supp hπ

end Param

/-! ## The carrier -/

variable (δ : DeadAt 𝔸 P L)

/-- The conditions on a family over the positions: it has a finite support, uniform in the
position, and its ends with no move keep the dead end of the position. -/
structure InSeg {X : Type u} [Nominal 𝔸 X] (m : P → NObs 𝔸 P L X) : Prop where
  /-- a finite set `s`: a permutation that fixes `s` commutes with `m`, and what `m` shows from
  `p` has its names in `s` and `p` -/
  supp : ∃ s : Finset 𝔸, NSupp s fun (_ : Pt.{0}) p => m p
  /-- an end with no move is at a position with the dead end of `p` -/
  kept : ∀ p mk o, (mk, o) ∈ (m p).ex → mk.moved = false → labOf δ o = Res.mk ∅ (δ.dv p)

/-- The families over the positions: at a position an `Obs` whose ends are classes
`νB. (x, p')` and whose dead ends are classes `νB. d`, with `InSeg`.

Two conditions here are needed for associativity of sequencing.

*The uniform support* (`NSupp.supp_ex`: what is shown from `p` has its names in the support and
`p`).  Without it: let `A` show the one end `ν{a}. a`, let `f` forget its argument and return
`()`, and let `g ()` show every name `b` as an end; `g` commutes with every permutation.  In
`(A >>= f) >>= g` the end of `A >>= f` is `()`, with no name bound, so the ends are the names `b`.
In `A >>= (f >>= g)` the ends of `g ()` are under the binder of a representative `ν{a'}. a'`:
they are the names `b ≠ a'` and the class `ν{a'}. a'`, a bound name, which the first side does
not show.

*The dead ends are classes.*  Let the states covered be a set of states `q'`, not of classes.  A
state covered after a name `b` was made mentions `b`.  In `(s >>= f) >>= g` the representative of
the end of `s` avoids the names of `f` only, in `s >>= (f >>= g)` it avoids those of `g` too; so
the state `q'(b)` with `b` a name of `g` is covered on one side and not on the other.  As a class
`ν{b}. q'(b)` it is the same on both sides. -/
def NSeg (X : Type u) [Nominal 𝔸 X] : Type (max a u p l) :=
  {m : P → NObs 𝔸 P L X // InSeg δ m}

theorem inSeg_bot {X : Type u} [Nominal 𝔸 X] :
    InSeg δ fun _ : P => (⟨∅, ∅, False⟩ : NObs 𝔸 P L X) where
  supp := ⟨∅, ⟨fun _ _ _ _ _ _ h => False.elim h, fun _ _ _ _ _ h => False.elim h,
    fun _ _ _ _ h => False.elim h, fun _ _ _ _ h => False.elim h, fun _ _ _ h => False.elim h⟩⟩
  kept _ _ _ h := False.elim h

namespace NSeg

variable {δ} {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-- The admissible Kleisli maps: those with a finite support. -/
def Adm (f : X → NSeg δ Y) : Prop :=
  ∃ s : Finset 𝔸, NSupp s fun x p => (f x).1 p

/-- The unit. -/
def ret (x : X) : NSeg δ X :=
  ⟨nret x, ⟨_, nsupp_nret.at x⟩, fun p mk o h _ => by
    obtain ⟨-, rfl⟩ := Obs.mem_ret_ex.1 h
    rfl⟩

open Classical in
/-- A family as an element of the carrier: itself, if it has the conditions. -/
noncomputable def fs (m : P → NObs 𝔸 P L X) : NSeg δ X :=
  if h : InSeg δ m then ⟨m, h⟩ else ⟨fun _ => ⟨∅, ∅, False⟩, inSeg_bot δ⟩

/-- Sequencing. -/
noncomputable def bind (m : NSeg δ X) (f : X → NSeg δ Y) : NSeg δ Y :=
  fs (nbind m.1 fun x p => (f x).1 p)

/-- Iteration. -/
noncomputable def dagger (f : X → NSeg δ (Y ⊕ X)) (x : X) : NSeg δ Y :=
  fs (ndagger δ (fun x p => (f x).1 p) x)

end NSeg

end SSA.Seg
