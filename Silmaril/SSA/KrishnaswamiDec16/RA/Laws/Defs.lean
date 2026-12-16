module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Over.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Laws.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# The heap rules and the examples, in the RA machine
(notes/concurrent/ra/proofs.md (RA-Q), (RA-X); logic.md L4, L5, L6)

Statements about the machine of `RA/Act.lean` alone: no scheduler and no typing.

**Code at a view.**  `Code 𝔸 X` is straight-line code with results in `X`, given by what it does at a
view from a memory: whether it faults, and its ends `(B, x, V', m')`: the new names, the result, the
view and the memory.  `Code.act k a` is one action, `Code.ret x` is no step, `Code.bind` runs one
piece after another and `Code.map` changes the result.  A run is from one memory `p · g`: the
environment does nothing between two steps, so this is (RA-Q) for the runs along a frame that
does not change.  A set `D` of names is known: the new names of a step avoid `D`, and after a
result `x` they avoid the names of `x` too, as `Machine.Step` asks of the names of the tree.
`Code.erased` is the set of the ends after `erase`, without the view: the elements `νB. (x, erase m')`.

* `Code.SafeAt c D V p`: from every `p · g` the code does not fault, and each end is `p' · g` at a
  view `V' ≥ V` that is current for `p'`.
* `Code.EqAt c c' D V p`: both are safe at `V` with `p`, and from every `p · g` they have the same
  erased ends.  This is the statement of (RA-Q) for two sides of a rule.
* `safeAt_act`: (RA-A) (1) and (2) as `SafeAt`; `SafeAt.bind`, `SafeAt.map`, `SafeAt.frame`.
* `erased_act`: the erased ends of one action that does not fault are the outcomes of the standard
  action from the erased memory.  `EqAt.std`, `EqAt.erased_ret`: so the erased ends of the left
  side of a rule are outcomes of the standard machine.

**(RA-Q): the heap rules**, each at a view that is current for the part, with what the
precondition of the rule gives.

* `law_read`: `read(l)` and `ret w`, where `l ↦ w` in the erased part.  `read_ends_cur`: the ends are
  the same as they are.
* `law_write_same`: `write(l, w)` and no step, where `l ↦ w` in the erased part.
* `law_write_write`: `write(l, w); write(l, w')` and `write(l, w')`, where the part has `l`.
* `law_alloc_write`: `alloc(w); write(x, w')` and `alloc(w')`, where `D` has the names of `w` and `w'`.
  `alloc_write_names`: without the names of `w'` in `D` it is false.
* `law_alloc_free`: `alloc(w); free(x)` and no step.
* `law_write_free`: `write(l, w); free(l)` and `free(l)`, where the part has `l`.
* `law_commute`: two actions, neither of them `alloc`, on separate parts, in the two orders.
  `law_commute_write_write`: two writes to different cells of the part.
  `law_commute_read`: `read(l)` and any action, `alloc` too, on separate parts; `commute_read_ends`:
  the ends of the two orders are the same as they are.
* `law_commute_alloc`, `law_commute_alloc_right`: `alloc` and any action, `alloc` too, in the two
  orders, where `D` has the names of the value and of the argument.  `law_commute_names`: `commute`
  for all pairs of kinds, where `D` has the names of the two arguments.
  The ends of the two orders are the same elements `νx. _` and not the same representatives.
  From `alloc` first to `alloc` second the new name is kept (`commute_alloc_sub`): the other action
  shows no name that its argument, the view and the memory have not.  From `alloc` second to
  `alloc` first it is changed (`commute_alloc_sub'`, `res_new_cell`): after a `write` or a `free`, `alloc`
  may take a name that only the history that is gone had, and before them it may not.  That name
  is not in the erased memory after the action, so the swap with a new name fixes the rest of
  the erased end.  As they are the ends differ by more than the name: with `alloc` first, the
  message of a `write` has the new name in its view.  For two `alloc`: `commute_alloc_alloc_sub`,
  `res_two_cells`.

The ends of each side as they are, with the timestamps: `read_ends`, `write_ends`, `alloc_ends`,
`free_ends`, `write_write_ends`, `write_free_ends`, `alloc_write_ends`, `alloc_free_ends`.

**(RA-X): the examples** of logic.md L5 and L6.

* `write_not_det`, `write_not_det_example`: a `write` that does not fault has two different
  outcomes, and one outcome after `erase`.  "Deterministic: one outcome", (I7), is false of the
  machine.
* `write_write_sub`, `write_write_strict`, `write_write_example`: the ends of `write(l, w); write(l, w')`
  are ends of `write(l, w')`, and `write(l, w')` has an end that the two writes have not: the one at
  the least timestamp.
* `commute_writes_ne`, `commute_writes_ends`, `commute_writes_example`: two writes to different
  cells, in the two orders, never end in the same memory; they have ends with the same erasure.
* `alloc_write_sub`, `alloc_write_strict`, `alloc_write_example`: `alloc(w')` can make its message at
  the timestamp `1`, and `alloc(w); write(x, w')` makes it at `2` or later.
* `write_free_view`, `alloc_free_view`, `write_same_states`: after `write(l, w); free(l)` and after
  `alloc(w); free(x)` the view is not that of the other side, and the memory is; after `write(l, w)`
  neither is.
* `read_view_example'`: `read_view_example` of `RA/Cur.lean` as an end of `read`, at a view that is
  not current: the view changes.  Under `Cur` it does not: `read_ends_cur`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace RAV

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-! ## Joins, views and memories: what the computations use -/

/-- `a · (b · g)` is `(a · b) · g`. -/
theorem join_unassoc {W : Type} [SepAlg W] {a b g q m : W} (hq : Join b g q) (hm : Join a q m) :
    ∃ p, Join a b p ∧ Join p g m := by
  obtain ⟨p, hp, hm'⟩ := join_assoc (join_comm hq) (join_comm hm)
  exact ⟨p, join_comm hp, join_comm hm'⟩

/-! ## Code at a view -/

/-- Straight-line code with results in `X`, by what it does at a view from a memory, knowing the
names `D`: whether it faults, and its ends: the new names, the result, the view and the memory. -/
structure Code (𝔸 : Type) (X : Type) where
  /-- some run faults -/
  fault : Finset 𝔸 → RA.View 𝔸 → Mem 𝔸 → Prop
  /-- an end of a run -/
  ends : Finset 𝔸 → RA.View 𝔸 → Mem 𝔸 → Finset 𝔸 → X → RA.View 𝔸 → Mem 𝔸 → Prop

namespace Code

variable {X Y : Type}

/-- No step. -/
@[reducible]
def ret (x : X) : Code 𝔸 X where
  fault _ _ _ := False
  ends _ V m B x' V' m' := B = ∅ ∧ x' = x ∧ V' = V ∧ m' = m

/-- One action.  Its new names avoid the names known. -/
@[reducible]
def act (k : (Std.asigD16 𝔸).Kind) (a : (Std.asigD16 𝔸).Arg k) : Code 𝔸 ((Std.asigD16 𝔸).Ret k) where
  fault _ V m := (mach 𝔸).step ⟨k, (a, V)⟩ m = none
  ends D V m B b V' m' := (mach 𝔸).ActStep ⟨k, (a, V)⟩ m B (b, V') m' ∧ Disjoint B D

/-- One piece of code, and then another with its result.  The second knows the names of the
result too. -/
@[reducible]
def bind [Nominal 𝔸 X] (c : Code 𝔸 X) (f : X → Code 𝔸 Y) : Code 𝔸 Y where
  fault D V m := c.fault D V m ∨
    ∃ B x V' m', c.ends D V m B x V' m' ∧ (f x).fault (D ∪ supp (𝔸 := 𝔸) x) V' m'
  ends D V m B y V'' m'' := ∃ B₁ B₂ x V' m', c.ends D V m B₁ x V' m' ∧
    (f x).ends (D ∪ supp (𝔸 := 𝔸) x) V' m' B₂ y V'' m'' ∧ B = B₁ ∪ B₂

/-- The code with another result. -/
@[reducible]
def map (f : X → Y) (c : Code 𝔸 X) : Code 𝔸 Y where
  fault := c.fault
  ends D V m B y V' m' := ∃ x, c.ends D V m B x V' m' ∧ y = f x

/-- The ends after `erase`, without the view: the elements `νB. (x, erase m')`. -/
def erased [Nominal 𝔸 X] (c : Code 𝔸 X) (D : Finset 𝔸) (V : RA.View 𝔸) (m : Mem 𝔸) :
    Set (Res 𝔸 (X × Heap 𝔸)) :=
  {o | ∃ B x V' m', c.ends D V m B x V' m' ∧ o = Res.mk B (x, erase m')}

/-- The code is safe at the view `V` with the part `p`: from every `p · g` it does not fault, and
each end is `p' · g` at a view that is not before `V` and is current for `p'`. -/
def SafeAt (c : Code 𝔸 X) (D : Finset 𝔸) (V : RA.View 𝔸) (p : Mem 𝔸) : Prop :=
  ∀ g m, Join p g m → ¬ c.fault D V m ∧
    ∀ B x V' m', c.ends D V m B x V' m' → ∃ p', Join p' g m' ∧ Cur V' p' ∧ V ≤ V'

/-- (RA-Q) for two pieces of code, at the view `V` with the part `p`: both are safe, and from
every `p · g` they have the same ends after `erase`. -/
structure EqAt [Nominal 𝔸 X] (c c' : Code 𝔸 X) (D : Finset 𝔸) (V : RA.View 𝔸) (p : Mem 𝔸) :
    Prop where
  /-- the left side does not fault, and the view at each end is current for the part -/
  left : c.SafeAt D V p
  /-- the right side does not fault, and the view at each end is current for the part -/
  right : c'.SafeAt D V p
  /-- the two sides have the same erased ends -/
  erased : ∀ g m, Join p g m → c.erased D V m = c'.erased D V m

/-! ### The four heap actions -/

/-- `read(l)` -/
abbrev read (l : 𝔸) : Code 𝔸 (Val 𝔸) := act SEOpD16.read l

/-- `write(l, w)` -/
abbrev write (l : 𝔸) (w : Val 𝔸) : Code 𝔸 PUnit := act SEOpD16.write (l, w)

/-- `alloc(w)` -/
abbrev alloc (w : Val 𝔸) : Code 𝔸 𝔸 := act SEOpD16.alloc w

/-- `free(l)` -/
abbrev free (l : 𝔸) : Code 𝔸 PUnit := act SEOpD16.free l

end Code

open Code

variable {D : Finset 𝔸} {V V' : RA.View 𝔸} {m m' : Mem 𝔸} {B : Finset 𝔸} {l : 𝔸} {h : Hist 𝔸}

/-- The memory with the one entry `(t₀, v, [l ↦ t₀])` at `l`. -/
def cell (l : 𝔸) (t₀ : ℕ) (ht₀ : 0 < t₀) (v : Val 𝔸) : Mem 𝔸 :=
  FMap.single l ⟨Hist.one t₀ ht₀ (v, (RA.View.zero : RA.View 𝔸).set l t₀)⟩

/-- The memory of the example of proofs.md (RA-X): the one entry `(1, v₀, [l ↦ 1, l' ↦ 1])` at `l` and
at `l'`. -/
def cells2 (l l' : 𝔸) (v₀ : Val 𝔸) : Mem 𝔸 :=
  (FMap.single l ⟨Hist.one 1 Nat.one_pos
    (v₀, ((RA.View.zero : RA.View 𝔸).set l 1).set l' 1)⟩).insert l'
      ⟨Hist.one 1 Nat.one_pos (v₀, ((RA.View.zero : RA.View 𝔸).set l 1).set l' 1)⟩

end RAV

end SSA
