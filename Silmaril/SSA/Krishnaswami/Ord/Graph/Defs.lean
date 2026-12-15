module

public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Logic.Relation
public import Mathlib.Order.WellFounded
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Max

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Graph.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Ordinary SSA: block interfaces as a graph, dominance, and the rule dom (ssa.md §3.3, §3.5)

The rule dom of ssa.md §3.3 "mentions `Σ` only, never a block body", and so do the claims of
§3.5.  This file therefore works with what the claims use of the block interfaces `Σ`, the inputs `Γ` and the exits `L`: a `Flow B X Y`, where `B` is the type
of the labels of the blocks, `X` the type of variable names and `Y` the type of label names.

* The nodes are `Option B`: `none` is `main` and `some b` the block labelled `b`.
* `F.use n`, `F.bound n`, `F.jump n` are `Γ'`, "the parameter and `Δ`", and `J` of `Σ(n)`.
* `F.inp` is `Γ` and `F.exit` is `L`.
* Single assignment is the fields `bound_disj`, `inp_disj`, `lab_inj`, `lab_exit`.

`SSA/Ord/Syntax.lean` gives the `Flow` of the interfaces of a typed program.

A dominance tree is given by its parent function `par : B → Option B`; that it is a tree with
root `main` on the nodes `main` and the labels, each once, is `Rooted par`.  The judgement
`Σ | Γ; K ⊢ D` is `Scoped`, with the rule dom as its only constructor, and `Derives` is
`Σ | Γ; L ⊢ D` for a dominance tree `D`.  The description of the scope and the labels at each
instance of dom by `scope_D` and `K'_D` (§3.5) is `derives_iff`, and `IsDer` is that description.

Main results: (D1) is `IsDer.anc_mem_path`, `IsDer.anc_dom`, `IsDer.sanc_sdom` and
`IsDer.use_sdom`; (D2) is `IsDer.domTree`, with `exists_idom`, `exists_domTree` and
`sanc_domTree_iff`.
-/

@[expose] public section

namespace SSA.Ord

/-- A function to `ℕ` has a maximum on a nonempty subset of a finite type. -/
theorem exists_max_nat {α : Type} [Finite α] (s : Set α) (f : α → ℕ) (hs : s.Nonempty) :
    ∃ a ∈ s, ∀ b ∈ s, f b ≤ f a := by
  obtain ⟨a, ha, h⟩ := Finset.exists_max_image (Set.toFinite s).toFinset f (by simpa using hs)
  exact ⟨a, by simpa using ha, fun b hb => h b (by simpa using hb)⟩

/-- What §3.5 uses of the block interfaces `Σ` of a program with inputs `Γ` and exits `L`.

`B` is the type of block labels, `X` of variable names and `Y` of label names.  A node is an
`Option B`, with `none` for `main`. -/
structure Flow (B X Y : Type) where
  /-- `use(n)`: the variables `Γ'` that the interface of `n` assumes. -/
  use : Option B → Set X
  /-- `bound(n)`: the parameter of `n` and the variables `Δ` that `n` binds. -/
  bound : Option B → Set X
  /-- the labels `J` that `n` jumps to -/
  jump : Option B → Set Y
  /-- the inputs `Γ` -/
  inp : Set X
  /-- the exit labels `L` -/
  exit : Set Y
  /-- the label of a block -/
  lab : B → Y
  /-- Single assignment: the variables bound by different blocks are distinct. -/
  bound_disj : ∀ {m n : Option B} {x : X}, x ∈ bound m → x ∈ bound n → m = n
  /-- Single assignment: bound variables are distinct from the variables of `Γ`. -/
  inp_disj : ∀ {n : Option B} {x : X}, x ∈ inp → x ∉ bound n
  /-- Single assignment: the labels of the blocks are distinct from each other. -/
  lab_inj : Function.Injective lab
  /-- Single assignment: the labels of the blocks are distinct from the exit labels. -/
  lab_exit : ∀ b : B, lab b ∉ exit

variable {B X Y : Type}

namespace Flow

variable (F : Flow B X Y)

/-- The control-flow graph: an edge from `j` to the block `i` when the label of `i` is in the `J`
of `j`.  `main` is not a jump target. -/
def edge (j : Option B) (i : B) : Prop := F.lab i ∈ F.jump j

/-! ## Paths, reachability, dominance (§3.5) -/

/-- `F.Path a n l`: a path from `a` to `n` in the control-flow graph, visiting the nodes `l`.
The list has the end of the path at its head and `a` last. -/
inductive Path : Option B → Option B → List (Option B) → Prop
  | nil (a : Option B) : Path a a [a]
  | snoc {a j : Option B} {i : B} {l : List (Option B)} :
      Path a j l → F.edge j i → Path a (some i) (some i :: l)

/-- A block is reachable when there is a path to it from `main`. -/
def Reach (n : Option B) : Prop := ∃ l, F.Path none n l

/-- `p` dominates `n` when `p` is on every path from `main` to `n`. -/
def Dom (p n : Option B) : Prop := ∀ l, F.Path none n l → p ∈ l

/-- `p` strictly dominates `n`. -/
def SDom (p n : Option B) : Prop := F.Dom p n ∧ p ≠ n

variable {F}

theorem Path.eq_cons {a n : Option B} {l : List (Option B)} (h : F.Path a n l) :
    ∃ t, l = n :: t := by
  cases h <;> exact ⟨_, rfl⟩

theorem Path.end_mem {a n : Option B} {l : List (Option B)} (h : F.Path a n l) : n ∈ l := by
  obtain ⟨t, rfl⟩ := h.eq_cons
  simp

theorem Path.start_mem {a n : Option B} {l : List (Option B)} (h : F.Path a n l) : a ∈ l := by
  induction h with
  | nil => simp
  | snoc _ _ ih => exact List.mem_cons_of_mem _ ih

/-! ## Trees, as parent functions (§3.3) -/

section Tree

variable (par : B → Option B)

/-- `Anc par a n`: `a` is an ancestor of `n` in the tree with parent function `par`.  A node
counts as an ancestor of itself. -/
inductive Anc : Option B → Option B → Prop
  | refl (n : Option B) : Anc n n
  | step {a : Option B} {b : B} : Anc a (par b) → Anc a (some b)

/-- `SAnc par a n`: `a` is a strict ancestor of `n`, that is, an ancestor of the parent of `n`. -/
def SAnc (a : Option B) : Option B → Prop
  | none => False
  | some b => Anc par a (par b)

/-- The parent function describes a tree with root `main`: every block is below `main`. -/
def Rooted : Prop := ∀ b : B, Anc par none (some b)

end Tree

/-! ## The rule dom (§3.3) and its description by `scope_D` and `K'_D` (§3.5) -/

section Dom

variable (F) (par : B → Option B)

/-- `Scoped F par n Γ K` is the judgement `Σ | Γ; K ⊢ D`, where `D` is the subtree at `n` of the
tree with parent function `par`.  Its constructor is the rule dom: `Γ' ⊆ Γ`, `J ⊆ K'`, and the
children are checked with the bindings of `n` added to the scope, where `K'` is `K` with the
labels of the children of `n`. -/
inductive Scoped : Option B → Set X → Set Y → Prop
  | dom {n : Option B} {Γ : Set X} {K : Set Y} :
      F.use n ⊆ Γ →
      F.jump n ⊆ K ∪ F.lab '' {c | par c = n} →
      (∀ b : B, par b = n → Scoped (some b) (Γ ∪ F.bound n) (K ∪ F.lab '' {c | par c = n})) →
      Scoped n Γ K

/-- `Σ | Γ; L ⊢ D` for a dominance tree `D`, given by its parent function. -/
def Derives : Prop := Rooted par ∧ F.Scoped par none F.inp F.exit

/-- `scope_D(n)`: `Γ` and the parameters and bindings of the strict ancestors of `n` in `D`. -/
def scope (n : Option B) : Set X := {x | x ∈ F.inp ∨ ∃ a, SAnc par a n ∧ x ∈ F.bound a}

/-- `K'_D(n)`: `L` and the children of the ancestors of `n` in `D`. -/
def labels (n : Option B) : Set Y := {y | y ∈ F.exit ∨ ∃ c, F.lab c = y ∧ Anc par (par c) n}

/-- A dominance derivation, described as in §3.5: `par` is a tree, and at each block the scope
premise `Γ' ⊆ scope_D(ℓ)` and the jump premise `J ⊆ K'_D(ℓ)` hold. -/
structure IsDer : Prop where
  rooted : Rooted par
  scope : ∀ n : Option B, F.use n ⊆ F.scope par n
  jump : ∀ n : Option B, F.jump n ⊆ F.labels par n

variable {F par}

/-! ## (D2) The dominator tree -/

variable (F) in
/-- `p` is an immediate dominator of the block `b`: it strictly dominates `b`, and every strict
dominator of `b` dominates it. -/
def IsIdom (p : Option B) (b : B) : Prop :=
  F.SDom p (some b) ∧ ∀ q, F.SDom q (some b) → F.Dom q p

end Dom

/-! ## A program with some of its blocks removed -/

section Comap

variable {B' : Type}

variable (F) in
/-- The program with only the blocks `B'`, a subset of the blocks of `F` given by an injection
`ι : B' → B`: the interfaces of the remaining blocks are unchanged.  This is `G∖U` of §4.4, for
`ι` with image the blocks not in `U`. -/
def comap (ι : B' → B) (hι : Function.Injective ι) : Flow B' X Y where
  use n := F.use (n.map ι)
  bound n := F.bound (n.map ι)
  jump n := F.jump (n.map ι)
  inp := F.inp
  exit := F.exit
  lab b := F.lab (ι b)
  bound_disj hm hn := Option.map_injective hι (F.bound_disj hm hn)
  inp_disj := F.inp_disj
  lab_inj := F.lab_inj.comp hι
  lab_exit b := F.lab_exit (ι b)

end Comap

end Flow

end SSA.Ord
