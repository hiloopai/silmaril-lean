module

public import Silmaril.SSA.RoundNames.Guard.Defs
public import Silmaril.SSA.KrishnaswamiDesignations.Std.HeapAlong.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolLawNewlock.Thms

/-! A hidden heap value behind two free locks on Neel Krishnaswami's
standard SC machine of threads. The example uses only writes, lock
creation, destruction and return. -/

@[expose] public section
namespace SSA.Pool.RoundNames.Nested
open _root_.SSA Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The formulas name a heap address, or a lock and a heap address. -/
abbrev Formula (𝔸 : Type) := 𝔸 ⊕ (𝔸 × 𝔸)
abbrev Resource (𝔸 : Type) := Part 𝔸 (Heap 𝔸) (Formula 𝔸)

/-- A singleton heap with no tokens. -/
def point (x : 𝔸) (v : Val 𝔸) : Resource 𝔸 := (Heap.single x v, emp)

/-- A whole unheld share without any heap. -/
def key (a : 𝔸) (R : Formula 𝔸) : Resource 𝔸 := cell (Heap 𝔸) a (LCell.full false R)

/-- The inner lock protects exactly x, at any value. The outer
lock protects the full share of the inner lock. -/
def meaning : Formula 𝔸 → Set (Resource 𝔸)
  | .inl x => Set.range (point x)
  | .inr (a, x) => {key a (.inl x)}

variable (𝔸) in
noncomputable abbrev machine := (Designated.SC.Std.model 𝔸).Mt

variable (𝔸) in
abbrev Code := Tree (thrSigF 𝔸 (Formula 𝔸) (Designated.SC.Std.model 𝔸).sig).R PUnit

/-- Overwrite the cell and return unit. No secret in the program. -/
noncomputable def clear (x : 𝔸) : Code 𝔸 := Tree.thrF (Designated.SC.Std.writeT x (.num 0))

/-- The point between the two allocations. -/
noncomputable def outer (x a : 𝔸) : Code 𝔸 :=
  newlockN (.inr (a, x)) fun b => destroyN b (destroyN a (clear x))

/-- Put the whole heap in the inner lock, then put its entire share
in the outer lock. Undo both before clearing the heap cell. -/
noncomputable def wrap (x : 𝔸) : Code 𝔸 := newlockN (.inl x) (outer x)

/-- Retain w in the tree until the first store. -/
noncomputable def writeThen (x w : 𝔸) (next : Code 𝔸) : Code 𝔸 :=
  Tree.node ⟨.inl (.inl Std.SEOpD16.write), (x, Val.name w)⟩ fun _ => next

noncomputable def hide (x w : 𝔸) : Code 𝔸 := writeThen x w (wrap x)

/-- The state just after both deposits. -/
def table (x w a b : 𝔸) : Tbl 𝔸 (Heap 𝔸) (Formula 𝔸) :=
  (Tbl.nil.lkIns a (.inl x, .free (point x (.name w)))).lkIns b
    (.inr (a, x), .free (key a (.inl x)))

noncomputable def buried (t x w a b : 𝔸) :=
  Cfg.one (table x w a b) t (destroyN b (destroyN a (clear x))) (key b (.inr (a, x))) none

/-- The other side can give w to the table while both locks are
free. It deposits its own heap cell y in a third, fresh lock. -/
def offer (y w : 𝔸) : Env 𝔸 (Heap 𝔸) (Formula 𝔸) PUnit where
  Q := Option 𝔸
  part
    | none => point y (.name w)
    | some c => key c (.inl y)
  move q B N l m q' :=
    q = none ∧ m = true ∧ ∃ c, q' = some c ∧ B = {c} ∧ N = {c} ∧
      l = .node (.newlock c (.inl y) (point y (.name w)))

instance offer.action (y w : 𝔸) : MulAction (FinPerm 𝔸) (offer y w).Q :=
  inferInstanceAs (MulAction (FinPerm 𝔸) (Option 𝔸))

def offered (y w c : 𝔸) : PoolTraces.History.Event (offer y w) :=
  ⟨none, {c}, .node (.newlock c (.inl y) (point y (.name w))), true, some c⟩

end SSA.Pool.RoundNames.Nested
