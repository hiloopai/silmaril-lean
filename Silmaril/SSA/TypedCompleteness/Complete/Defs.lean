module

public import Silmaril.SSA.TypedCompleteness.Reserve.Thms

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.TypedCompleteness.Complete

open Nom SepAlg Ref SSA.Std HeapTypicality

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}

/-- Concrete execution of a prepared program. Record all reserved
names, even those that no longer occur in the payload or final heap.
Each choice avoids the heap and all parameters, including earlier choices. -/
inductive Path (A : sig.Ty) : {Γ : Ctx sig} → ℕ → RTm (model N) Γ (.arr A) .reg →
    (model N).env Γ → Heap N → Finset N → (model N).ty A → Heap N → Prop
  | done {Γ d r γ w a u} :
      Block (Γ := Γ) A d 0 r → ¬ (model N).M.Faults (r.den γ) w →
      (model N).M.Exits (r.den γ) w ∅ a u → Path A 0 r γ w ∅ a u
  | more {Γ n r γ w B a u} {x : N} : x ∉ supp γ → x ∉ supp w →
      Path (Γ := .base .loc :: Γ) A n r (γ, x) (w.set x (.num 0)) B a u →
      Path (Γ := Γ) A (n + 1) (.op .alloc Reserve.zero r) γ w (insert x B) a u

/-- A common set of private names, return value and final heap.
The order of the reservations can differ. -/
def Together (n : ℕ) (r s : RTm (model N) Γ (.arr A) .reg) (γ : (model N).env Γ) (w : Heap N) : Prop :=
  ∃ B a u, Path A n r γ w B a u ∧ Path A n s γ w B a u

/-- Allocate a zero-valued node, then the head containing its address. Return the head. -/
def nodeFirst : Reg sig Γ (.arr (.base .loc)) :=
  .op .alloc Reserve.zero (.op .alloc (Tm.pop (S := sig) .ptr (.var .z)) (.app .stoup (.var .z)))

/-- Allocate the head first and fill it once the node is allocated. -/
def headFirst : Reg sig Γ (.arr (.base .loc)) :=
  .op .alloc Reserve.zero (.op .alloc Reserve.zero
    (.op .write (.pair (.var (.s .z)) (Tm.pop (S := sig) .ptr (.var .z)))
      (.app .stoup (.var (.s (.s .z))))))

end SSA.TypedCompleteness.Complete
