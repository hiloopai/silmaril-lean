module

public import Silmaril.Calculi.Forsp.Thms
public import Silmaril.Calculi.ForspCBPV.Divergence

/-!
# Embedding weak CBPV in Forsp

Compilation builds proper Forsp lists in front of a continuation. Every
terminal occupies one stack slot. Function terminals are closures waiting
for one argument, so partial application also has a one-slot result.
-/

@[expose] public section
namespace Silmaril.Calculi.ForspCBPV

variable {D P W : Type}

abbrev Object (D P : Type) := Forsp.Obj String D P
abbrev Bindings (D P : Type) := Forsp.Env String D P

/-- A separate namespace for all source and administrative variables. -/
def Ident.key (x : Ident) : String :=
  String.ofList ('#' :: match x with
    | .user s => 'u' :: s.toList
    | .fn => ['f']
    | .arg => ['a'])

namespace Code

def word (name : String) (rest : Object D P) : Object D P := .pair (.sym name) rest

def push (name : String) (rest : Object D P) : Object D P :=
  word "quote" (word name (word "push" rest))

def pop (name : String) (rest : Object D P) : Object D P :=
  word "quote" (word name (word "pop" rest))

/-- The article's ordinary function `($x x)`. -/
def forceBody : Object D P := pop "x" (word "x" .nil)

/-- The delayed self-application `(^x x)`. -/
def again : Object D P := push "x" (word "x" .nil)

def half : Object D P := pop "x" (.pair again (word "f" .nil))

/-- The body of `($f ($x (^x x) f) ($x (^x x) f) force)`. -/
def y : Object D P := pop "f" (.pair half (.pair half (word "force" .nil)))

mutual
  def value : Value D → Object D P → Object D P
    | .var x, k => push x.key k
    | .lit d, k => .pair (.data d) k
    | .thunk m, k => .pair (comp m .nil) k

  def comp : Comp D → Object D P → Object D P
    | .ret v, k => value v k
    | .bind m x n, k => .pair (comp m (pop x.key (comp n .nil))) (word "force" k)
    | .force v, k => value v (word "force" k)
    | .lam x m, k => .pair (pop x.key (comp m .nil)) k
    | .app m v, k => value v (comp m (word "force" k))
    | .fix x m, k => .pair (pop x.key (comp m .nil)) (.pair y (word "force" k))
    | .prim op l r, k => value l (value r (word op k))
end

end Code

/-- Install the ordinary force closure, then execute the translation. -/
def compile (m : Comp D) : Object D P :=
  .pair Code.forceBody (Code.pop "force" (Code.comp m .nil))

def CBV.compile (m : Term D) : Object D P := ForspCBPV.compile (CBV.translate m)

def CBN.compile (m : Term D) : Object D P := ForspCBPV.compile (CBN.translate m)

/-- The two arithmetic operations used by the reference factorial example.
Operands and results are wrapping signed 64-bit integers. -/
def arithmetic : Ops Int64 := fun op a b =>
  if op = "-" then some (a - b) else if op = "*" then some (a * b) else none

/-- Primitive obligations only concern successful source operations. Each
specified reply is available in every caller and preserves the stack suffix
and world. A relational handler may additionally admit other replies. -/
structure Model (D P W : Type) where
  ops : Ops D
  alloc : W → Nat × W
  rel : Forsp.PrimSpec String D P W
  base : Bindings D P
  pushOp : P
  popOp : P
  findPush : Forsp.lookup "push" base = some (.prim pushOp)
  findPop : Forsp.lookup "pop" base = some (.prim popOp)
  push : ∀ {x e v} s w, Forsp.lookup x e = some v →
    rel pushOp ⟨e, .sym x :: s, w⟩ (.next, ⟨e, v :: s, w⟩)
  pop : ∀ x e v s w, rel popOp ⟨e, .sym x :: v :: s, w⟩ (.next, ⟨(x, v) :: e, s, w⟩)
  binary : ∀ {op a b c}, ops op a b = some c →
    op ≠ "quote" ∧ op ≠ "force" ∧ op.toList.head? ≠ some '#' ∧
    ∃ p, Forsp.lookup op base = some (.prim p) ∧ ∀ e s w,
      rel p ⟨e, .data b :: .data a :: s, w⟩ (.next, ⟨e, .data c :: s, w⟩)

def Model.rules (M : Model D P W) : Forsp.Rules String W := ⟨"quote", M.alloc⟩

def Model.initial (M : Model D P W) (i : Nat) : Bindings D P :=
  ("force", .closure Code.forceBody M.base i) :: M.base

/-- The self thunk captures one of the two halves of Y, which in turn
captures the functional. The three allocation labels need not agree. -/
def recursiveThunk (f : Object D P) (e : Bindings D P) (i j : Nat) : Object D P :=
  let outer := ("f", f) :: e
  .closure Code.again (("x", .closure Code.half outer i) :: outer) j

abbrev cfg (code : Object D P) (e : Bindings D P) (s : List (Object D P)) (w : W)
    (k : List (Object D P × Bindings D P)) : Forsp.ListConfig String D P W :=
  ⟨.code code, ⟨e, s, w⟩, k⟩

variable (M : Model D P W)

mutual
  inductive Represents : Val D → Object D P → Prop where
    | lit (d) : Represents (.lit d) (.data d)
    | thunk {ρ e} (m i) : Matches ρ e →
        Represents (.thunk m ρ) (.closure (Code.comp m .nil) e i)
    | self {ρ e} (x m i j l) : Matches ρ e →
        Represents (.self x m ρ)
          (recursiveThunk (.closure (Code.pop x.key (Code.comp m .nil)) e i) e j l)

  inductive Matches : Env D → Bindings D P → Prop where
    | nil (i) : Matches .nil (M.initial i)
    | bind {ρ e v o} (x) : Represents v o → Matches ρ e →
        Matches (.bind x v ρ) ((x.key, o) :: e)
end

inductive Encodes : Terminal D → Object D P → Prop where
  | ret {v o} : Represents M v o → Encodes (.ret v) o
  | lam {ρ e} (x m i) : Matches M ρ e →
      Encodes (.lam x m ρ) (.closure (Code.pop x.key (Code.comp m .nil)) e i)

/-- Allocation is the only change to the world along the witnessing run. -/
inductive Allocations : W → W → Prop where
  | refl (w) : Allocations w w
  | step {w u} : Allocations (M.alloc w).2 u → Allocations w u

/-- A live, strictly positive prefix of the shared machine. -/
def Advances (a b : Forsp.ListConfig String D P W) : Prop :=
  ∃ n, 0 < n ∧ Forsp.Runs M.rules M.rel n a (.more b) ∧
    Allocations M a.store.world b.store.world

/-- Returning through administrative frames restores the indicated caller. -/
def Restores (ks : List (Object D P × Bindings D P))
    (rest : Object D P) (e : Bindings D P) (k : List (Object D P × Bindings D P)) : Prop :=
  ∀ e' s w, Advances M (cfg .nil e' s w ks) (cfg rest e s w k)

/-- Successful execution including installation of force and the final return. -/
def Returns (code : Object D P) (s : List (Object D P)) (w : W) (o : Object D P) : Prop :=
  ∃ n u, Forsp.Runs M.rules M.rel n (.start code M.base s w)
    (.done ⟨M.initial (M.alloc w).1, o :: s, u⟩) ∧ Allocations M w u

end Silmaril.Calculi.ForspCBPV
