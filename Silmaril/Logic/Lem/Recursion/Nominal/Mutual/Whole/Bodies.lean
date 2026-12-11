module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.SignedMatch
public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Trailing
import Silmaril.Proofs.Logic.Lem.Recursion.Nominal.Mutual.Whole.Trailing

/-! # Original operands of nominal recursive declarations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole
open Core Elaboration Reconstruction.Expression
variable {a : Family} {s : Scope} {bs : List (Surface.Binding Surface.Expr)}
    {u : Rows a s bs} {w : World} {X : Forms []} {ts : Written.Trees u w.lookup X}

/-- The unwrapped split body returns the declared sort. Its parameters
after the pivot have all moved into the local context. -/
theorem Trailing.result {i : a.Id} {c : a.G.Tag i} {post : List (Ty 0)}
    (e : Equation a i c s bs post)
    {v : Tree w.lookup s.visible [] X (Written.locals e.env) (Written.ctx e.env)
      (curry e.after e.row.2).val (a.out i)}
    (b : Written.Boundary w.lookup s.visible X e.row.2 e.after v) :
    (Trailing.inner b).type = a.self i :=
  Trailing.Proofs.result b post.get _ e.outputSize e.output

/-- One complete match per signed function, one equation per constructor
for split definitions. Both are indexed by occurrences, never text. -/
def Slot : Rows a s bs → Type
  | .matched .. => a.Id
  | .split .. => (i : a.Id) × a.G.Tag i

def position : (u : Rows a s bs) → Slot u → Fin bs.length
  | .matched ms _, i => (ms i).index
  | .split _ es .., ⟨i, c⟩ => (es i c).index

def Heads : (u : Rows a s bs) → Written.Trees u w.lookup X → Type 1
  | .matched ms _, _ => (i : a.Id) → Signed.Start (ms i) w.lookup X
  | .split _ es .., arms => ∀ i c, Written.Boundary w.lookup s.visible X (es i c).row.2 (es i c).after (arms i c)

theorem heads (ok : Written.Boundaries u ts) : Nonempty (Heads u ts) := by
  cases u with
  | matched ms _ => exact ⟨fun i => Classical.choice (Signed.start (ms i))⟩
  | split => exact ⟨fun i c => Classical.choice (ok i c)⟩

/-- A monomorphic body before the recursive names are installed. -/
structure Operand (w : World) (ns : Namespace) (e : Surface.ExprNode) where
  context : Reconstruction.Whole.Context
  tree : context.Tree w ns e

def Operand.move {e e' : Surface.ExprNode} (v : Operand w s.visible e) (eq : e = e') :
    Operand w s.visible e' := ⟨v.context, eq ▸ v.tree⟩

def operand : (u : Rows a s bs) → (ts : Written.Trees u w.lookup X) → Heads u ts →
    (k : Slot u) → Operand w s.visible (bs.get (position u k)).body.val
  | .matched ms _, ts, start, i =>
    let z := start i
    Operand.move ⟨Signed.context (ms i) X, z.treeOf (ts i)⟩ z.atSource.symm
  | .split _ es .., _, ends, ⟨i, c⟩ =>
    let z := ends i c
    Operand.move ⟨Trailing.context z, Trailing.bare z⟩ (congrArg (·.body.val) (es i c).written.symm)

variable {I : TypeModel}

/-- Direct equations on the same original trees packaged by `operand`.
The right side sees the candidate functions as ordinary locals. -/
def rhs (M : @Model I w.frag) (δ : TyEnv 0) (H : Handler X (Site.Value δ))
    (h : a.G.Realizes I) (f : a.Table (I := I) δ) :
    (u : Rows a s bs) → (ts : Written.Trees u w.lookup X) → Heads u ts →
      (i : a.Id) → (c : a.G.Tag i) → Inputs (I := I) δ a i c → a.Args (I := I) δ → Val δ (a.out i)
  | .matched ms _, arms, start, i, c, xs, vs =>
    ((start i).treeOf (arms i)).denote (ps := []) M δ (Handler.sum (Signed.meaning (ms i) h δ) H)
      (Signed.env (ms i) δ f (h.make Fin.elim0 δ i c xs) vs)
  | .split _ es .., _, ends, i, c, xs, vs =>
    Trailing.close δ (ends i c) ((Trailing.bare (ends i c)).denote (ps := []) M δ H)
      (Written.env (es i c).env δ f (h.make Fin.elim0 δ i c xs) xs vs)

def Satisfies (b : Heads u ts) (M : @Model I w.frag) (δ : TyEnv 0) (H : Handler X (Site.Value δ))
    (h : a.G.Realizes I) (f : a.Table (I := I) δ) : Prop :=
  ∀ i c xs vs, f i (h.make Fin.elim0 δ i c xs) vs = rhs M δ H h f u ts b i c xs vs

theorem evaluate (b : Heads u ts) (M : @Model I w.frag) (δ : TyEnv 0) (H : Handler X (Site.Value δ))
    (h : a.G.Realizes I) (f : a.Table (I := I) δ) (i : a.Id) (c : a.G.Tag i)
    (xs : Inputs (I := I) δ a i c) (vs : a.Args (I := I) δ) :
    rhs M δ H h f u ts b i c xs vs = ts.rhs M δ H h f i c xs vs := by
  cases u with
  | matched => exact (b i).evaluate (ts i) M δ H h f c xs vs
  | split => exact congrFun (Trailing.evaluate (b i c) M δ H) _

theorem satisfies_iff (b : Heads u ts) (M : @Model I w.frag) (δ : TyEnv 0) (H : Handler X (Site.Value δ))
    (h : a.G.Realizes I) (f : a.Table (I := I) δ) :
    Satisfies b M δ H h f ↔ Written.Equations ts M δ H h f := by
  simp only [Satisfies, evaluate, Written.Equations]

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole
