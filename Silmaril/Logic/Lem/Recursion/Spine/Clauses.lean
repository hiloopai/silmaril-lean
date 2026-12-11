module

public import Silmaril.Logic.Lem.Recursion.Source.Clause

/-! # Ordered equations on the final list argument -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine

abbrev Row := Surface.Pattern × Surface.Expr

/-- Inspect the outer constructor through grouping parentheses only.
In particular, do not discard type annotations or aliases. -/
def rowPattern : Surface.PatternNode → Surface.PatternNode
  | .paren ⟨_, q⟩ => rowPattern q
  | q => q
  termination_by structural p => p

namespace Clauses

/-- The leading formals must be plain, unannotated variables. Their
spellings, but not their source locations, agree across clauses. -/
def plain? (p : Surface.Pattern) : Option String :=
  match Elaboration.simple p with
  | some (x, none) => some x.val
  | _ => none

/-- No added variable is visible in the nil body. In this fragment
it is a literal or empty list, possibly ascribed or parenthesized. -/
inductive ClosedBase : Surface.ExprNode → Prop where
  | lit (v) : ClosedBase (.lit v)
  | list : ClosedBase (.list [])
  | typed {t x} : ClosedBase x.val → ClosedBase (.typed x t)
  | paren {x} : ClosedBase x.val → ClosedBase (.paren x)
  | block {x} : ClosedBase x.val → ClosedBase (.block x)

def closedBase? : (e : Surface.ExprNode) → Option (PLift (ClosedBase e))
  | .lit v => some ⟨.lit v⟩
  | .list [] => some ⟨.list⟩
  | .typed ⟨_, x⟩ _ => (closedBase? x).map fun h => ⟨.typed h.down⟩
  | .paren ⟨_, x⟩ => (closedBase? x).map fun h => ⟨.paren h.down⟩
  | .block ⟨_, x⟩ => (closedBase? x).map fun h => ⟨.block h.down⟩
  | _ => none
  termination_by structural e => e

def ScopeAt (tl : String) (row : Row) : Prop :=
  (rowPattern row.1.val = .list [] ∧ ClosedBase row.2.val) ∨
    ∃ h t, rowPattern row.1.val = .cons h t ∧ plain? t = some tl

/-- Every original occurrence contributes exactly its last pattern
and right side. This relation neither sorts nor merges occurrences. -/
inductive Rows (fn tl : String) (names : List String) : List Source.Binding → List Row → Prop where
  | nil : Rows fn tl names [] []
  | cons {f ps p e bs rs} :
      f.val = fn → ps.mapM plain? = some names → ScopeAt tl (p, e) →
      Rows fn tl names bs rs →
      Rows fn tl names (⟨.function f (ps ++ [p]), none, e⟩ :: bs) ((p, e) :: rs)

theorem Rows.length {fn tl names bs rs} (h : Rows fn tl names bs rs) : bs.length = rs.length := by
  induction h <;> simp_all

theorem Rows.bodies {fn tl names bs rs} (h : Rows fn tl names bs rs) :
    bs.map Surface.Binding.body = rs.map Prod.snd := by
  induction h <;> simp_all

def asMatch (i : Surface.Span) (fn x : Surface.Name) (ps : List Surface.Pattern) (rs : List Row) : Source.Binding :=
  let path : Surface.Path := ⟨x, []⟩
  ⟨.function fn (ps ++ [⟨x.span, .app path []⟩]), none, ⟨i, .cases (some ⟨x.span, .ident path⟩) rs⟩⟩

/-- The matched parameter has the common tail's spelling. The
cons binder shadows it and the nil expression cannot refer to it.
Split still checks constructors, distinctness and exact coverage. -/
def Input (bs : List Source.Binding) (b : Source.Binding) : Prop :=
  match bs with
  | [] => False
  | [_] => bs = [b]
  | _ :: _ :: _ => ∃ i fn x ps names rs, ps.mapM plain? = some names ∧
      Rows fn.val x.val names bs rs ∧ b = asMatch i fn x ps rs

def scopeAt? (tl : String) (r : Row) : Option (PLift (ScopeAt tl r)) := do
  match h : rowPattern r.1.val with
  | .list [] => return ⟨.inl ⟨h, (← closedBase? r.2.val).down⟩⟩
  | .cons _ t =>
    if ht : plain? t = some tl then return ⟨.inr ⟨_, _, h, ht⟩⟩ else none
  | _ => none

def rows? (fn tl : String) (names : List String) :
    (bs : List Source.Binding) → Option {rs // Rows fn tl names bs rs}
  | [] => some ⟨[], .nil⟩
  | ⟨.function f (p :: ps), none, e⟩ :: bs => do
    let args := p :: ps
    let last := args.getLast (by simp [args])
    if ok : f.val = fn ∧ args.dropLast.mapM plain? = some names then
      let ⟨scope⟩ ← scopeAt? tl (last, e)
      let ⟨rs, hr⟩ ← rows? fn tl names bs
      have row := Rows.cons ok.1 ok.2 scope hr
      have eq : args.dropLast ++ [last] = p :: ps := List.dropLast_append_getLast _
      return ⟨(last, e) :: rs, eq ▸ row⟩
    else none
  | _ => none

def tail? (b : Source.Binding) : Option Surface.Name := do
  let .function _ ps := b.head | none
  let .cons _ t := rowPattern (← ps.getLast?).val | none
  let (x, none) ← Elaboration.simple t | none
  return x

def join? (i : Surface.Span) : (bs : List Source.Binding) → Option {b // Input bs b}
  | a :: b :: cs => do
    let .function fn args := a.head | none
    let ps := args.dropLast
    let ⟨names, ok⟩ ← (ps.mapM plain?).attach
    let x ← (a :: b :: cs).findSome? tail?
    let ⟨rs, all⟩ ← rows? fn.val x.val names (a :: b :: cs)
    return ⟨asMatch i fn x ps rs, i, fn, x, ps, names, rs, ok, all, rfl⟩
  | _ => none

end Clauses
end Silmaril.Logic.Lem.Recursion.Spine
