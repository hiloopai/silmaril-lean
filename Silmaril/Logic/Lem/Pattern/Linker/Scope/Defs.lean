module

public import Silmaril.Logic.Lem.Pattern.Expression.Thms
public import Silmaril.Logic.Lem.Elaboration.Expression.Check

/-! # The same typed locals in the pattern compiler and file linker -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Linker

open Core Elaboration

variable {n : Nat} {ps ls : List String} {Γ : Ctx n ls.length} {l : Locals n}
  {F : Fragment} {a : Ty n}

abbrev Telescope (n : Nat) := Σ k, Ctx n k

def Telescope.push (ts : Telescope n) (a : Ty n) : Telescope n :=
  ⟨ts.1 + 1, ts.2.push a⟩

/-- Both orders are nearest-first. Equality of telescopes preserves each index
even if an outer name is shadowed. -/
structure SameScope (l : Locals n) (ls : List String) (Γ : Ctx n ls.length) : Prop where
  names : l.map Prod.fst = ls
  types : (⟨_, l.ctx⟩ : Telescope n) = ⟨_, Γ⟩

def locals : (ls : List String) → (Γ : Ctx n ls.length) →
    {l : Locals n // SameScope l ls Γ}
  | [], Γ => ⟨[], rfl, by have : Γ = Fin.elim0 := funext fun i => i.elim0; cases this; rfl⟩
  | x :: xs, Γ =>
    let tail := locals xs (Fin.tail Γ)
    have eq : Ctx.push (Fin.tail Γ) (Γ 0) = Γ := funext fun i => Fin.cases rfl (fun _ => rfl) i
    ⟨(x, Γ 0) :: tail.val, congrArg (x :: ·) tail.property.names,
      (congrArg (Telescope.push · (Γ 0)) tail.property.types).trans
        (congrArg (fun g => (⟨_, g⟩ : Telescope n)) eq)⟩

def scope : (l : Locals n) → {Γ : Ctx n (l.map Prod.fst).length // SameScope l (l.map Prod.fst) Γ}
  | [] => ⟨Fin.elim0, rfl, rfl⟩
  | (_, a) :: rest =>
    let tail := scope rest
    ⟨tail.val.push a, rfl, congrArg (Telescope.push · a) tail.property.types⟩

def SameScope.outward (s : SameScope l ls Γ) (t : Term F l.ctx a) : Term F Γ a :=
  cast (congrArg (fun ts : Telescope n => Term F ts.2 a) s.types) t

def SameScope.inward (s : SameScope l ls Γ) (t : Term F Γ a) : Term F l.ctx a :=
  cast (congrArg (fun ts : Telescope n => Term F ts.2 a) s.types.symm) t

@[simp] theorem SameScope.out_in (s : SameScope l ls Γ) (t : Term F Γ a) :
    s.outward (s.inward t) = t := by simp only [outward, inward, cast_cast, cast_eq]

@[simp] theorem SameScope.in_out (s : SameScope l ls Γ) (t : Term F l.ctx a) :
    s.inward (s.outward t) = t := by simp only [outward, inward, cast_cast, cast_eq]

def child (l : Locals ps.length) (e : Surface.Expr) {a : Ty ps.length} (t : Term F l.ctx a) :
    Premise F ps :=
  ⟨_, (scope l).val, e.val, a, (scope l).property.outward t⟩

variable {w : World} {ns : Namespace}

def Justified (w : World) (ns : Namespace) {ps : List String} (c : Premise w.frag ps) : Prop :=
  Lowers w ns ps c.locals c.ctx c.node c.type c.term.erase

/-- Delegate to the common recursive checker, including every other installed hook. -/
def recur (go : Recur w ns ps) (l : Locals ps.length) (e : Surface.Expr)
    (hint : Option (Ty ps.length)) :
    Check {v : Expression.Typed w.frag l // Justified w ns (child (ps := ps) l e v.2)} := do
  let ⟨a, t⟩ ← go _ (scope l).val e hint
  return ⟨⟨a, (scope l).property.inward t.term⟩,
    by simpa only [Justified, child, SameScope.out_in] using t.lowers⟩

def lower (go : Recur w ns ps) : Expression.Lower w.frag ps.length := fun l e hint =>
  (recur go l e hint).map Subtype.val

/-- A complete domain suggested by one pattern. This only guides inference.
Every pattern still undergoes specialization and linearity checking. -/
def domain? {I : TypeModel} {O : @Observations I} {M : @Model I F}
    (R : Resolver M n) (binder : String → Option (Ty n)) (p : Surface.Pattern) : Option (Ty n) :=
  match p with
  | ⟨_, .typed _ ty⟩ => R.annotation? ty
  | ⟨_, .paren sub⟩ => domain? R binder sub
  | ⟨_, .alias sub x⟩ => binder x.val <|> domain? R binder sub
  | ⟨_, .app ⟨x, []⟩ []⟩ => binder x.val
  | ⟨_, .lit (.bool _)⟩ => some .bool
  | ⟨_, .add ..⟩ => some .nat
  | ⟨_, .tuple ps⟩ => do
    let a :: as := (← ps.mapM (domain? R binder)).reverse | none
    return as.foldl (fun b x => .prod x b) a
  | ⟨_, .list ps⟩ => ((ps.map (domain? R binder)).findSome? id).map Ty.list
  | ⟨_, .cons h t⟩ => (domain? R binder h).map Ty.list <|> domain? R binder t
  | _ => none
termination_by sizeOf p

end Silmaril.Logic.Lem.Pattern.Linker
