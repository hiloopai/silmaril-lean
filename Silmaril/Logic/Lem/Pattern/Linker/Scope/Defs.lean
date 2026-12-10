module

public import Silmaril.Logic.Lem.Pattern.Expression.Thms
public import Silmaril.Logic.Lem.Elaboration.Expression.Check
public import Silmaril.Logic.Lem.Library.Scalar.Defs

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

/-- Change the indexing of an environment by the same equality as its term. -/
def SameScope.env {I : TypeModel} (s : SameScope l ls Γ) (δ : TyEnv n) (ρ : Env δ Γ) : Env δ l.ctx :=
  cast (congrArg (fun ts : Telescope n => Env δ ts.2) s.types.symm) ρ

private theorem eval_cast {I : TypeModel} (M : Model F) (δ : TyEnv n) {u v : Telescope n}
    (h : u = v) (t : Term F u.2 a) (ρ : Env δ u.2) :
    (cast (congrArg (fun ts : Telescope n => Term F ts.2 a) h) t).eval M δ
      (cast (congrArg (fun ts : Telescope n => Env δ ts.2) h) ρ) = t.eval M δ ρ := by cases h; rfl

theorem SameScope.eval_inward {I : TypeModel} (s : SameScope l ls Γ) (M : Model F) (δ : TyEnv n)
    (t : Term F Γ a) (ρ : Env δ Γ) :
    (s.inward t).eval M δ (s.env δ ρ) = t.eval M δ ρ :=
  eval_cast M δ s.types.symm t ρ

/-- Use a first-match judgment in its own telescope, even after later definitions. -/
theorem SameScope.eval_mapped (s : SameScope l ls Γ) {w v : World} (f : Extension w v)
    (δ : TyEnv n) (t : Term w.frag Γ a) (ρ : @Env _ _ w.types δ Γ) :
    letI := w.types
    (t.map f.hom).eval (v.runtimeAt f.types_eq) δ ρ = (s.inward t).eval w.runtime δ (s.env δ ρ) := by
  let _ := w.types
  rw [Term.eval_map, f.runtime_reduct, s.eval_inward]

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

def needsPattern (ns : Namespace) (p : Surface.Pattern) : Bool :=
  match simple p with
  | none => true
  | some (x, _) => (ns.constructorAt [x.val]).isSome

/-- Discover names for the lexical pass, last binder first. The installation
pass compares the entire publication with the typed pattern scope. -/
def names (ns : Namespace) (pat : Surface.Pattern) : List String :=
  match pat with
  | ⟨_, .wild⟩ | ⟨_, .lit _⟩ => []
  | ⟨_, .alias p x⟩ => x.val :: names ns p
  | ⟨_, .typed p _⟩ | ⟨_, .paren p⟩ => names ns p
  | ⟨_, .add x _⟩ => [x.val]
  | ⟨_, .app id []⟩ =>
    if id.rest.isEmpty && (ns.constructorAt (components id)).isNone then [id.root.val] else []
  | ⟨_, .app _ ps⟩ | ⟨_, .tuple ps⟩ | ⟨_, .list ps⟩ | ⟨_, .vector ps⟩ | ⟨_, .vectorConcat ps⟩ =>
    (ps.map (names ns)).reverse.flatten
  | ⟨_, .cons h t⟩ => names ns t ++ names ns h
  | ⟨_, .record fields⟩ => (fields.map fun f => names ns f.2).reverse.flatten
termination_by sizeOf pat
decreasing_by
  all_goals first
    | decreasing_tactic
    | have := List.sizeOf_lt_of_mem ‹f ∈ fields›; cases f; simp_all; omega

/-- Only a fully applied, visible constructor with a monomorphic signature
can suggest its result type. Bare names respect local shadowing. -/
def constructorDomain? {obs : @Observations w.types}
    (R : @Resolver w.types obs _ w.runtime n) (ns : Namespace) (ls : List String)
    (path : Surface.Path) (argc : Nat) : Option (Ty n) := do
  let _ := w.types
  guard (!path.rest.isEmpty || !ls.contains path.root.val)
  let head ← R.head? path
  guard (head.arity == argc)
  let key ← ns.constructorAt (components path)
  let ⟨⟨0, a⟩, _⟩ ← w.lookup key | none
  applied? argc (a.subst Fin.elim0)
where
  applied? : Nat → Ty n → Option (Ty n)
    | 0, a => some a
    | k + 1, .arr _ b => applied? k b
    | _, _ => none

/-- Suggest the scalar character type only where the profile knows the
literal. Other profiles can still check it at an explicit type. -/
def literalType? {I : TypeModel} {O : @Observations I} {M : @Model I F}
    (R : Resolver M n) (lit : Surface.Literal) : Option (Ty n) :=
  match lit with
  | .bool _ => some .bool
  | .char .. => (R.constant? lit Library.Scalar.char).map fun _ => Library.Scalar.char
  | _ => none

/-- A complete domain suggested by one pattern. This only guides inference.
Every pattern still undergoes specialization and linearity checking. -/
def domainWith? {I : TypeModel} {O : @Observations I} {M : @Model I F}
    (R : Resolver M n) (ctor : Surface.Path → Nat → Option (Ty n))
    (binder : String → Option (Ty n)) (p : Surface.Pattern) : Option (Ty n) :=
  match p with
  | ⟨_, .typed _ ty⟩ => R.annotation? ty
  | ⟨_, .paren sub⟩ => domainWith? R ctor binder sub
  | ⟨_, .alias sub x⟩ => binder x.val <|> domainWith? R ctor binder sub
  | ⟨_, .app path args⟩ => ctor path args.length <|>
    if path.rest.isEmpty && args.isEmpty then binder path.root.val else none
  | ⟨_, .lit v⟩ => literalType? R v
  | ⟨_, .add ..⟩ => some .nat
  | ⟨_, .tuple ps⟩ => do
    let a :: as := (← ps.mapM (domainWith? R ctor binder)).reverse | none
    return as.foldl (fun b x => .prod x b) a
  | ⟨_, .list ps⟩ => ((ps.map (domainWith? R ctor binder)).findSome? id).map Ty.list
  | ⟨_, .cons h t⟩ => (domainWith? R ctor binder h).map Ty.list <|> domainWith? R ctor binder t
  | _ => none
termination_by sizeOf p

def domain? {I : TypeModel} {O : @Observations I} {M : @Model I F}
    (R : Resolver M n) (binder : String → Option (Ty n)) : Surface.Pattern → Option (Ty n) :=
  domainWith? R (fun _ _ => none) binder

/-- Describe explicit tuple groups for the common expression shape check.
A variable may receive a whole product. Holes constrain no grouping. -/
def tupleTemplate : Surface.Pattern → Surface.Ty
  | ⟨_, .paren p⟩ | ⟨_, .alias p _⟩ => tupleTemplate p
  | ⟨_, .typed _ ty⟩ => ty
  | ⟨s, .tuple ps⟩ => ⟨s, .tuple (ps.map tupleTemplate)⟩
  | p => ⟨p.span, .wild⟩
termination_by p => sizeOf p

def checkPatternType (p : Surface.Pattern) (ty : Surface.Ty) : Check Unit :=
  (TupleArity.check p.span (TupleArity.ofType ty ++ TupleArity.ofPattern p)).map fun _ => ()

/-- Compare the original scrutinee or RHS with a row before erasure. -/
def checkRowShape (p : Surface.Pattern) (src : Surface.Expr) : Check Unit := do
  checkAnnotations src
  let layout := tupleTemplate p
  unless layout.val matches .wild do
    checkTupleShape (p.span.stop.offset + src.span.stop.offset + 1) layout src
where
  checkAnnotations (u : Surface.Expr) : Check Unit :=
    match u with
    | ⟨_, .paren e⟩ | ⟨_, .block e⟩ => checkAnnotations e
    | ⟨_, .typed _ ty⟩ => checkPatternType p ty
    | _ => .ok ()
  termination_by sizeOf u

end Silmaril.Logic.Lem.Pattern.Linker
