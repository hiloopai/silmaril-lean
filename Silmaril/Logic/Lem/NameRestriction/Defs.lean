module

public import Silmaril.Logic.Lem.Elaboration.Code.Defs
public import Silmaril.Logic.Lem.NameRestriction.Rule
public import Silmaril.Logic.Lem.Pattern.Linker.Scope.Names

/-! # Variable names at the static types of an actual checked program -/

@[expose] public section
namespace Silmaril.Logic.Lem.NameRestriction
open Core Elaboration

abbrev Table := List (Key × Rule)

def entries (path : Key) (ds : List Surface.TypeDef) : Table :=
  ds.filterMap fun d => do
    let (_, pat) ← d.nameSection
    let r ← rule? pat
    guard (r != .begins [])
    return (path ++ [d.name.val], r)

def introduced : Job → Table
  | .install s ⟨_, .types ds⟩ _ => entries s.path ds
  | _ => []

def head? {n : Nat} : Ty n → Option Key
  | .named c .. => some (c.modulePath ++ [c.name])
  | _ => none

def Allowed {n : Nat} (rs : Table) (a : Ty n) (x : String) : Prop :=
  ∀ r ∈ rs, head? a = some r.1 → r.2.Admits x

instance {n : Nat} (rs : Table) (a : Ty n) (x : String) : Decidable (Allowed rs a x) :=
  inferInstanceAs (Decidable (∀ r ∈ rs, head? a = some r.1 → r.2.Admits x))

/-- A source spelling and the static type of the corresponding binder or use. -/
structure Site (n : Nat) where
  name : Surface.Name
  type : Ty n

variable {F : Fragment} {n : Nat}

/-- A test can discard its input (e.g. a wildcard). Read the variables
of binder-free scrutinees in the ambient typed context even in this case. -/
def scrutinee? (ls : List String) (Γ : Ctx n ls.length) (e : Surface.Expr) : Option (List (Site n)) :=
  match e with
  | ⟨_, .ident p⟩ => some ((ls.finIdxOf? p.root.val).toList.map fun i => ⟨p.root, Γ i⟩)
  | ⟨_, .lit _⟩ => some []
  | ⟨_, .paren u⟩ | ⟨_, .block u⟩ | ⟨_, .typed u _⟩ | ⟨_, .access u _ _⟩ => scrutinee? ls Γ u
  | ⟨_, .app u v⟩ => do return (← scrutinee? ls Γ u) ++ (← scrutinee? ls Γ v)
  | ⟨_, .ite c u v⟩ => do return (← scrutinee? ls Γ c) ++ (← scrutinee? ls Γ u) ++ (← scrutinee? ls Γ v)
  | ⟨_, .record none fs⟩ => do return (← fs.mapM fun f => scrutinee? ls Γ f.2).flatten
  | ⟨_, .record (some u) fs⟩ => do
    return (← scrutinee? ls Γ u) ++ (← fs.mapM fun f => scrutinee? ls Γ f.2).flatten
  | ⟨_, .tuple xs⟩ | ⟨_, .list xs⟩ | ⟨_, .vector xs⟩ => do return (← xs.mapM (scrutinee? ls Γ)).flatten
  | _ => none
termination_by sizeOf e
decreasing_by
  all_goals first
    | decreasing_tactic
    | have := List.sizeOf_lt_of_mem ‹f ∈ fs›; cases f; simp_all; omega

/-- Source inputs with no nested term binders. Local uses, including
the root of a projected path, respect the nearest lexical domain.
Global paths and record labels introduce no variables. -/
inductive InputNames (rs : Table) (ls : List String) (Γ : Ctx n ls.length) : Surface.ExprNode → Prop where
  | ident {p} : (∀ i, ls.finIdxOf? p.root.val = some i → Allowed rs (Γ i) p.root.val) → InputNames rs ls Γ (.ident p)
  | lit (x) : InputNames rs ls Γ (.lit x)
  | paren {u} : InputNames rs ls Γ u.val → InputNames rs ls Γ (.paren u)
  | block {u} : InputNames rs ls Γ u.val → InputNames rs ls Γ (.block u)
  | typed {u ty} : InputNames rs ls Γ u.val → InputNames rs ls Γ (.typed u ty)
  | access {u lo hi} : InputNames rs ls Γ u.val → InputNames rs ls Γ (.access u lo hi)
  | app {u v} : InputNames rs ls Γ u.val → InputNames rs ls Γ v.val → InputNames rs ls Γ (.app u v)
  | ite {c u v} : InputNames rs ls Γ c.val → InputNames rs ls Γ u.val → InputNames rs ls Γ v.val →
      InputNames rs ls Γ (.ite c u v)
  | record {base fs} : (∀ u ∈ base, InputNames rs ls Γ u.val) → (∀ f ∈ fs, InputNames rs ls Γ f.2.val) →
      InputNames rs ls Γ (.record base fs)
  | tuple {us} : (∀ u ∈ us, InputNames rs ls Γ u.val) → InputNames rs ls Γ (.tuple us)
  | list {us} : (∀ u ∈ us, InputNames rs ls Γ u.val) → InputNames rs ls Γ (.list us)
  | vector {us} : (∀ u ∈ us, InputNames rs ls Γ u.val) → InputNames rs ls Γ (.vector us)

/-- Undo the selector applications in `Pattern.Pat.feed`. The remaining
lambdas carry the domains of the pattern binders, including unused ones. -/
def stripArgs {d : Nat} : Nat → Linked F n d → Option (Linked F n d)
  | 0, t => some t
  | k+1, .app t _ => stripArgs k t
  | _, _ => none

def binder (span : Surface.Span) (x : String) : Surface.Pattern :=
  ⟨span, .app ⟨⟨span, x⟩, []⟩ []⟩

/-- The canonical declaration retains constructor arities even for a
re-export or a family with symbolic lengths. Without evidence of a
nullary head, do not drop a potential binder. -/
def nullary (ns : Namespace) (k : Key) : Bool :=
  match ns.symbols.sources.lookup k with
  | some (.types ds) => ds.any fun d => match d.body with
    | .variant cs => cs.any fun (x, args) => k.getLast? == some x.val && args.isEmpty
    | _ => false
  | _ => false

def rowBinder (ns : Namespace) (ls : List String) (x : Surface.Name) : Bool :=
  ls.contains x.val || !(ns.constructorAt [x.val]).any (nullary ns)

def rowNames (ns : Namespace) (ls : List String) (p : Surface.Pattern) : List String :=
  Pattern.Expression.namesWith (rowBinder ns ls) p

def rowParams (ns : Namespace) (p : Surface.Pattern) (ls : List String := []) : List Surface.Pattern :=
  (rowNames ns ls p).reverse.map (binder p.span)

/-- A curried matrix introduces one unnamed Core parameter. Reserve its
index while reading the shifted arms. There is no written scrutinee to inspect. -/
def parameters (rows : List (Surface.Pattern × Surface.Expr)) : Surface.ExprNode :=
  .cases (some ⟨default, .lit .unit⟩) rows

def localCases (ns : Namespace) (b : Surface.Binding Surface.Expr) (body : Surface.Expr) : Surface.ExprNode :=
  let (p, src) := Shape.localRow ns b
  .cases (some src) [(p, body)]

/-- A guarded pattern let can apply the abstracted body directly.
Keep ordinary lets and the emitted three-argument conditional disjoint. -/
def direct (ns : Namespace) (b : Surface.Binding Surface.Expr) {d : Nat} (t : Linked F n d) : Bool :=
  (bindingRhs b).all (fun x => (ns.constructorAt [x.1.val]).isSome) &&
    !(stripArgs 3 t).any (fun head => head matches .global _)

theorem matrix_not_direct {ns b d} (f : Ref F n) (test hit rest : Linked F n d) :
    ¬direct ns b (.app (.app (.app (.global f) test) hit) rest) := by
  simp [direct, stripArgs]

theorem variable_not_direct {ns b d x rhs} (spell : bindingRhs b = some (x, rhs))
    (var : ns.constructorAt [x.val] = none) (t : Linked F n d) : ¬direct ns b t := by
  simp [direct, spell, var]

/-- Read variable sites from a source tree *and* its explicit typed lowering.
Lambda domains come from the actual term, even for unused binders. -/
inductive Sites (ns : Namespace) : (ls : List String) → Ctx n ls.length → Surface.ExprNode →
    Linked F n ls.length → List (Site n) → Prop where
  | var {ls Γ p i} : p.rest = [] → ls.finIdxOf? p.root.val = some i →
      Sites ns ls Γ (.ident p) (.var i) [⟨p.root, Γ i⟩]
  | global {ls Γ p r} : ls.finIdxOf? p.root.val = none → Sites ns ls Γ (.ident p) (.global r) []
  | literal {ls Γ e t} : Sites ns ls Γ (.lit e) t []
  | paren {ls Γ e t xs} : Sites ns ls Γ e.val t xs → Sites ns ls Γ (.paren e) t xs
  | block {ls Γ e t xs} : Sites ns ls Γ e.val t xs → Sites ns ls Γ (.block e) t xs
  | typed {ls Γ e ty t xs} : Sites ns ls Γ e.val t xs → Sites ns ls Γ (.typed e ty) t xs
  | app {ls Γ l r t u xs ys} : Sites ns ls Γ l.val t xs → Sites ns ls Γ r.val u ys →
      Sites ns ls Γ (.app l r) (.app t u) (xs ++ ys)
  | binop {ls Γ l op r t xs} : Sites ns ls Γ (operatorApp l op r) t xs →
      Sites ns ls Γ (.binop l op r) t xs
  | cons {ls Γ l r t xs} : Sites ns ls Γ (operatorApp l ⟨l.span, "::"⟩ r) t xs →
      Sites ns ls Γ (.cons l r) t xs
  | lam {ls Γ p rest e x ty a t xs} : simple p = some (x, ty) →
      Sites ns (x.val :: ls) (Γ.push a) (curry rest e).val t xs →
      Sites ns ls Γ (.lambda (p :: rest) e) (.lam a t) (⟨x, a⟩ :: xs)
  | letIn {ls Γ b x rhs e a t u xs ys} : bindingRhs b = some (x, rhs) →
      ns.constructorAt [x.val] = none →
      Sites ns ls Γ rhs.val u xs → Sites ns (x.val :: ls) (Γ.push a) e.val t ys →
      Sites ns ls Γ (.letIn b e) (.app (.lam a t) u) (⟨x, a⟩ :: (xs ++ ys))
  | ite {ls Γ c l r f t u v xs ys zs} :
      Sites ns ls Γ c.val t xs → Sites ns ls Γ l.val u ys → Sites ns ls Γ r.val v zs →
      Sites ns ls Γ (.ite c l r) (.app (.app (.app (.global f) t) u) v) (xs ++ ys ++ zs)
  | pair {ls Γ l r f t u xs ys} : Sites ns ls Γ l.val t xs → Sites ns ls Γ r.val u ys →
      Sites ns ls Γ (.tuple [l, r]) (.app (.app (.global f) t) u) (xs ++ ys)
  | tuple {ls Γ l m r rest f t u xs ys} :
      Sites ns ls Γ l.val t xs → Sites ns ls Γ (.tuple (m :: r :: rest)) u ys →
      Sites ns ls Γ (.tuple (l :: m :: r :: rest)) (.app (.app (.global f) t) u) (xs ++ ys)
  | nil {ls Γ t} : Sites ns ls Γ (.list []) t []
  | list {ls Γ l rest f t u xs ys} :
      Sites ns ls Γ l.val t xs → Sites ns ls Γ (.list rest) u ys →
      Sites ns ls Γ (.list (l :: rest)) (.app (.app (.global f) t) u) (xs ++ ys)
  | emptyVector {ls Γ f} : Sites ns ls Γ (.vector []) (.global f) []
  | vector {ls Γ l rest f t u xs ys} :
      Sites ns ls Γ l.val t xs → Sites ns ls Γ (.vector rest) u ys →
      Sites ns ls Γ (.vector (l :: rest)) (.app (.app (.global f) t) u) (xs ++ ys)
  -- The bounds are length syntax. Only the vector operand contains term sites.
  | access {ls Γ src lo hi f t xs} : Sites ns ls Γ src.val t xs →
      Sites ns ls Γ (.access src lo hi) (.app (.global f) t) xs
  | function {ls Γ rows f a t xs} :
      Sites ns ("" :: ls) (Γ.push a) (parameters rows) t xs →
      Sites ns ls Γ (.cases none rows) (.app f (.lam a t)) xs
  | patterned {ls Γ p rest e f a t xs} :
      Sites ns ("" :: ls) (Γ.push a) (parameters [(Pattern.Expression.params p rest, e)]) t xs →
      Sites ns ls Γ (.lambda (p :: rest) e) (.app f (.lam a t)) xs
  | letDirect {ls Γ b e t u xs ys} :
      direct ns b t → scrutinee? ls Γ (Shape.localRow ns b).2 = some xs →
      stripArgs (rowParams ns (Shape.localRow ns b).1 ls).length t = some u →
      Sites ns ls Γ (curry (rowParams ns (Shape.localRow ns b).1 ls) e).val u ys →
      Sites ns ls Γ (.letIn b e) t (xs ++ ys)
  | letCases {ls Γ b e f test hit rest xs} :
      Sites ns ls Γ (localCases ns b e) (.app (.app (.app (.global f) test) hit) rest) xs →
      Sites ns ls Γ (.letIn b e) (.app (.app (.app (.global f) test) hit) rest) xs
  | endRows {ls Γ src t xs} : scrutinee? ls Γ src = some xs →
      Sites ns ls Γ (.cases (some src) []) t xs
  | row {ls Γ src p rhs rows f test hit rest u xs ys} :
      stripArgs (rowParams ns p ls).length hit = some u →
      Sites ns ls Γ (curry (rowParams ns p ls) rhs).val u xs →
      Sites ns ls Γ (.cases (some src) rows) rest ys →
      Sites ns ls Γ (.cases (some src) ((p, rhs) :: rows))
        (.app (.app (.app (.global f) test) hit) rest) (xs ++ ys)

def Safe (rs : Table) (ns : Namespace) (ls : List String) (Γ : Ctx n ls.length) (e : Surface.ExprNode)
    (t : Linked F n ls.length) : Prop :=
  ∃ xs, Sites ns ls Γ e t xs ∧ ∀ x ∈ xs, Allowed rs x.type x.name.val

variable {w v : World} {ns : Namespace} {e : Surface.ExprNode}

def BodyOK (rs : Table) : ClaimBody w ns e → Prop
  | .concrete t => Safe rs ns [] Fin.elim0 e t.term.erase
  | .schema ls ds matrix _ t =>
    (∀ i, Allowed rs (ds.ctx i) (ls.get i)) ∧ Safe rs ns ls ds.ctx matrix t.term.erase

/-- Installer-owned values cannot be inspected as ordinary terms. -/
def noValues : Surface.DeclNode → Bool
  | .types .. | .spec .. => true
  | _ => false

/-- Leaves and applications with no further term binders. In particular,
an ascription or vector access cannot hide a lambda, let or match. -/
inductive FamilyTail : Surface.ExprNode → Prop where
  | name (p) : FamilyTail (.ident p)
  | lit (x) : FamilyTail (.lit x)
  | size (x) : FamilyTail (.lengthVar x)
  | paren {src} : FamilyTail src.val → FamilyTail (.paren src)
  | block {src} : FamilyTail src.val → FamilyTail (.block src)
  | typed {src t} : FamilyTail src.val → FamilyTail (.typed src t)
  | access {src i j} : FamilyTail src.val → FamilyTail (.access src i j)
  | app {src u} : FamilyTail src.val → FamilyTail u.val → FamilyTail (.app src u)
  | ite {c src u} : FamilyTail c.val → FamilyTail src.val → FamilyTail u.val → FamilyTail (.ite c src u)
  | vector {xs} : (∀ i, FamilyTail (xs.get i).val) → FamilyTail (.vector xs)

/-- Every term binder comes from a written lambda and consumes the
corresponding domain of the installed arrow, even if it is unused. -/
inductive FamilySafe (rs : Table) (ns : Namespace) : Ty n → Surface.ExprNode → Prop where
  | tail {a src} : FamilyTail src → FamilySafe rs ns a src
  | lam {a b p rest body x ann} : simple p = some (x, ann) → ns.constructorAt [x.val] = none →
      Allowed rs a x.val → FamilySafe rs ns b (curry rest body).val →
      FamilySafe rs ns (.arr a b) (.lambda (p :: rest) body)

def FamilyOK (rs : Table) (ns : Namespace) (rhs : Surface.Expr) (f : Numeric.FamilyProfile) : Prop :=
  (∃ ν, Numeric.Satisfies f.scheme.ranges ν) ∧
  ∀ ν, Numeric.Satisfies f.scheme.ranges ν → ∀ m (τ : Fin f.arity → Ty m),
    FamilySafe rs ns ((f.scheme.body.erase ν).subst τ) rhs.val

/-- Destructuring creates monomorphic values. Read their static types
at the canonical names in the world produced by the installation. -/
def ExportAllowed (rs : Table) (s : Scope) (v : World) (x : String) : Prop :=
  match v.lookup (s.key x) with
  | none => False
  | some e => e.1.arity = 0 ∧ Allowed rs e.1.body x

instance (rs : Table) (s : Scope) (v : World) (x : String) : Decidable (ExportAllowed rs s v x) :=
  by unfold ExportAllowed; split <;> infer_instance

/-- Only an unambiguously patterned lhs and a binder-free initializer.
No other values, families or directives may be published by this job. -/
def PatternOK (rs : Table) (s : Scope) (d : Surface.DeclNode) (p : Publication) (v : World) : Prop :=
  ∃ ts b, d = .value (.plain ts b) ∧ bindingRhs b = none ∧
    scrutinee? (n := 0) [] Fin.elim0 (Shape.localRow s.visible b).2 = some [] ∧
    p = {values := rowNames s.visible [] (Shape.localRow s.visible b).1} ∧
    ∀ x ∈ p.values, ExportAllowed rs s v x

/-- Named family jobs must have no hidden dictionary, which would
shift the correspondence between the written binders and the arrow. -/
def InstallOK (rs : Table) (s : Scope) (d : Surface.DeclNode) (p : Publication) (v : World) : Prop :=
  (noValues d ∨ PatternOK rs s d p v) ∨ ∃ ts b x rhs f, d = .value (.plain ts b) ∧ bindingRhs b = some (x, rhs) ∧
    p = {families := [x.val]} ∧ v.lookup (s.key x.val) = none ∧
    v.familyAt (s.key x.val) = some f ∧ Shape.familyNotes v.rules v.notes (s.key x.val) = [] ∧
    FamilyOK rs s.visible rhs f.profile

def CodeOK {w v : World} (rs : Table) {jobs} : Code w jobs v → Prop
  | .done _ => True
  | .install (s := s) (d := d) (p := p) i _ more => InstallOK rs s d.val p i.world ∧ CodeOK rs more
  | .defn (ns := ns) (e := e) _ b _ _ more =>
      Safe rs ns [] Fin.elim0 e.val b.term.erase ∧ CodeOK rs more
  | .claim b more => BodyOK rs b ∧ CodeOK rs more

/-- The implementation of the named symbol is the same body whose sites
were checked. The expression continues to lower in the final world. -/
def DefinitionOK (rs : Table) (z : World) (k : Key) (ns : Namespace) (e : Surface.Expr) : Prop :=
  ∃ (sig : Signature) (w : World) (b : Checked w ns sig.params [] Fin.elim0 e.val sig.result)
    (f : Extension w z) (sym : z.frag.Const sig.scheme),
    Safe rs ns [] Fin.elim0 e.val b.term.erase ∧ z.lookup k = some ⟨sig.scheme, sym⟩ ∧
    ∀ δ, z.runtimeAt f.types_eq sig.scheme sym δ = @Term.value _ w.types _ _ w.runtime b.term δ

end Silmaril.Logic.Lem.NameRestriction
