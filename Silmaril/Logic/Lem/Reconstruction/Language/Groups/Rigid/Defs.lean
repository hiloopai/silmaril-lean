module

public import Silmaril.Logic.Lem.Reconstruction.Language.Groups.Meaning
public import Silmaril.Logic.Lem.Reconstruction.Language.Scopes

/-! # Generated Lem relations at a fixed type, size and dictionary assignment -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid

open Core Elaboration Indreln.Source.Adapter
variable {g : Store} {s : Scope} {ms bs : List Surface.Relation} {rs : List Surface.Rule}
  {sp : Surface.Span} {ts : Surface.Targets} {w : World} {D : TypeModel}

/-- A point includes the actual ordered dictionaries, even when they
have identical types. Widths come from the populated written domain. -/
structure Assignment (h : Relations g s ms rs) (D : TypeModel) where
  width : h.header.Index
  types : TyEnv h.params.length
  dictionaries : @Env _ _ D types (h.header.dicts width).ctx

/-- Compare the telescopes before observing any operands. -/
structure Context (k : Nat) where
  params : List String
  count : Nat
  sig : Indreln.Signature params.length count
  locals : Fin k → Indreln.Telescope params.length

abbrev context (h : Relations g s ms rs) (v : h.header.Index) : Context rs.length :=
  ⟨h.params, ms.length, h.sig v, fun k => ⟨_, (h.rule v k).locals⟩⟩

abbrev Linked (w : World) (s : Scope) (bs : List Surface.Relation) (rs : List Surface.Rule) :=
  Indreln.Source.Linked (environment s) w s bs rs

abbrev finite (b : Linked w s bs rs) : Context rs.length :=
  ⟨b.ps, bs.length, b.sig, fun k => (b.clauses k).locals⟩

/-- Keep spans, requests and their order. Only the scheme is specialized. -/
def roles (m : Surface.Relation) := (m.name, m.witness, m.check, m.functions)

/-- The finite linker checks the very same rules, child occurrences and
mode descriptors. Its ordinary headers must have the specialized types.
A nullary witness needs constant fields even across numeric assignments. -/
structure Specializes (h : Relations g s ms rs) (v : h.header.Index) (b : Linked w s bs rs) : Prop where
  requests : bs.map roles = ms.map roles
  generated : Indreln.Source.generates bs = true
  layout : context h v = finite b
  target : ∀ k, (h.rule v k).member.val = (b.clauses k).head.rel.val
  fresh : ∀ x : Item b, g.Vacant (s.key x.name)
  profile :
    (Indreln.Source.witnessNames bs = [] ∧
      ∀ i j, (b.mode i j).choice = .list ∧ (b.mode i j).witness = false) ∨
    (NoModes bs ∧ Polymorphic.Fixed (Indreln.Generation.shape b.block) ∧
      ∀ ν k, (h.rule ν k).locals = (h.rule v k).locals)

/-- The original scoped operands at every admitted width. The finite
typing of a request is pointwise and needs no search program. -/
def Typed (t : Surface.Target) (h : Relations g s ms rs) (v : h.header.Index) (b : Linked w s bs rs)
    (sp : Surface.Span) (ts : Surface.Targets) : Prop :=
  selected t ts = true ∧ (h.plan (sp := sp) (ts := ts)).Judges g s ∧ Specializes h v b

namespace Context
variable {k : Nat} {A B : Context k}

def assign (e : A = B) (δ : TyEnv A.params.length) : TyEnv B.params.length :=
  (congrArg (fun c => c.params.length) e) ▸ δ

abbrev Candidates (A : Context k) (D : TypeModel) (δ : TyEnv A.params.length) :=
  Indreln.Relations D A.sig δ

def back (e : A = B) (δ : TyEnv A.params.length) :
    B.Candidates D (assign e δ) → A.Candidates D δ := by cases e; exact id

abbrev Rows (A : Context k) (D : TypeModel) (δ : TyEnv A.params.length) :=
  ∀ j, A.Candidates D δ → @Env _ _ D δ (A.locals j).types → Prop × Indreln.Fact D A.sig δ

end Context

variable {h : Relations g s ms rs}
  (u : (h.plan (sp := sp) (ts := ts)).Value (D := D)) (a : Assignment h D)

noncomputable def original : (context h a.width).Rows D a.types :=
  fun k Y ρ => (h.Enabled u a.width a.types a.dictionaries Y k ρ,
    h.result u a.width a.types a.dictionaries Y k ρ)

def instances (b : Linked w s bs rs) (M : @Model D w.frag) (δ : TyEnv b.ps.length) :
    (finite b).Rows D δ :=
  fun k Y ρ => ((b.clauses k).premise.holds M δ Y ρ, (b.clauses k).head.fact M δ ρ)

variable {b : Linked w s bs rs} (e : Specializes h a.width b)

abbrev types : TyEnv b.ps.length := Context.assign e.layout a.types

/-- Compare enabling and the complete head on *all* candidates and
local environments. Equality of least predicates alone is insufficient. -/
def Presents (M : @Model D w.frag) : Prop :=
  ∀ k, HEq (original u a k) (instances b M (types a e) k)

/-- In a source client only the named modes and checkers are callable.
A specialization is local to its assignment, including phantom slots. -/
structure Use (item : Item b) (atClient : Assignment h D) (ns : Namespace)
    (site : Demand) (p : Surface.Path) : Prop where
  same : atClient = a
  params : site.params = h.params
  sizes : site.sizes = h.header.sizes atClient.width
  type : HEq site.type item.type
  free : site.locals.finIdxOf? p.root.val = none
  resolves : ns.Resolves (components p) (s.key item.name)
  callable : match item with | .ctor .. => False | .checker .. | .fn .. => True

/-- The three existing generated-value laws use this ordered finite
presentation. They constrain no other point of the installed table. -/
def Means (C : Carriers b D) (M : @Model D w.frag) (N : Model (fragment b)) : Prop :=
  let δ := types a e
  Presents u a e M ∧
  IsLeast {Y | h.Closed u a.width a.types a.dictionaries Y}
    (Context.back e.layout a.types (Indreln.relations fun i => N _ (.rel i) δ)) ∧
  ∀ item, Meaning b C M δ item (N _ (.extra e.generated item) δ)

section Operands
open Expression
variable {ps ls : List String} {ns : Namespace} {δ : TyEnv ps.length}
  {X : Forms ps} {Γ : Ctx ps.length ls.length}

/-- Read arguments in application order from the actual scoped tree.
Only a local predicate can be the head of a recursive call. -/
noncomputable def arguments (M : @Model D g.frag) (μ : Handler X (Site.Value δ))
    (ρ : Env δ Γ) : {n : Surface.ExprNode} → {t : Ty ps.length} →
    Tree g.lookup ns ps X ls Γ n t → Option (String × List (Σ a, Val δ a))
  | _, _, .var (p := p) .. => some (p.root.val, [])
  | _, _, .paren a | _, _, .block a => arguments M μ ρ a
  | _, _, .app f x => (arguments M μ ρ f).map fun p => (p.1, p.2 ++ [⟨_, x.denote M δ μ ρ⟩])
  | _, _, _ => none

variable (k : Fin rs.length)

abbrev PremiseTree (node : Surface.ExprNode) (ty : Ty h.params.length) :=
  Tree g.lookup s.visible h.params (forms g s.visible h.params (h.header.sizes a.width) false)
    (h.site ⟨k, none⟩ a.width).locals (h.site ⟨k, none⟩ a.width).ctx node ty

variable (I : Inputs D) (A : Valuation D g) (M : @Model D w.frag)

/-- The truth of a conjunction cannot distinguish two swapped calls
of the same predicate. Match each call's typed arguments separately. -/
inductive Children : {node : Surface.ExprNode} → PremiseTree a k node .bool →
    Indreln.Premise w.frag b.sig (b.clauses k).locals.types → Prop where
  | leaf {node} {t : PremiseTree a k node .bool} {p} : Indreln.Generation.calls p = [] → Children t p
  | call {node} {t : PremiseTree a k node .bool} (atom : Indreln.Atom w.frag b.sig (b.clauses k).locals.types) :
      HEq (fun Y ρ => arguments A.plain (I.handler A a.types) (h.env a.width a.types a.dictionaries Y k ρ) t)
        (fun (_ : Indreln.Relations D b.sig (types a e)) ρ =>
          some (Indreln.Source.memberNames bs atom.rel, List.ofFn fun j =>
            (⟨_, (atom.args j).eval M (types a e) ρ⟩ : Σ a', @Val _ D (types a e) a'))) →
      Children t (.call atom)
  | both {l r : Surface.Expr} {op : Surface.Name}
      {f : PremiseTree a k (.ident ⟨op, []⟩) (.arr .bool (.arr .bool .bool))}
      {x : PremiseTree a k l.val .bool} {y : PremiseTree a k r.val .bool} {p q} :
      op.val = "&&" → Children x p → Children y q →
      Children (.binop (l := l) (op := op) (r := r) (.app (.app f x) y)) (.both p q)
  | paren {n : Surface.Expr} {t : PremiseTree a k n.val .bool} {p} :
      Children t p → Children (.paren (e := n) t) p
  | block {n : Surface.Expr} {t : PremiseTree a k n.val .bool} {p} :
      Children t p → Children (.block (e := n) t) p

noncomputable def premise (xs : (h.plan (sp := sp) (ts := ts)).Terms g s) :
    PremiseTree a k (rs.get k).premise.val .bool :=
  read (locate sp ts ms rs) (fun x => (h.site x a.width).Tree g s.visible x.expr.val)
    (fun i => (Indreln.Source.Coverage.locate_expr rfl i).symm ▸ (xs i a.width).val) ⟨k, none⟩

def Ordered (xs : (h.plan (sp := sp) (ts := ts)).Terms g s) : Prop :=
  ∀ j, Children a e j I A M (premise a j xs) (b.clauses j).premise

end Operands

/-- Evidence for one specialization of a selected source declaration.
The incoming valuation and the exact trees are shared across assignments. -/
structure Binding (t : Surface.Target) (xs : (h.plan (sp := sp) (ts := ts)).Terms g s)
    (I : Inputs w.types) (A : Valuation w.types g) (a : Assignment h w.types) (b : Linked w s bs rs) where
  active : selected t ts = true
  spec : Specializes h a.width b
  agrees : Presents (Plan.denote (fun i ν => (xs i ν).val) I A) a spec w.runtime
  ordered : Ordered a spec I A w.runtime xs
  program : Program b
  advertised : Advertised b
  compatible : w.compatibleNames (lookup b)

end Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid
