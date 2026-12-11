module

public import Silmaril.Logic.Lem.Reconstruction.Language.Groups.Members
public import Silmaril.Logic.Lem.Pattern.Linker.Declaration.Defs
public import Silmaril.Logic.Lem.Indreln.Source.Coverage.Slots.Thms
public import Silmaril.Logic.Lem.Indreln.Source.Positive.Defs
public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Thms
public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Polymorphic.Defs

/-! # Original operands of simultaneous Lem declarations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Groups
open Core Elaboration
open Pattern (Locals)
open Indreln.Source (annotation localNames memberNames)

abbrev Binding := Surface.Binding Surface.Expr
variable {s : Scope} {g : Store} {ps : List String} {sp : Surface.Span} {ts : Surface.Targets}

/-- No pattern variable is in scope in the initializer. Every exported
projection has the same rigid parameters, including phantom parameters. -/
structure Destructure (g : Store) (s : Scope) (ts : Surface.Targets) (b : Binding) where
  params : List String
  rigid : params.Nodup
  type : Ty params.length
  src : Surface.Pattern
  original : Pattern.Linker.lhs? s.visible (.value (.plain ts b)) = some (src, annotate b.annotation b.body)
  annotation : ∀ t ∈ b.annotation, Patterns.Annotation s.visible params [] t type
  bound : Locals params.length
  pat : Patterns.Binds s.visible params [] src type bound [] g.values g.ordinary
  arities : Pattern.TupleArity.Consistent (Pattern.TupleArity.ofPattern src)
  fresh : ∀ i, g.Vacant (s.key (bound.get i).1)
  fits : ∀ i, Members.Promised g s (fun j => (bound.get j).1) i (.plain (ps := params) bound.ctx)

namespace Destructure
variable {b : Binding} (h : Destructure g s ts b)

def publication : Publication := {values := h.bound.map Prod.fst}
def publish : Store := g.add (List.ofFn fun i => (Pattern.Linker.key s h.bound i, Pattern.Linker.scheme h.bound i))
def plan : Plan ⟨sp, .value (.plain ts b)⟩ :=
  fun _ => .single {params := h.params, locals := [], ctx := Fin.elim0, type := h.type}

end Destructure

/-- Push implicit dictionaries in declaration order. -/
def push {n} (l : Locals n) : Locals n → Locals n
  | [] => l
  | d :: ds => push (d :: l) ds

/-- Index clauses by occurrence. A bijection and strict order in each
fiber retain interleavings and duplicates, even at identical source spans. -/
structure Rows (bs : List Binding) where
  names : List String
  names_eq : names = (bs.map fun b => match b.head with | .function x _ => x.val | .value _ => "").eraseDups
  nonempty : names ≠ []
  count : Fin names.length → Nat
  arms : Fin names.length → Pattern.Expression.Rows
  pos : ((i : Fin names.length) × Fin (arms i).length) ≃ Fin bs.length
  order : ∀ i, StrictMono (fun j => pos ⟨i, j⟩)
  original : ∀ i j, let b := bs.get (pos ⟨i, j⟩)
    ∃ x p rest, b.head = .function x (p :: rest) ∧ x.val = names.get i ∧
      rest.length = count i ∧ (arms i).get j = (Pattern.Expression.params p rest, b.body)

variable {bs : List Binding} (r : Rows bs)

abbrev Rows.Slot := (i : Fin r.names.length) × Fin (r.arms i).length

def Rows.locate : Fin (Whole.operands (.value (.recursive ts bs))).length ≃ r.Slot :=
  (finCongr (List.length_map ..)).trans r.pos.symm

def Rows.outer (a : Members ps r.names.length) (v : a.Index) : Locals ps.length :=
  push (Pattern.Linker.locals r.names (a.types v)).val (a.dicts v)

/-- Each parameter row is typed against its member's complete arrow.
All recursive names are local monotypes at the same assignment. -/
structure Recursive (g : Store) (s : Scope) (bs : List Binding) where
  rows : Rows bs
  params : List String
  rigid : params.Nodup
  header : Members params rows.names.length
  fresh : ∀ i, g.Vacant (s.key (rows.names.get i))
  fits : ∀ i, header.Promised g s rows.names.get i
  inputs : ∀ (_ : header.Index) i, Ctx params.length (rows.count i + 1)
  result : header.Index → Fin rows.names.length → Ty params.length
  arrow : ∀ v i, header.types v i = Ty.arrows (inputs v i) (result v i)
  patterns : ∀ v i, Patterns.Arms s.visible params (header.sizes v) (rows.outer header v)
    (Pattern.Expression.packed (inputs v i)) (rows.arms i) g.values g.ordinary
  annotation : ∀ v i j t, (bs.get (rows.pos ⟨i, j⟩)).annotation = some t →
    Patterns.Annotation s.visible params (header.sizes v) t (result v i)

namespace Recursive
variable (h : Recursive g s bs)

def site (x : h.rows.Slot) (v : h.header.Index) : Demand :=
  let q := (h.patterns v x.1).sites (h.result v x.1) x.2
  ⟨h.params, q.locals, q.ctx, q.type, h.header.sizes v, false⟩

def plan : Plan ⟨sp, .value (.recursive ts bs)⟩ :=
  fun i => ⟨h.header.Index, h.header.populated, h.site (h.rows.locate i)⟩

end Recursive

/-- Candidate predicates and rule variables are open in the premise
*and* all arguments of the conclusion. -/
structure RuleHead (ns : Namespace) (ps : List String) (sizes : List (String × Nat))
    (ms : List Surface.Relation) (r : Surface.Rule) (σ : Indreln.Signature ps.length ms.length) where
  locals : Ctx ps.length (localNames r).length
  distinct : (Indreln.Source.Positive.names ms r).Nodup
  annotations : ∀ i t, annotation r i = some t → Patterns.Annotation ns ps sizes t (locals i)
  member : Fin ms.length
  target : r.relation.val = memberNames ms member
  arity : r.args.length = (σ member).arity

structure Relations (g : Store) (s : Scope) (ms : List Surface.Relation) (rs : List Surface.Rule) where
  nonempty : ms ≠ []
  distinct : (ms.map (·.name.val)).Nodup
  labels : (rs.map (·.name.val)).Nodup
  params : List String
  rigid : params.Nodup
  header : Members params ms.length
  fresh : ∀ i, g.Vacant (s.key (memberNames ms i))
  fits : ∀ i, s.promised (memberNames ms i) → header.Promised g s (memberNames ms) i
  typed : ∀ i, header.Written g s i (ms.get i).scheme
  sig : header.Index → Indreln.Signature params.length ms.length
  predicate : ∀ v i, header.types v i = Indreln.predicateTypes (sig v) i
  rule : ∀ v k, RuleHead s.visible params (header.sizes v) ms (rs.get k) (sig v)
  covers : ∀ v i, ∃ k, (rule v k).member = i

namespace Relations
open Indreln.Source.Coverage (Slot)
variable {ms : List Surface.Relation} {rs : List Surface.Rule} (h : Relations g s ms rs)

def outer (v : h.header.Index) (k : Fin rs.length) : Locals h.params.length :=
  let ns := Indreln.Source.Positive.names ms (rs.get k)
  push (Pattern.Linker.locals ns (Indreln.Source.Positive.ctx (h.sig v) (h.rule v k).locals)).val
    (h.header.dicts v)

def required (v : h.header.Index) : Slot rs → Ty h.params.length
  | ⟨_, none⟩ => .bool
  | ⟨k, some j⟩ => ((h.sig v) (h.rule v k).member).types (j.cast (h.rule v k).arity)

def site (x : Slot rs) (v : h.header.Index) : Demand :=
  let l := h.outer v x.1
  ⟨h.params, l.map Prod.fst, (Pattern.Linker.scope l).val, h.required v x, h.header.sizes v, false⟩

def plan : Plan ⟨sp, .relations ts ms rs⟩ :=
  fun i => ⟨h.header.Index, h.header.populated, h.site (Indreln.Source.Coverage.locate rfl i)⟩

end Relations

namespace Relations
open Indreln.Source (Ordinary Spine Request)
open Indreln.Source.Adapter (witnessName named bundleTy maybeTy modeCarrier)
variable {ms : List Surface.Relation} {rs : List Surface.Rule} (h : Relations g s ms rs)

/-- The witness fields follow *occurrences* of saturated predicate
applications in a finite conjunction. Open least-predicate rules
without generation requests need no such decomposition. -/
inductive Calls (σ : Indreln.Signature ps.length ms.length) : Surface.ExprNode → List (Fin ms.length) → Prop where
  | guard {e} : Ordinary (List.ofFn (memberNames ms)) e → Calls σ e []
  | predicate {e args i} : Spine e (memberNames ms i) args → args.length = (σ i).arity →
      (∀ x ∈ args, Ordinary (List.ofFn (memberNames ms)) x.val) → Calls σ e [i]
  | both {l r op xs ys} : op.val = "&&" → Calls σ l.val xs → Calls σ r.val ys →
      Calls σ (.binop l op r) (xs ++ ys)
  | paren {x xs} : Calls σ x.val xs → Calls σ (.paren x) xs
  | block {x xs} : Calls σ x.val xs → Calls σ (.block x) xs

/-- Derive the stored fields and ordered children from the typed rule
variables and the original premise, without compiling the group. -/
def shape (v : h.header.Index) (children : Fin rs.length → List (Fin ms.length)) :
    Indreln.Generation.Shape h.params.length ms.length :=
  ⟨rs.length, fun k => ⟨(h.rule v k).member, ⟨_, (h.rule v k).locals⟩, _, (children k).get⟩⟩

/-- A nullary nominal witness cannot store a varying type parameter.
Witness-free list modes allow such locals. Search bounds, result
carriers and argument equality are realization requirements. -/
inductive Profile (v : h.header.Index) (children : Fin rs.length → List (Fin ms.length))
    (mode : ∀ i j, Request ms (h.sig v) i j) : Prop where
  | mono : h.params = [] → Profile v children mode
  | checkers : Indreln.Source.Adapter.NoModes ms →
      Indreln.Source.Adapter.Polymorphic.Fixed (h.shape v children) → Profile v children mode
  | lists : Indreln.Source.witnessNames ms = [] →
      (∀ i j, (mode i j).val.choice = .list ∧ (mode i j).val.witness = false) → Profile v children mode

structure Requests where
  requested : Indreln.Source.generates ms = true
  index : h.header.Index
  plain : h.header = .plain (Indreln.predicateTypes (h.sig index))
  dicts : h.header.dicts index = []
  children : Fin rs.length → List (Fin ms.length)
  calls : ∀ k, Calls (ms := ms) (ps := h.params) (h.sig index) (rs.get k).premise.val (children k)
  arguments : ∀ k e, e ∈ (rs.get k).args → Ordinary (List.ofFn (memberNames ms)) e.val
  checker : ∀ i, (ms.get i).check.isSome → (ms.get i).witness.isSome
  dependencies : ∀ k i, i ∈ children k →
    let parent := ms.get (h.rule index k).member
    (parent.witness.isSome → (ms.get i).witness.isSome) ∧ (parent.check.isSome → (ms.get i).check.isSome)
  mode : ∀ i j, Request ms (h.sig index) i j
  allowed : ∀ i j, (mode i j).val.witness → (ms.get i).witness.isSome
  profile : h.Profile index children mode

/-- Source roles determine every extra scheme before any search plan
or interpretation of a witness type is chosen. -/
def Requests.extra {h : Relations g s ms rs} (a : h.Requests) : List (String × Ty h.params.length) :=
  let wit := fun i => named (n := h.params.length) s.path (witnessName ms i)
  let aux := (List.finRange ms.length).flatMap fun i =>
    let args := ((h.sig a.index) i).types
    ((ms.get i).check.toList.map fun x => (x.val, Ty.arr (wit i) (maybeTy (bundleTy args)))) ++
    (List.finRange (ms.get i).functions.length).map fun j =>
      (Indreln.Source.functionName ms i j, modeCarrier (a.mode i j).val args (wit i))
  aux ++ (List.finRange rs.length).filterMap fun k =>
    let r := h.rule a.index k
    if (ms.get r.member).witness.isSome then
      some ((rs.get k).name.val ++ "_witness",
        Ty.arrows r.locals (Ty.arrows (fun j => wit ((a.children k).get j)) (wit r.member)))
    else none

inductive Exports (h : Relations g s ms rs) where
  | predicates : Indreln.Source.generates ms = false → Exports h
  | generated (a : h.Requests) :
      (ms.map (·.name.val) ++ a.extra.map Prod.fst) = (Indreln.Source.Adapter.publication s ms rs).values →
      (∀ x ∈ a.extra, g.Vacant (s.key x.1) ∧ s.available x.1) → Exports h

def Exports.publication {h : Relations g s ms rs} : h.Exports → Publication
  | .predicates _ => h.header.publication (ms.map (·.name.val))
  | .generated .. => Indreln.Source.Adapter.publication s ms rs

def Exports.publish {h : Relations g s ms rs} (a : h.Exports) : Store :=
  let pred := h.header.publish g s (memberNames ms)
  match a with
  | .predicates _ => pred
  | .generated b .. => pred.add (b.extra.map fun x => (s.key x.1, ⟨h.params.length, x.2⟩))

end Relations

/-- The enclosing rule checks every demanded expression in the incoming
store. No coverage, monotonicity or fixed-point premise enters typing. -/
inductive Rule (t : Surface.Target) (g : Store) (s : Scope) :
    (d : Surface.Decl) → Publication → Store → Plan d → Type 1 where
  | pattern {sp ts b} (h : Destructure g s ts b) : selected t ts = true →
      Rule t g s ⟨sp, .value (.plain ts b)⟩ h.publication h.publish h.plan
  | recursive {sp : Surface.Span} {ts : Surface.Targets} {bs : List Binding} (h : Recursive g s bs) : selected t ts = true →
      Rule t g s ⟨sp, .value (.recursive ts bs)⟩ (h.header.publication h.rows.names)
        (h.header.publish g s h.rows.names.get) h.plan
  | relations {sp ts ms rs} (h : Relations g s ms rs) (a : h.Exports) : selected t ts = true →
      Rule t g s ⟨sp, .relations ts ms rs⟩ a.publication a.publish h.plan

end Silmaril.Logic.Lem.Reconstruction.Language.Groups
