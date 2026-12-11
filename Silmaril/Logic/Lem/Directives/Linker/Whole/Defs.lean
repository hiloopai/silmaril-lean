module

public import Silmaril.Logic.Lem.Reconstruction.Whole.Read
public import Silmaril.Logic.Lem.Directives.Linker.External.Thms
public import Silmaril.Logic.Lem.Directives.Linker.Carriers.Defs
public import Silmaril.Logic.Lem.Directives.Linker.Combinators
public import Silmaril.Logic.Lem.Directives.Linker.BooleanTokens
public import Silmaril.Logic.Lem.Classes.Adapter.Defs
public import Silmaril.Logic.Lem.Library.Adapter.Defs
public import Silmaril.Logic.Lem.Elaboration.Unavailable.Defs

/-! # Whole-source contracts for non-field Lem directives -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Whole
open Core Elaboration Reconstruction

section
variable {w v : World} {s : Scope} {t : Surface.Target} {d : Surface.Decl} {pub : Publication}

abbrev Slots (w : World) (d : Surface.Decl) :=
  Fin (Whole.operands d.val).length → Σ ps, Premise w.frag ps

def empty (h : Whole.operands d.val = []) : Slots w d :=
  fun i => (i.cast (congrArg List.length h)).elim0

variable {a : External.Special t s d.val} (p : External.Inputs w.frame a)

theorem count : (Whole.operands d.val).length = p.holes.length := by
  have eq : Whole.operands d.val = a.operands := congrArg Whole.operands a.original
  rw [eq, ← p.ordered, List.length_map]

def holes : Slots w d := fun i =>
  let h := p.holes.get (i.cast (count p))
  ⟨p.params, a.locals, p.domains, h.expr.val, h.type, h.term⟩

/-- The installed symbol has the public type, or the frozen class
qualification accounts for the entire hidden dictionary prefix. -/
inductive Live (t : Surface.Target) (w : World) (ns : Namespace) (k : Key) : Scheme → Prop where
  | plain {sig c} : w.lookup k = some ⟨sig, c⟩ →
      ((w.claimSignatures ns).lookup k).any (fun u => u.2.2.isNone) → Live t w ns k sig
  | qualified {r D sig c q} (hr : w.rules = some r) (inc : Component (Classes.Adapter.rules t) r D) :
      w.lookup k = some ⟨sig, c⟩ → Classes.Adapter.Frozen (Classes.Adapter.inventory (inc.readNotes hr) ns) k sig q →
      ((w.claimSignatures ns).lookup k).map Sigma.fst = some q.plain → Live t w ns k q.plain

/-- Two ways to reserve one exact slot without changing any primitives. -/
inductive Recorded (t : Surface.Target) (s : Scope) (k : Key) :
    {w v : World} → Extension w v → Publication → Prop where
  | localSlot {w x} : s.key x = k → Recorded t s k (.id w) {metadata := [x]}
  | note {w r D n} (hr : w.rules = some r) (inc : Component (External.rules t) r D) :
      inc.notes.get? (cast (congrArg NoteType hr) n) = some k → k ∉ (show List Key from inc.readNotes hr) →
      Recorded t s k (.note w n) (annotateKey k)

/-- Contract only the added applications. Reducing under the written
RHS can discard children that the source tree must still account for. -/
def applyPrefix {n d : Nat} {F : Fragment} {Γ : Ctx n d} {b : Ty n} :
    {k : Nat} → {as : Fin k → Ty n} → Term F Γ (Ty.arrows as b) →
    ((i : Fin k) → Term F Γ (as i)) → Term F Γ b
  | 0, _, f, _ => f
  | _ + 1, _, f, xs => applyPrefix (Inline.apply f (xs 0)) (fun i => xs i.succ)

/-- Saturate just the declared formal prefix of the actual replacement.
A partial declaration retains the whole residual function type. -/
def applied {m} (q : External.Prefix m) (body : Body w.frag q.scheme) :
    Term w.frag q.domains q.result :=
  applyPrefix (Inline.subst (fun i => i.elim0) body) Term.var

def rhsSlots (ls : List String) (e : Surface.Expr)
    (q : External.Prefix ls.length) (b : Body w.frag q.scheme) : Slots w d :=
  fun _ => ⟨q.params, ls, q.domains, e.val, q.result, applied q b⟩

/-- The closed template already checks the name and targeting. Recover
the written binders of a simple binding without stripping annotations. -/
def bindingOf : Surface.DeclNode → Option (Surface.Binding Surface.Expr)
  | .value (.inline _ b) | .value (.transform _ b) | .value (.plain _ b) => some b
  | _ => none

def bare (p : Surface.Pattern) : Option String :=
  match simple p with | some (x, none) => some x.val | _ => none

def bareHead (b : Surface.Binding Surface.Expr) : Bool :=
  b.annotation.isNone && match b.head with
  | .function .. => true
  | .value p => (bare p).isSome

inductive Written (t : Surface.Target) (s : Scope) (d : Surface.Decl) (k : Key) :
    Option String → List String → Surface.Expr → Prop where
  | rep {id xs e fresh} : d.val = .directive (.termRep t .function id xs (.replacement e)) →
      TemplateAt t s d.val k fresh xs.length (curry (xs.map variablePattern) e) →
      Written t s d k fresh (xs.map (·.val)) e
  | binding {b fresh ls rhs} : bindingOf d.val = some b → bareHead b →
      (paramsOf b).map bare = ls.map some → TemplateAt t s d.val k fresh ls.length rhs →
      Written t s d k fresh ls b.body

/-- A zero-operand operator still needs the actual token's meaning. -/
def Interpreted (t : Surface.Target) (w : World) {n m : Nat} {Γ : Ctx n m} {A : Ty n}
    (e : Surface.ExprNode) (b : Term w.frag Γ A) : Prop :=
  Examples.Combinator t e A b ∨ BooleanTokens.Meaning t w.frame Γ e A b

end

inductive Header (t : Surface.Target) (s : Scope) :
    {w v : World} → Extension w v → (d : Surface.Decl) → Publication → Slots w d → Prop where
  | direct {w d pub} (h : Whole.operands d.val = []) :
      (Preserves t w.frame s d pub w.frame ∨
       (Carriers.rules t).declaration w.frame s d pub w.frame ∨
       (Unavailable.rules t).declaration w.frame s d pub w.frame) →
      Header t s (.id w) d pub (empty h)
  | libraryRename {w l ts name} : Library.Adapter.libraryModule s.path → selected t ts →
      Header t s (.id w) ⟨l, .directive (.renameModule ts name)⟩ Library.Adapter.renameSite (empty rfl)
  | sorts {w v} {f : Extension w v} {d pub} (u : External.Sorts t s d.val)
      (h : Whole.operands d.val = []) :
      Recorded t s (External.slot true u.key) f pub → Header t s f d pub (empty h)
  | special {w v} {f : Extension w v} {d pub} {a : External.Special t s d.val}
      (p : External.Inputs w.frame a) :
      Recorded t s (External.slot false a.key) f pub → Live t w s.visible a.key p.scheme →
      p.Checked → Header t s f d pub (holes p)
  | replacement {w d k ls e} (b : SavedBody w.runtime w.lookup k)
      (q : External.Prefix ls.length) (same : b.scheme = q.scheme) :
      Written t s d k none ls e →
      ((w.claimSignatures s.visible).lookup k).any (fun u => u.2.2.isNone) →
      Header t s (.replace w k b) d (annotateKey k) (rhsSlots ls e q (same ▸ b.term))
  | fresh {w d k x ls e sig} (b : Body w.frag sig) (vacant : w.lookup k = none)
      (q : External.Prefix ls.length) (same : sig = q.scheme) :
      k = s.key x → (s.pending.lookup x).all (fun a => decide (a.scheme = sig)) →
      Written t s d k (some x) ls e →
      Header t s (.add w k sig b vacant) d (templatePub k (some x)) (rhsSlots ls e q (same ▸ b))
  | operator {w d k id fx text} (b : SavedBody w.runtime w.lookup k)
      (h : Whole.operands d.val = []) :
      d.val = .directive (.termRep t .function id [] (.operator fx text)) →
      TemplateAt t s d.val k none 0 ⟨id.root.span, .backend text⟩ →
      ((w.claimSignatures s.visible).lookup k).any (fun u => u.2.2.isNone) →
      Interpreted t w (.backend text) b.term →
      Header t s (.replace w k b) d (annotateKey k) (empty h)

variable {w v : World} {s : Scope} {d : Surface.Decl} {pub : Publication} {f : Extension w v}
    {t : Surface.Target} {P : Whole.Profile} (A : Whole.Alignment P)

def plan (P : Whole.Profile) (ns : Namespace) (rows : Slots w d) : Whole.Plan d := fun i =>
  let u := rows i
  .single ⟨u.1, u.2.locals, u.2.ctx, u.2.type, P.forms w ns u.1⟩

def contract (t : Surface.Target) (P : Whole.Profile) : Whole.Contract :=
  fun {w _} f s d p a => w.rules.map Rules.target = some t ∧
    ∃ rows, Header t s f d p rows ∧ a = plan P s.visible rows

/-- The reader must recover every occurrence from the original declaration.
In particular, two occurrences of the same expression still have two slots. -/
abbrev Reading (s : Scope) (rows : Slots w d) (i : Fin (Whole.operands d.val).length) :=
  Expression.Read.Result w s.visible (A.code w s.visible (rows i).1) (A.ok w s.visible (rows i).1)
    (rows i).2.locals (rows i).2.ctx ((Whole.operands d.val).get i).val (rows i).2.term

def certificate {rows : Slots w d} (ht : w.rules.map Rules.target = some t)
    (h : Header t s f d pub rows) (rs : ∀ i, Reading A s rows i) :
    Whole.Installation (contract t P) f s d pub :=
  ⟨plan P s.visible rows, ⟨ht, rows, h, rfl⟩, fun i _ => (rs i).tree⟩

/-- Tie the emission and side conditions to the very trees in the installation. -/
def law (t : Surface.Target) : Whole.Contract.Law (contract t P) :=
  fun {_ _ f s d p} x => ∃ rows ht, ∃ h : Header t s f d p rows, ∃ rs, x = certificate A ht h rs

def profile (t : Surface.Target) (P : Whole.Profile) : Whole.Profile :=
  {P with install := contract t P}

def alignment (t : Surface.Target) : Whole.Alignment (profile t P) :=
  ⟨A.code, A.ok, law A t⟩

theorem covered {rows : Slots w d} (ht : w.rules.map Rules.target = some t)
    (h : Header t s f d pub rows) (rs : ∀ i, Reading A s rows i) :
    Whole.Covered (contract t P) f s d pub :=
  (Whole.covered_iff f).mpr ⟨certificate A ht h rs⟩

end Silmaril.Logic.Lem.Directives.Linker.Whole
