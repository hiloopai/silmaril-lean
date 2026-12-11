module

public import Silmaril.Logic.Lem.Directives.Linker.Whole.Printers.Headers
public import Silmaril.Logic.Lem.Directives.Linker.Whole.Printers.Size
public import Silmaril.Logic.Lem.Directives.Linker.Whole.Printers.Unsigned
public import Silmaril.Logic.Lem.Directives.Linker.Fallback.Defs

/-! # External requests, unavailable defaults and constructor replacements -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Whole.Printers
open Core Elaboration Reconstruction

variable {t : Surface.Target} (p : Standard.Prepared t) (s : Scope)

/-- This reference has a type but no value. It is admitted only at the
bare default with a selected override immediately following it. -/
inductive Deferred (w : World) (a : Fallback.Bare) (sig : Signature) (k : Key) :
    Expression.Forms sig.params where
  | ref : Fallback.Typed s a sig k → w.lookup k = none → w.familyAt k = none →
      Deferred w a sig k ⟨[], Fin.elim0, .ident a.ref, sig.result⟩ Fin.elim0

/-- Unlike a foreign request this token has an interpretation in the
preceding fragment, independent of the proposed saved body. -/
inductive Constructor (w : World) : Expression.Forms [] where
  | token (o : Ordering) (c : w.frag.Const OrderingTokens.sig.scheme) :
      w.lookup (OrderingTokens.constructorKey o) = some ⟨_, c⟩ →
      Constructor w ⟨[], Fin.elim0, .backend (OrderingTokens.token o), OrderingTokens.sig.result⟩ Fin.elim0

abbrev locals (xs : List Surface.Name) := xs.map (fun x => x.val)

/-- Here the backend ascription uses the actual name of a phantom
parameter. Check the earlier val instead of inventing a type variable. -/
def SizeParameter (ns : Namespace) : Prop :=
  ∃ name ty, Surface.DeclNode.spec name none ty ∈ annotations ns Library.Word.Symbol.nativeSize.key ∧
    name.val = Library.Word.Symbol.nativeSize.name ∧ SpecifiesIn ns ty ⟨["a"], .nat⟩

inductive Entry : {w v : World} → Extension w v → Surface.Decl → Publication → Type 1 where
  | imports {w l ts names pub} : selected t ts → Imports t s.path names pub →
      Entry (.id w) ⟨l, .backendModules .openImport ts names⟩ pub
  | carrier {w l id ps ty pub} : TypeRequest t s id ps ty.val pub →
      Entry (.id w) ⟨l, .directive (.typeRep t id ps ty)⟩ pub
  | operator {w l id fx text pub} (a : Subject t w s id [] (.operator fx text) pub) :
      text ≠ "" → 2 ≤ arity a.sig.body →
      Entry (.id w) ⟨l, .directive (.termRep t .function id [] (.operator fx text))⟩ pub
  | printer {w l id xs e pub} (a : Subject t w s id xs (.replacement e) pub)
      (q : External.Prefix (locals xs).length) : q.scheme = a.sig →
      Template p w s.visible q.params (locals xs) q.domains e.val q.result →
      Entry (.id w) ⟨l, .directive (.termRep t .function id xs (.replacement e))⟩ pub
  | size {w l id e pub} (a : Subject t w s id [] (.replacement e) pub) :
      a.key = Library.Word.Symbol.nativeSize.key → a.sig = Library.Word.Symbol.nativeSize.scheme →
      Library.Word.Template.read [] (.replacement e) = some (Library.Word.Symbol.nativeSize.template t) →
      SizeParameter s.visible → (r : Size) → r.rhs = e.val →
      Entry (.id w) ⟨l, .directive (.termRep t .function id [] (.replacement e))⟩ pub
  | unsigned {w l id x y e pub} (a : Subject t w s id [x,y] (.replacement e) pub) (o : Library.Word.Shift) :
      t = .isabelle → a.key = (Unsigned.symbol o).key → a.sig = (Unsigned.symbol o).scheme →
      Library.Word.Template.read [x,y] (.replacement e) = some ((Unsigned.symbol o).template t) →
      (u : Unsigned) → u.Slots x.val y.val → u.rhs = e.val →
      Entry (.id w) ⟨l, .directive (.termRep t .function id [x,y] (.replacement e))⟩ pub
  | deferred {w l pub} (a : Fallback.Bare) (sig : Signature) (k : Key) :
      Fallback.Defers t w.frame s a.node pub w.frame → Fallback.Typed s a sig k →
      w.lookup k = none → w.familyAt k = none → Entry (.id w) ⟨l, a.node⟩ pub
  | ordering {w l id pos k} (o : Ordering) (c : w.frag.Const OrderingTokens.sig.scheme)
      (u : SavedBody w.runtime w.lookup k) (eq : u.scheme = OrderingTokens.sig.scheme) :
      OrderingTokens.ValueSite t s (.directive (.termRep .hol .function id []
        (.replacement ⟨pos, .backend (OrderingTokens.token o)⟩))) o →
      k = OrderingTokens.constructorKey o → w.lookup (OrderingTokens.constructorKey o) = some ⟨_, c⟩ →
      eq ▸ u.term = OrderingTokens.body c →
      Entry (.replace w k u) ⟨l, .directive (.termRep .hol .function id []
        (.replacement ⟨pos, .backend (OrderingTokens.token o)⟩))⟩ (annotateKey k)

variable {p s} {w v : World} {f : Extension w v} {d : Surface.Decl} {pub : Publication}

abbrev Operand (w : World) (s : Scope) (e : Surface.ExprNode) :=
  Σ c : Whole.Context, c.Tree w s.visible e

def onlyOperand {e : Surface.Expr} (x : Operand w s e.val) (i : Fin 1) :
    Operand w s ([e].get i).val := by rw [Fin.eq_zero i]; exact x

def Entry.operand : Entry p s f d pub → (i : Fin (Whole.operands d.val).length) →
    Operand w s ((Whole.operands d.val).get i).val
  | .imports .. | .carrier .. | .operator .. => fun i => Fin.elim0 i
  | .printer (xs := xs) (e := e) _ q _ u => onlyOperand (e := e)
      ⟨⟨q.params, locals xs, q.domains, q.result, Form p w s.visible q.params u.needs⟩, u.tree⟩
  | .size (e := e) _ _ _ _ _ r same =>
    let u := r.body p w s.visible
    onlyOperand (e := e) ⟨⟨["a"], [], Fin.elim0, .nat, Form p w s.visible ["a"] u.needs⟩, same ▸ u.tree⟩
  | .unsigned (x := x) (y := y) (e := e) _ _ _ _ _ _ u slots same =>
    let b := u.body p w s.visible slots
    onlyOperand (e := e) ⟨⟨[], [x.val,y.val], fun _ => Unsigned.word, Unsigned.word,
      Form p w s.visible [] b.needs⟩, same ▸ b.tree⟩
  | .deferred a sig k _ typed hv hf => onlyOperand (e := a.binding.body)
      ⟨⟨sig.params, [], Fin.elim0, sig.result, Deferred s w a sig k⟩, .form (.ref typed hv hf) fun i => i.elim0⟩
  | .ordering (pos := l) o c _ _ _ _ found _ => onlyOperand (e := ⟨l, .backend (OrderingTokens.token o)⟩)
      ⟨⟨[], [], Fin.elim0, OrderingTokens.sig.result, Constructor w⟩, .form (.token o c found) fun i => i.elim0⟩

def Entry.plan (a : Entry p s f d pub) : Whole.Plan d := fun i => .single (a.operand i).1

def contract (p : Standard.Prepared t) : Whole.Contract :=
  fun {w v} f s d pub plan =>
    w.types = p.types ∧ w.rules.map Rules.target = some t ∧ Authorized w v s d pub ∧
    s.remaining.head? = some d ∧ ∃ a : Entry p s f d pub, plan = a.plan

def certificate (a : Entry p s f d pub) (hd : w.types = p.types) (ht : w.rules.map Rules.target = some t)
    (auth : Authorized w v s d pub) (here : s.remaining.head? = some d) :
    Whole.Installation (contract p) f s d pub :=
  ⟨a.plan, ⟨hd, ht, auth, here, a, rfl⟩, fun i _ => (a.operand i).2⟩

/-- Recover the very tree and its obligations, including both global
vacancy and original place for an unavailable reference. -/
def law (p : Standard.Prepared t) : Whole.Contract.Law (contract p) :=
  fun {_ _ f s d pub} x => ∃ a : Entry p s f d pub, ∃ hd ht auth here, x = certificate a hd ht auth here

end Silmaril.Logic.Lem.Directives.Linker.Whole.Printers
