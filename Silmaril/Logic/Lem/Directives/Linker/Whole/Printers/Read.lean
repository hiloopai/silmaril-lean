module

public import Silmaril.Logic.Lem.Directives.Linker.Whole.Printers.Defs
public import Silmaril.Logic.Lem.Directives.Linker.Whole.Printers.Operands
public import Silmaril.Logic.Lem.Surface.Parser.Certificate.Equality

/-! # Matching external declarations in a composed library link -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Whole.Printers
open Core Elaboration Reconstruction

variable {t : Surface.Target} (p : Standard.Prepared t) {w v : World} (s : Scope) (pub : Publication)

def deferred? (l : Surface.Span) (d : Surface.DeclNode) : Option (Entry p s (.id w) ⟨l, d⟩ pub) := do
  let some (.ok a) := Fallback.choose t s d | none
  match found : s.pending.lookup a.a.name.val with
  | none => none
  | some sig =>
    have typed : Fallback.Typed s a.a sig a.key := by
      obtain ⟨sig', h⟩ := a.typed
      exact Option.some.inj (h.pending.symm.trans found) ▸ h
    if ok : w.lookup a.key = none ∧ w.familyAt a.key = none ∧ w.lookup (s.key a.a.name.val) = none ∧
        pub = annotateKey (s.key a.a.name.val) then
      have step : Fallback.Defers t w.frame s a.a.node pub w.frame :=
        ok.2.2.2.symm ▸ a.selected.elim fun _ next => .missing next typed ok.1 ok.2.1 ok.2.2.1 a.free
      return a.origin.symm ▸ .deferred a.a sig a.key step typed ok.1 ok.2.1
    else none

open OrderingTokens in
def ordering? (d : Surface.Decl) (k : Key) (b : SavedBody w.runtime w.lookup k) :
    Option (Entry p s (.replace w k b) d pub) :=
  match d with
  | ⟨l, .directive (.termRep .hol .function id [] (.replacement ⟨pos, .backend text⟩))⟩ => do
    let some ⟨o, spelling⟩ := recognize text | none
    let .ok ⟨key, atKey⟩ := address s.visible .function id | none
    let some ⟨c, hc⟩ := symbol w o | none
    letI := Library.Adapter.sameScheme
    if ok : (t == .hol) ∧ Declared s.visible ∧ key = constructorKey o ∧
        s.visible.constructorAt (components id) = some (constructorKey o) ∧
        locked t s.visible id (constructorKey o) = false ∧ k = constructorKey o ∧
        pub = annotateKey k ∧ b.scheme = sig.scheme then do
      let he := ok.2.2.2.2.2.2.2
      let some ⟨same⟩ := Expression.Read.same? w (he ▸ b.term) (body c) | none
      let site := ValueSite.mk (l := pos) ok.1 ok.2.1 (ok.2.2.1 ▸ atKey) ok.2.2.2.1 ok.2.2.2.2.1
      return ok.2.2.2.2.2.2.1.symm ▸ spelling.symm ▸ Entry.ordering (l := l) o c b he site ok.2.2.2.2.2.1 hc same
    else none
  | _ => none

variable {r : Rules} (c : Config t r p.types) (hr : w.rules = some r) (read : Reader p w s.visible)

def sizeParameter? (ns : Namespace) : Option (PLift (SizeParameter ns)) :=
  (annotations ns Library.Word.Symbol.nativeSize.key).attach.findSome? fun d =>
    match d with
    | ⟨.spec name none ty, mem⟩ => do
      let ⟨sig, h⟩ ← (signatureIn ns (1 + ty.body.span.stop.offset) ty).toOption
      if ok : name.val = Library.Word.Symbol.nativeSize.name ∧ sig = ⟨["a"], .nat⟩ then
        return ⟨name, ty, mem, ok.1, ok.2 ▸ h⟩
      else none
    | _ => none

def size? (l : Surface.Span) (id : Surface.Path) (e : Surface.Expr) :
    (xs : List Surface.Name) → Subject t w s id xs (.replacement e) pub →
    Option (Entry p s (.id w) ⟨l, .directive (.termRep t .function id xs (.replacement e))⟩ pub)
  | [], a =>
    letI := Library.Adapter.sameScheme
    if ok : a.key = Library.Word.Symbol.nativeSize.key ∧ a.sig = Library.Word.Symbol.nativeSize.scheme ∧
        Library.Word.Template.read [] (.replacement e) = some (Library.Word.Symbol.nativeSize.template t) then do
      let some ⟨param⟩ := sizeParameter? s.visible | none
      let some ⟨shape, same⟩ := Size.read e.val | none
      return .size a ok.1 ok.2.1 ok.2.2 param shape same
    else none
  | _ :: _, _ => none

def unsigned? (l : Surface.Span) (id : Surface.Path) (e : Surface.Expr) (o : Library.Word.Shift) :
    (xs : List Surface.Name) → Subject t w s id xs (.replacement e) pub →
    Option (Entry p s (.id w) ⟨l, .directive (.termRep t .function id xs (.replacement e))⟩ pub)
  | [x,y], a => do
    let sym := Unsigned.symbol o
    let some ⟨u, same⟩ := Unsigned.read e.val | none
    letI := Library.Adapter.sameScheme
    if h : t = .isabelle ∧ a.key = sym.key ∧ a.sig = sym.scheme ∧
        Library.Word.Template.read [x,y] (.replacement e) = some (sym.template t) ∧ u.Slots x.val y.val then do
      return .unsigned a o h.1 h.2.1 h.2.2.1 h.2.2.2.1 u h.2.2.2.2 same
    else none
  | _, _ => none

def identity? (d : Surface.Decl) : Option (Entry p s (.id w) d pub) :=
  match d with
  | ⟨_, .backendModules .openImport ts names⟩ =>
    if ok : selected t ts ∧ Imports t s.path names pub then some (.imports ok.1 ok.2) else none
  | ⟨l, .directive (.typeRep dst id ps ty)⟩ =>
    if on : t = dst then do
      let some a := type? t s id ps ty.val pub | none
      some (on ▸ Entry.carrier (l := l) (ty := ty) a)
    else none
  | ⟨l, .directive (.termRep dst .function id [] (.operator fx text))⟩ => do
    let some a := subject? c hr s pub l id [] (.operator fx text) | none
    if ok : t = dst ∧ text ≠ "" ∧ 2 ≤ arity a.sig.body then
      return ok.1 ▸ Entry.operator (l := l) a ok.2.1 ok.2.2
    else none
  | ⟨l, .directive (.termRep dst .function id xs (.replacement e))⟩ =>
    if on : t = dst then do
      let some a := subject? c hr s pub l id xs (.replacement e) | none
      if a.key == Library.Word.Symbol.nativeSize.key then
        return on ▸ (← size? p s pub l id e xs a)
      if a.key.dropLast == ["BitwiseCompatibility"] then
        if let some (.compat32 (.shift o)) := Library.Word.find? .isabelle a.key then
          return on ▸ (← unsigned? p s pub l id e o xs a)
      let .ok ⟨q, eq⟩ := External.splitPrefix l (locals xs).length a.sig | none
      let u ← operand? read q.params (locals xs) q.domains c.fuel e (some q.result)
      let v ← expect _ _ _ q.result u
      return on ▸ Entry.printer (l := l) a q eq v
    else none
  | ⟨l, .value (.inline .all b)⟩ => deferred? p s pub l (.value (.inline .all b))
  | _ => none

def entry? (d : Surface.Decl) (f : Extension w v) : Option (Entry p s f d pub) :=
  match f with
  | .id _ => identity? p s pub c hr read d
  | .replace _ k b => ordering? p s pub d k b
  | _ => none

def candidate (inc : Component p.rules r p.types) (hooks : Hooks (some r) p.types) (fuel : Nat)
    (hd : w.types = p.types) (d : Surface.Decl) (f : Extension w v) : Option (Entry p s f d pub) :=
  let cfg : Config t r p.types :=
    {selected := inc.rules.1.symm, classes := some (p.classes.trans inc), hooks, fuel}
  let base := Expression.Read.Combined.Guarded.expressionsWith p inc fuel hooks
  let ops : Reader p w s.visible := ⟨hd.symm ▸ p.sets, cfg.bodies w hr hd s.visible, base.expression w hr hd s.visible⟩
  entry? p s pub cfg hr ops d f

def reader (inc : Component p.rules r p.types) (hooks : Hooks (some r) p.types := p.adapter r inc)
    (fuel := 256) : Whole.InstallReaderAt (law p) (some r) p.types :=
  fun {w s d pub} hr hd i =>
    match candidate p s pub hr inc hooks fuel hd d i.extension with
    | none => none
    | some a =>
      if here : s.remaining.head? = some d then
        have ht : w.rules.map Rules.target = some t := by rw [hr, Option.map_some, ← inc.rules.1]; rfl
        some ⟨certificate a hd ht i.justified here, a, hd, ht, i.justified, here, rfl⟩
      else none

theorem reader_iff (inc : Component p.rules r p.types) (hooks : Hooks (some r) p.types) (fuel : Nat)
    (hd : w.types = p.types) {d} (i : CheckedInstallation w s d pub) :
    (reader p inc hooks fuel hr hd i).isSome ↔
      (candidate p s pub hr inc hooks fuel hd d i.extension).isSome ∧ s.remaining.head? = some d := by
  unfold reader
  cases candidate p s pub hr inc hooks fuel hd d i.extension <;> simp

end Silmaril.Logic.Lem.Directives.Linker.Whole.Printers
