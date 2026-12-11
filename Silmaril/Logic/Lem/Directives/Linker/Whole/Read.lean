module

public import Silmaril.Logic.Lem.Directives.Linker.Whole.Check
public import Silmaril.Logic.Lem.Directives.Linker.Whole.Quotation

/-! # Recover installation trees with the shared Whole reader -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Whole
open Core Elaboration Reconstruction Expression

local instance : DecidableEq Surface.Target := fun t u =>
  decidable_of_iff (t == u) (by cases t <;> cases u <;> simp +decide)

variable {w v : World} {D : TypeModel} {t : Surface.Target} {r : Rules}

variable (t) (s : Scope) (d : Surface.Decl) (k : Key)

theorem template {fresh n rhs} (h : Plans t s d.val (.template k fresh n rhs)) :
    TemplateAt t s d.val k fresh n rhs := by cases d; cases h; assumption

abbrev Binders (fresh : Option String) :=
  {data : List String × Surface.Expr // Written t s d k fresh data.1 data.2}

def binding? (fresh : Option String) : Option (Binders t s d k fresh) :=
  match block : bindingOf d.val with
  | none => none
  | some b => do
    let proposal ← Linker.propose t s d.span d.val
    let ⟨.template key x n rhs, h⟩ ← proposal.toOption | none
    let ls := (paramsOf b).filterMap bare
    if ok : bareHead b ∧ (paramsOf b).map bare = ls.map some ∧ k = key ∧ fresh = x ∧ ls.length = n then
      have atSite : TemplateAt t s d.val k fresh ls.length rhs :=
        ok.2.2.1.symm ▸ ok.2.2.2.1.symm ▸ ok.2.2.2.2.symm ▸ template t s d key h
      return ⟨(ls, b.body), .binding block ok.1 ok.2.1 atSite⟩
    else none

def written? : Option (Binders t s d k none) :=
  match d with
  | ⟨_, .directive (.termRep dst .function id xs (.replacement e))⟩ => do
    let ⟨key, addr⟩ ← (address s.visible .function id).toOption
    if ok : dst = t ∧ (t == dst) ∧ key = k ∧ formalsOK s.visible (xs.map variablePattern) ∧
        locked t s.visible id k = false then
      return ⟨(xs.map (·.val), e), Written.rep (id := id) (by rw [ok.1])
        (.replacement ok.2.1 (ok.2.2.1 ▸ addr) ok.2.2.2.1 ok.2.2.2.2)⟩
    else none
  | d => binding? t s d k none

def fresh? (pub : Publication) (sig : Scheme) (b : Body w.frag sig) (vacant : w.lookup k = none) :
    Option (Offer s d pub t (.add w k sig b vacant)) := do
  let x := k.getLastD ""
  if ok : k = s.key x ∧ (s.pending.lookup x).all (fun a => decide (a.scheme = sig)) ∧
      pub = templatePub k (some x) then
    let ⟨(ls, _), h⟩ ← binding? t s d k (some x)
    let ⟨q, eq⟩ ← (External.splitPrefix d.span ls.length sig).toOption
    return ⟨_, ok.2.2.symm ▸ Header.fresh b vacant q eq.symm ok.1 ok.2.1 h⟩
  else none

def operator? (b : SavedBody w.runtime w.lookup k)
    (plain : ((w.claimSignatures s.visible).lookup k).any (fun u => u.2.2.isNone)) :
    Option (Offer s d (annotateKey k) t (.replace w k b)) :=
  match d with
  | ⟨_, .directive (.termRep dst .function id [] (.operator fx text))⟩ => do
    let ⟨key, addr⟩ ← (address s.visible .function id).toOption
    if ok : dst = t ∧ (t == dst) ∧ key = k ∧ locked t s.visible id k = false then
      let ⟨q, eq⟩ ← Quote.check t text b.term
      return ⟨_, Header.operator (id := id) (fx := fx) b rfl (by rw [ok.1])
        (.infixName ok.2.1 (ok.2.2.1 ▸ addr) ok.2.2.2) plain (eq ▸ q.interpreted)⟩
    else none
  | _ => none

def replacement? (pub : Publication) (b : SavedBody w.runtime w.lookup k) :
    Option (Offer s d pub t (.replace w k b)) := do
  if ok : pub = annotateKey k ∧ ((w.claimSignatures s.visible).lookup k).any (fun u => u.2.2.isNone) then
    if let some o := operator? t s d k b ok.2 then return ok.1.symm ▸ o
    let ⟨(ls, _), h⟩ ← written? t s d k
    let ⟨q, eq⟩ ← (External.splitPrefix d.span ls.length b.scheme).toOption
    return ⟨_, ok.1.symm ▸ Header.replacement b q eq.symm h ok.2⟩
  else none

variable {t}

def offer? (c : Config t r D) (hr : w.rules = some r) (hd : w.types = D) (s : Scope) (d : Surface.Decl)
    (pub : Publication) (f : Extension w v) : Option (Offer s d pub t f) :=
  match f with
  | .id _ => direct? c hd s d pub <|> external? c hr hd s d pub (.id w)
  | .note _ n => external? c hr hd s d pub (.note w n)
  | .replace _ k b => replacement? t s d k pub b
  | .add _ k sig u h none => fresh? t s d k pub sig u h
  | _ => none

variable {P : Whole.Profile} (A : Whole.Alignment P) {s : Scope} {d : Surface.Decl} {pub : Publication}

/-- Can be reused with a richer expression profile. No tree or
successful interpretation of a foreign printer is postulated. -/
def certify? (ht : w.rules.map Rules.target = some t)
    (read : ∀ ps, Read.Reader w s.visible (A.code w s.visible ps) (A.ok w s.visible ps))
    {f : Extension w v} (o : Offer s d pub t f) :
    Option (PLift (∃ x : Whole.Installation (contract t P) f s d pub, law A t x)) :=
  (Read.children? (A := Reading A s o.val) fun i =>
    let p := o.val i
    read p.1 p.2.locals p.2.ctx ((Whole.operands d.val).get i).val p.2.term).map fun rs =>
      ⟨certificate A ht o.property rs, o.val, ht, o.property, rs, rfl⟩

/-- The installation callback can be used by `Whole.ReaderAt.union`
without changing the caller's expression reader. -/
def reader (c : Config t r D)
    (read : ∀ w : World, w.rules = some r → w.types = D → ∀ ns ps,
      Read.Reader w ns (A.code w ns ps) (A.ok w ns ps)) :
    Whole.ReaderAt (alignment A t) (some r) D where
  expression := read
  install {w s d pub} hr hd i := (offer? c hr hd s d pub i.extension).bind
    (certify? A (by rw [hr, Option.map_some, c.selected]) (read w hr hd s.visible))

/-- The built-in operand language combines ordinary expressions,
selected inline uses and the supplied quotation interpretations. -/
def source (t : Surface.Target) : Whole.Profile :=
  { Whole.Profile.ordinary with forms := fun w ns ps => (Read.Inline.Form w t ns ps).sum (Quote.Form w t ps) }

def handlers (t : Surface.Target) : Whole.Alignment (source t) where
  code w ns ps := Handler.sum (X := Read.Inline.Form w t ns ps) (Y := Quote.Form w t ps) Read.Inline.code Quote.code
  ok w ns ps := Condition.sum (X := Read.Inline.Form w t ns ps) (Y := Quote.Form w t ps) Read.Inline.ready Quote.ready
  install := Whole.Alignment.ordinary.install

def expression (t : Surface.Target) (w : World) (ns : Namespace) (go : Bodies w ns) (ps : List String) :
    Read.Reader w ns ((handlers t).code w ns ps) ((handlers t).ok w ns ps) :=
  let proposals := (Read.Inline.proposer t (go ps)).sum (Quote.proposer w t)
  fun ls Γ e _ u => Read.read w ns _ _ proposals.step (Read.depth e) ls Γ e u

def builtin (c : Config t r D) : Whole.ReaderAt (alignment (handlers t) t) (some r) D :=
  reader (handlers t) c fun w hr hd ns => expression t w ns (c.bodies w hr hd ns)

end Silmaril.Logic.Lem.Directives.Linker.Whole
