module

public import Silmaril.Logic.Lem.Directives.Readback.Defs

/-! # Check the syntax of a ground native replacement -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Readback
open Core Elaboration Standard.VerifiedTargets
variable {t : Surface.Target} {reg w fs} {b : Build t reg w fs}

local instance : DecidableEq Surface.Target := fun t u =>
  decidable_of_iff (t == u) (by cases t <;> cases u <;> simp +decide)

/-- Do not remove sites handled by the source linker or silently coalesce
two sites for a key. Inspect every returned job separately. -/
def selected (b : Build t reg w fs) : List (Site b) :=
  b.files.jobs.attach.filterMap fun
    | ⟨.install s d p, h⟩ => if e : native? d.val = some t then some ⟨s, d, p, h, e⟩ else none
    | _ => none

variable {F : Fragment} (q : Names) (I : Emitted.ImportsTable F) (cmp : F.SymbolEq)

def written? (t : Surface.Target) (names : List String) {d} :
    (e : Surface.ExprNode) → (v : Core.Linked F 0 d) → Option (PLift (Written q I t names e v))
  | .backend text, .global x =>
    if route : q.term t text x.type = some (I.name x) then
      match h : I.find (I.name x) x.type with
      | some r => (Linker.sameRef cmp r x).map fun eq => ⟨.token route (h.trans (congrArg some eq.down))⟩
      | none => none
    else none
  | .ident ⟨x, []⟩, .var i => if h : names[i.val]? = some x.val then some ⟨.arg i h⟩ else none
  | .app ⟨_, f⟩ ⟨_, x⟩, .app a b => do
    let ⟨l⟩ ← written? t names f a
    let ⟨r⟩ ← written? t names x b
    return ⟨.app l r⟩
  | .paren ⟨_, x⟩, v => (written? t names x v).map fun h => ⟨.paren h.down⟩
  | _, _ => none

def abstracts? (t : Surface.Target) (rhs : Surface.ExprNode) (names : List String) {d} :
    (xs : List Surface.Name) → (v : Core.Linked F 0 d) → Option (PLift (Abstracts q I t rhs names xs v))
  | [], v => (written? q I cmp t names rhs v).map fun h => ⟨.body h.down⟩
  | x :: xs, .lam _ v => (abstracts? t rhs (x.val :: names) xs v).map fun h => ⟨.bind h.down⟩
  | _, _ => none

def replaces? (t : Surface.Target) (ns : Namespace) (k : Key) (sig : Scheme) (v : Core.Linked F 0 0) :
    (d : Surface.DeclNode) → Option (PLift (Replaces q I t ns k sig d v))
  | .directive (.termRep dst .function id xs rep) => do
    let ⟨key, found⟩ ← (ns.resolve id.root.span (components id)).toOption
    if eq : dst = t ∧ key = k then
      match a : xs, b : rep with
      | xs, .replacement e =>
        if ok : operandsOK .function (arity sig.body) xs (.replacement e) ∧
            Linker.formalsOK ns (xs.map variablePattern) then
          (abstracts? q I cmp t e.val [] xs v).map fun h =>
            ⟨by rw [eq.1, a, b]; exact .body (eq.2 ▸ found) ok.1 ok.2 h.down⟩
        else none
      | [], .operator _ text =>
        (written? q I cmp t [] (.backend text) v).map fun h =>
          ⟨by rw [eq.1, a, b]; exact .infixOp (eq.2 ▸ found) h.down⟩
      | _, _ => none
    else none
  | _ => none

def Site.term? (s : Site b) (key : Key) (x : Ref b.world.frag 0)
    (found : b.world.lookup key = some ⟨x.scheme, x.sym⟩) (A : Ty 0) {B : Ty 0} (out : Term F Fin.elim0 B) :
    Option {u : TermUse q I b A out // u.site = s ∧ u.key = key ∧ u.ref = x} :=
  if e : x.type = A then
    (replaces? q I cmp t s.scope.visible key x.scheme out.erase s.decl.val).map fun h =>
      ⟨⟨s, key, x, found, e, h.down⟩, rfl, rfl, rfl⟩
  else none

def Site.type? (s : Site b) (A B : Ty 0) (fields : Emitted.Fields) :
    Option {u : TypeUse q b A B fields // u.site = s} :=
  match decl : s.decl.val, A with
  | .directive (.typeRep dst id xs ⟨loc, .backend text args⟩), .named c ν σ => do
    let A := Ty.named c ν σ
    let some ⟨ps, psEq⟩ := (Linker.typeFormals xs).attach | none
    let some ⟨tag, tagEq⟩ := (q.ty t text).attach | none
    if h : dst = t ∧ ps.Nodup ∧ args.map typeArg = ps.map some then
      if known : s.scope.visible.typeAt (components id) = some c ∧ c.numArity = 0 ∧
          (ps = [] ∨ ps.length = c.arity) then
        if read : A = .named c Datatype.Adapter.anchor σ ∧
            fields = tag :: (List.ofFn σ).flatMap Emitted.typeFields ∧
            Emitted.readType fields.length fields = some (B, []) then
          return ⟨⟨s, id, xs, loc, text, args, by rwa [h.1] at decl, ps, psEq, h.2.1, h.2.2,
            c, known.1, known.2.1, known.2.2, σ, read.1, tag, tagEq, read.2.1, read.2.2⟩, rfl⟩
        else none
      else none
    else none
  | _, _ => none

end Silmaril.Logic.Lem.Directives.Readback
