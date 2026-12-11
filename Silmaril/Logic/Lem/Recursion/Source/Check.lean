module

public import Silmaril.Logic.Lem.Recursion.Source.Expression

/-! # Checking a selected recursive function group -/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion.Source

open Core
open Elaboration (Check reject Scope World)

variable {ps : List String}

def member (w : World) (s : Scope) (span : Surface.Span) (xs : List String) (i : Fin xs.length)
    (ps : List String := []) : Check (Member w s xs i ps) :=
  let x := xs.get i
  match spec : s.pending.lookup x with
  | some ⟨params, .arr a b⟩ =>
    match fresh : w.lookup (s.key x) with
    | some _ => reject span s!"duplicate global identity {repr (s.key x)}"
    | none =>
      if ok : (x ∉ s.defined ∧ x ∉ s.aliases) ∧ index s xs (s.key x) = some i ∧
          s.visible.values.lookup x = some (s.key x) then
        if eq : params = ps then
          let m : Member w s xs i params := ⟨a, b, spec, fresh, ok.1, ok.2.1, ok.2.2⟩
          .ok (eq ▸ m)
        else reject span s!"inconsistent recursive signature parameters for {repr x}"
      else reject span s!"conflicting recursive name {repr x}"
  | _ => reject span s!"expected an arrow signature for {repr x}"

def header (w : World) (s : Scope) (span : Surface.Span) (bs : List Binding)
    (ps : List String := []) : Check (Header w s bs ps) :=
  let xs := (bs.map name).eraseDups
  if h : xs ≠ [] then do
    let slots ← Elaboration.gather (fun i => member w s span xs i ps)
    return ⟨xs, h, fun _ hb => List.mem_eraseDups.mpr (List.mem_map_of_mem hb), slots⟩
  else reject span "empty recursive group"

def pattern (ns : Elaboration.Namespace) : Nat → (p : Surface.Pattern) → (a : Ty ps.length) →
    Check {r : Pattern a // r.Reads ns p.val}
  | 0, p, _ => reject p.span "pattern depth exhausted"
  | fuel + 1, ⟨_, .paren p⟩, a => do
    let ⟨r, h⟩ ← pattern ns fuel p a
    return ⟨r, .paren h⟩
  | fuel + 1, ⟨_, .typed p ty⟩, a => do
    let ⟨b, hb⟩ ← Elaboration.lowerTypeIn ns ps fuel ty
    if e : b = a then
      let ⟨r, h⟩ ← pattern ns fuel p a
      return ⟨r, .typed (e ▸ hb) h⟩
    else reject ty.span "pattern type mismatch"
  | _ + 1, ⟨_, .lit (.num text 0)⟩, .nat => .ok ⟨.zero, .zero text⟩
  | _ + 1, ⟨_, .add x 1⟩, .nat => .ok ⟨.succ x.val, .succ x⟩
  | _ + 1, ⟨_, .list []⟩, .list _ => .ok ⟨.nil, .nil⟩
  | _ + 1, ⟨span, .cons h t⟩, .list _ =>
    match eh : Elaboration.simple h, et : Elaboration.simple t with
    | some (x, none), some (y, none) =>
      if ne : x.val ≠ y.val then .ok ⟨.cons x.val y.val, .cons eh et ne⟩
      else reject span "duplicate cons binder"
    | _, _ => reject span "expected a head and tail variable"
  | _ + 1, p, _ => reject p.span "expected a zero, successor, nil or cons pattern"

def head (ns : Elaboration.Namespace) (fuel : Nat) (src : Binding) (a : Ty ps.length) : Check {p : Pattern a // p.Head ns src} :=
  match e : src.head with
  | .function x [arg] => do
    let ⟨p, h⟩ ← pattern ns fuel arg a
    return ⟨p, x, arg, e, h⟩
  | _ => reject src.body.span "expected a unary function clause"

variable {w : World} {s : Scope} {bs : List Binding} {a : Ty ps.length}

abbrev Reader (h : Header w s bs ps) :=
  Nat → (ls : List String) → (Γ : Ctx ps.length ls.length) → (e : Surface.Expr) → (b : Ty ps.length) →
    Check (Expression h ls Γ e.val b)

def row (h : Header w s bs ps) (fuel : Nat) (src : Binding) (p : Pattern a) (hp : p.Head s.visible src)
    (b : Ty ps.length) (read : Reader h := expression h) : Check (Row h src p b) := do
  let e := Elaboration.annotate src.annotation src.body
  let ⟨rhs, body, proof⟩ ← read fuel p.locals p.ctx e b
  if ok : ∀ x ∈ p.locals, s.visible.constructorAt [x] = none then
    return ⟨hp, ok, rhs, body, proof⟩
  else reject e.span "constructor used in place of a pattern variable"

def pairWith (h : Header w s bs ps) (read : Reader h) (fuel : Nat) (span : Surface.Span) (b : Ty ps.length) (z t : Binding) :
    (a : Ty ps.length) → {p : Pattern a // p.Head s.visible z} → {p : Pattern a // p.Head s.visible t} →
    Check {r : Rules w.frag h.sig a b // List.Forall₂ (Corresponds h) [z, t] r.clauses}
  | .nat, ⟨.zero, hz⟩, ⟨.succ x, ht⟩ => do
    let u ← row h fuel z .zero hz b
    let v ← row h fuel t (.succ x) ht b read
    return ⟨.nat u.body v.body, .cons ⟨_, u, rfl⟩ (.cons ⟨_, v, rfl⟩ .nil)⟩
  | .list a, ⟨.nil, hz⟩, ⟨.cons x y, ht⟩ => do
    let u ← row h fuel z (.nil (a := a)) hz b
    let v ← row h fuel t (.cons (a := a) x y) ht b
    return ⟨.list u.body v.body, .cons ⟨_, u, rfl⟩ (.cons ⟨_, v, rfl⟩ .nil)⟩
  | _, _, _ => reject span "expected a base clause and a step clause"

def pair (h : Header w s bs ps) := pairWith h (expression h)

def resultType (ns : Elaboration.Namespace) (b : Ty ps.length) (fuel : Nat) :
    (ann : Option Surface.Ty) → Check { _v : Unit // ∀ t ∈ ann, Elaboration.TypeIn ns ps t.val b}
  | none => .ok ⟨(), by simp⟩
  | some t => do
    let ⟨a, ha⟩ ← Elaboration.lowerTypeIn ns ps fuel t
    if eq : a = b then return ⟨(), by simpa [← eq] using ha⟩
    else reject t.span "recursive result annotation mismatch"

/-- Treat the outer case split as the recursive declaration's pattern
matrix. The rule supplies its own coverage and first-match proof. Apply
expression reservations to the scrutinee and both right-hand sides. -/
def checkCases (h : Header w s bs ps) (fuel : Nat) (src : Binding) (a b : Ty ps.length) :
    Check (Cases h src a b) := do
  let span := src.body.span
  match fn : src.head, tree : src.body.val with
  | .function n [p], .cases (some e) [(z, u), (c, v)] =>
    if reserved (w := w) (s := s) e.val then
      reject span "reserved expression in recursive body"
    let ⟨(param, dom), hp⟩ ← Elaboration.domainIn s.visible fuel ps p (some (.list a))
    if eq : dom = .list a then
      match var : e.val with
      | .ident ⟨x, []⟩ =>
        let hz ← pattern s.visible fuel z (.list a)
        let hc ← pattern s.visible fuel c (.list a)
        let build := fun (z c : Surface.Pattern) (u v : Surface.Expr) (rev : Bool)
            (ordered : src.body.val = .cases (some e) (if rev then [(c, v), (z, u)] else [(z, u), (c, v)]))
            (hd tl : String) (nil : Pattern.Reads s.visible z.val (.nil (a := a)))
            (cons : Pattern.Reads s.visible c.val (.cons (a := a) hd tl)) => show Check (Cases h src a b) from do
          if ok : x.val = param ∧ hd ≠ tl ∧
              ∀ y ∈ [param, hd, tl], s.visible.constructorAt [y] = none then
            let ann ← resultType s.visible b fuel src.annotation
            let l ← expression h fuel [param] (one (.list a)) u b
            let r ← expression h fuel [tl, hd, param] (stepCtx a) v b
            return ⟨param, hd, tl, u, v, ⟨n, p, fn, eq ▸ hp⟩, ann.property, ok.2.2, ok.2.1,
              rev, ⟨e, x, z, c, ordered, var, ok.1, nil, cons⟩, l, r⟩
          else reject span "expected a match on the argument with valid list binders"
        match hz, hc with
        | ⟨.nil, hz⟩, ⟨.cons hd tl, hc⟩ => build z c u v false tree hd tl hz hc
        | ⟨.cons hd tl, hz⟩, ⟨.nil, hc⟩ => build c z v u true tree hd tl hc hz
        | _, _ => reject span "expected one nil and one cons in recursive match"
      | _ => reject span "expected a match on the argument"
    else reject p.span "recursive parameter annotation mismatch"
  | _, _ => reject span "expected exactly two clauses or an exhaustive unary list match"

/-- A single variable clause binds exactly the original input. -/
def plain (h : Header w s bs ps) (fuel : Nat) (a b : Ty ps.length) (src : Binding) :
    Check {r : Rules w.frag h.sig a b // Rows h [src] r} :=
  match fn : src.head with
  | .function n [p] => do
    let ⟨(x, dom), hp⟩ ← Elaboration.domainIn s.visible fuel ps p (some a)
    if eq : dom = a then
      let v ← row h fuel src (.bind (a := a) x) ⟨n, p, fn, .bind (eq ▸ hp)⟩ b
      return ⟨.plain v.body, .inl (.inl (.cons ⟨_, v, rfl⟩ .nil))⟩
    else reject p.span "recursive parameter annotation mismatch"
  | _ => reject src.body.span "expected one input variable in a helper"

def rules (h : Header w s bs ps) (fuel : Nat) (span : Surface.Span) (a b : Ty ps.length)
    (clauses : List Binding) (read : Reader h := expression h) :
    Check {r : Rules w.frag h.sig a b // Rows h clauses r} :=
  match clauses with
  | [z, t] => do
    let zp ← head s.visible fuel z a
    let tp ← head s.visible fuel t a
    if zp.val matches .cons .. then
      let ⟨r, hr⟩ ← pairWith h read fuel span b t z a tp zp
      return ⟨r, .inl (.inr hr)⟩
    else
      let ⟨r, hr⟩ ← pairWith h read fuel span b z t a zp tp
      return ⟨r, .inl (.inl hr)⟩
  | [src] => match a with
    | .list u => do
      if !(src.body.val matches .cases ..) then return ← plain h fuel (.list u) b src
      let c ← checkCases h fuel src u b
      return ⟨c.rules, .inr ⟨src, u, rfl, c, rfl, rfl⟩⟩
    | _ => reject span "expected two clauses per function"
  | _ => reject span "expected exactly two clauses per function"

/-- Low-level checking with *fixed canonical* natural and list patterns.
The caller must have resolved any overloading. Use `check` on source. -/
def admitIn (ps : List String) (w : World) (s : Scope) (fuel : Nat) (span : Surface.Span) (bs : List Binding)
    (read : (h : Header w s bs ps) → Reader h := expression) :
    Check (Accepted w s bs ps) := do
  let h ← header w s span bs ps
  let rows ← Elaboration.gather fun i => rules h fuel span (h.sig.dom i) (h.sig.cod i) (h.bindings i) (read h)
  let g : Group w.frag h.sig := ⟨fun i => (rows i).val⟩
  if checked : g.ranked = true then
    return ⟨h, g, fun i => (rows i).property, checked⟩
  else reject span "cannot prove a decrease on every recursive call"

/-- The monomorphic entry point also accepts a reader for scalar operations. -/
abbrev admit (w : World) (s : Scope) (fuel : Nat) (span : Surface.Span) (bs : List Binding)
    (read : (h : Header w s bs) → Reader h := expression) :=
  admitIn [] w s fuel span bs read

/-- The file hook has no evidence for overloaded numerical patterns.
Only list inputs are admitted. -/
def isList {n : Nat} : Ty n → Bool
  | .list _ => true
  | _ => false

structure Selected (w : World) (s : Scope) (t : Surface.Target) (d : Surface.Decl) (ps : List String := []) where
  targets : Surface.Targets
  bindings : List Binding
  source : d.val = .value (.recursive targets bindings)
  active : Elaboration.selected t targets = true
  accepted : Accepted w s bindings ps
  lists : ∀ i, isList (accepted.header.sig.dom i) = true

/-- Atomic hook for a selected `let rec`. Inactive declarations remain the
responsibility of the linker's ordinary scope rules. -/
def check (w : World) (s : Scope) (t : Surface.Target) (fuel : Nat) (d : Surface.Decl)
    (ps : List String := []) : Check (Selected w s t d ps) :=
  match e : d.val with
  | .value (.recursive ts bindings) =>
    if active : Elaboration.selected t ts = true then do
      let q ← admitIn ps w s fuel d.span bindings
      if ok : ∀ i, isList (q.header.sig.dom i) = true then
        return ⟨ts, bindings, e, active, q, ok⟩
      else reject d.span "recursive numerical patterns require resolved class instances"
    else reject d.span "inactive recursive declaration"
  | _ => reject d.span "expected a recursive declaration"

end Silmaril.Logic.Lem.Recursion.Source
