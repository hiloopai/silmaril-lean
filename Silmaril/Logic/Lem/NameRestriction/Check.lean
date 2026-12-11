module

public import Silmaril.Logic.Lem.Numeric.Adapter.Names

/-! # Validate source variable sites after ordinary expression inference -/

@[expose] public section
namespace Silmaril.Logic.Lem.NameRestriction
open Core Elaboration
variable {F : Fragment} {n : Nat}

/-- Read the sites without repeating inference. Failure to align the
original source and the checked term is an explicit rejection. -/
def collect (ns : Namespace) : Nat → (ls : List String) → (Γ : Ctx n ls.length) → (e : Surface.ExprNode) →
    (t : Linked F n ls.length) → Option {xs // Sites ns ls Γ e t xs}
  | 0, _, _, _, _ => none
  | _+1, ls, Γ, .ident p, .var i =>
    if ok : p.rest = [] ∧ ls.finIdxOf? p.root.val = some i then
      some ⟨[⟨p.root, Γ i⟩], .var ok.1 ok.2⟩ else none
  | _+1, ls, _, .ident p, .global _ =>
    if ok : ls.finIdxOf? p.root.val = none then some ⟨[], .global ok⟩ else none
  | _+1, _, _, .lit _, _ => some ⟨[], .literal⟩
  | k+1, ls, Γ, .paren e, t => do
    let a ← collect ns k ls Γ e.val t
    return ⟨a.val, .paren a.property⟩
  | k+1, ls, Γ, .block e, t => do
    let a ← collect ns k ls Γ e.val t
    return ⟨a.val, .block a.property⟩
  | k+1, ls, Γ, .typed e _, t => do
    let a ← collect ns k ls Γ e.val t
    return ⟨a.val, .typed a.property⟩
  | k+1, ls, Γ, .app l r, .app t u => do
    let a ← collect ns k ls Γ l.val t
    let b ← collect ns k ls Γ r.val u
    return ⟨a.val ++ b.val, .app a.property b.property⟩
  | k+1, ls, Γ, .binop l op r, t => do
    let a ← collect ns k ls Γ (operatorApp l op r) t
    return ⟨a.val, .binop a.property⟩
  | k+1, ls, Γ, .cons l r, t => do
    let a ← collect ns k ls Γ (operatorApp l ⟨l.span, "::"⟩ r) t
    return ⟨a.val, .cons a.property⟩
  | k+1, ls, Γ, .lambda (p :: rest) e, .lam a t =>
    match h : simple p with
    | some (x, _) => do
      let b ← collect ns k (x.val :: ls) (Γ.push a) (curry rest e).val t
      return ⟨⟨x, a⟩ :: b.val, .lam h b.property⟩
    | none => none
  | k+1, ls, Γ, .letIn b e, .app (.lam a t) u =>
    match h : bindingRhs b with
    | some (x, rhs) => do
      let .isTrue var := (inferInstance : Decidable (ns.constructorAt [x.val] = none)) | none
      let l ← collect ns k ls Γ rhs.val u
      let r ← collect ns k (x.val :: ls) (Γ.push a) e.val t
      return ⟨⟨x, a⟩ :: (l.val ++ r.val), .letIn h var l.property r.property⟩
    | none => none
  | k+1, ls, Γ, .ite c l r, .app (.app (.app (.global _) t) u) v => do
    let a ← collect ns k ls Γ c.val t
    let b ← collect ns k ls Γ l.val u
    let d ← collect ns k ls Γ r.val v
    return ⟨a.val ++ b.val ++ d.val, .ite a.property b.property d.property⟩
  | k+1, ls, Γ, .tuple [l, r], .app (.app (.global _) t) u => do
    let a ← collect ns k ls Γ l.val t
    let b ← collect ns k ls Γ r.val u
    return ⟨a.val ++ b.val, .pair a.property b.property⟩
  | k+1, ls, Γ, .tuple (l :: m :: r :: rest), .app (.app (.global _) t) u => do
    let a ← collect ns k ls Γ l.val t
    let b ← collect ns k ls Γ (.tuple (m :: r :: rest)) u
    return ⟨a.val ++ b.val, .tuple a.property b.property⟩
  | _+1, _, _, .list [], _ => some ⟨[], .nil⟩
  | k+1, ls, Γ, .list (l :: rest), .app (.app (.global _) t) u => do
    let a ← collect ns k ls Γ l.val t
    let b ← collect ns k ls Γ (.list rest) u
    return ⟨a.val ++ b.val, .list a.property b.property⟩
  | _+1, _, _, .vector [], .global _ => some ⟨[], .emptyVector⟩
  | k+1, ls, Γ, .vector (l :: rest), .app (.app (.global _) t) u => do
    let a ← collect ns k ls Γ l.val t
    let b ← collect ns k ls Γ (.vector rest) u
    return ⟨a.val ++ b.val, .vector a.property b.property⟩
  | k+1, ls, Γ, .access src _ _, .app (.global _) t => do
    let a ← collect ns k ls Γ src.val t
    return ⟨a.val, .access a.property⟩
  | k+1, ls, Γ, .cases none rows, .app _ (.lam a t) => do
    let b ← collect ns k ("" :: ls) (Γ.push a) (parameters rows) t
    return ⟨b.val, .function b.property⟩
  | k+1, ls, Γ, .lambda (p :: rest) e, .app _ (.lam a t) => do
    let b ← collect ns k ("" :: ls) (Γ.push a) (parameters [(Pattern.Expression.params p rest, e)]) t
    return ⟨b.val, .patterned b.property⟩
  | k+1, ls, Γ, .letIn b e, .app (.app (.app (.global f) test) hit) rest => do
    let sub ← collect ns k ls Γ (localCases ns b e) (.app (.app (.app (.global f) test) hit) rest)
    return ⟨sub.val, .letCases sub.property⟩
  | _+1, ls, Γ, .cases (some src) [], _ =>
    match h : scrutinee? ls Γ src with
    | none => none
    | some xs => some ⟨xs, .endRows h⟩
  | k+1, ls, Γ, .cases (some src) ((p, rhs) :: rows), .app (.app (.app (.global _) _) hit) rest =>
    match h : stripArgs (rowParams ns p ls).length hit with
    | none => none
    | some u => do
      let a ← collect ns k ls Γ (curry (rowParams ns p ls) rhs).val u
      let b ← collect ns k ls Γ (.cases (some src) rows) rest
      return ⟨a.val ++ b.val, .row h a.property b.property⟩
  | _, _, _, _, _ => none

def validate (ns : Namespace) (rs : Table) (fuel : Nat) (ls : List String) (Γ : Ctx n ls.length) (e : Surface.Expr)
    (t : Linked F n ls.length) : Check (PLift (Safe rs ns ls Γ e.val t)) := do
  let some ⟨xs, h⟩ := collect ns fuel ls Γ e.val t
    | reject e.span "cannot check restricted variable names in this expression"
  if ok : ∀ x ∈ xs, Allowed rs x.type x.name.val then
    return ⟨xs, h, ok⟩
  else
    let some x := xs.find? (fun x => !decide (Allowed rs x.type x.name.val))
      | reject e.span "invalid variable name"
    let head := String.intercalate "." ((head? x.type).getD [])
    reject x.name.span s!"variable name {x.name.val} is restricted at {head}"

variable {w v : World} {ns : Namespace} {e : Surface.ExprNode}

def checkBody (rs : Table) (fuel : Nat) (span : Surface.Span) :
    (b : ClaimBody w ns e) → Check (PLift (BodyOK rs b))
  | .concrete t => validate ns rs fuel [] Fin.elim0 ⟨span, e⟩ t.term.erase
  | .schema ls ds matrix _ t => do
    if ok : ∀ i, Allowed rs (ds.ctx i) (ls.get i) then
      let h ← validate ns rs fuel ls ds.ctx ⟨span, matrix⟩ t.term.erase
      return ⟨ok, h.down⟩
    else reject span "restricted variable name in a quantified claim"

def checkCode {w v : World} (rs : Table) (fuel : Nat) {jobs} :
    (c : Code w jobs v) → Check (PLift (CodeOK rs c))
  | .done _ => .ok ⟨True.intro⟩
  | .install (s := s) (d := d) (p := p) i _ more => do
    let h ← if ok : noValues d.val then .ok (PLift.up (Or.inl ok))
      else Numeric.Adapter.Names.installed rs fuel s d p i.world
    let g ← checkCode rs fuel more
    return ⟨h.down, g.down⟩
  | .defn (ns := ns) (e := e) _ b _ _ more => do
    let h ← validate ns rs fuel [] Fin.elim0 e b.term.erase
    let g ← checkCode rs fuel more
    return ⟨h.down, g.down⟩
  | .claim (e := e) b more => do
    let h ← checkBody rs fuel e.span b
    let g ← checkCode rs fuel more
    return ⟨h.down, g.down⟩

/-- With no nontrivial restrictions, keep the original language and adapters. -/
def check (rs : Table) (fuel : Nat) {jobs} (c : Code w jobs v) :
    Check (PLift (rs ≠ [] → CodeOK rs c)) :=
  if empty : rs = [] then .ok ⟨fun ne => (ne empty).elim⟩
  else (checkCode rs fuel c).map fun h => ⟨fun _ => h.down⟩

end Silmaril.Logic.Lem.NameRestriction
