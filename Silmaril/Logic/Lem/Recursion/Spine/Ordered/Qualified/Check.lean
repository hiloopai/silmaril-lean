module

public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Check

/-! # Elaborate the source clauses at their plain type and check the lowered spine -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered.Qualified
open Core
open Elaboration (World Scope NoteMap Check reject requireType)
open Classes.Adapter (Note inventory qualifiedTag)

def hasSpec (s : Scope) (src : Source.Binding) : Bool :=
  (s.visible.symbols.sources.lookup (s.key (qualifiedTag (Source.name src)))).any
    (fun d => d matches .spec ..)

variable {w : World} {s : Scope} {src : Source.Binding} {ps : List String} {a t : Ty ps.length}

/-- Recover exactly one requirement, with its class identity taken from
the frozen component history. Never re-resolve a class spelling. -/
def read (w : World) (s : Scope) (src : Source.Binding) (m : NoteMap Note w.frame.Note) :
    Option (Σ ps t, {slot : Slot w.frame s src ps t // slot.map = m}) :=
  match frozen : (inventory (w.frame.notes.filterMap m.get?) s.visible).specs.lookup (s.key (Source.name src)) with
  | some (ps, ⟨⟨n, t⟩, [req]⟩) =>
    if h : n = ps.length then
      match n, h, t, req, frozen with
      | _, rfl, t, req, eq =>
        if ok : (scheme req t).Valid ∧ s.pending.lookup (Source.name src) = some ⟨ps, .arr req.goal.dict t⟩ ∧
            s.visible.values.lookup (Source.name src) = some (s.key (Source.name src)) then
          some ⟨ps, t, ⟨m, req, .signed eq ok.2.1 ok.2.2, ok.1⟩, rfl⟩
        else none
    else none
  | _ => none

/-- Propose a plain scheme using the original method types. Only the
scheme crosses this boundary. The same log must contain the guard's
exact binary signature and one residual requirement. -/
def inferSlot (w : World) (s : Scope) (src : Source.Binding) (m : NoteMap Note w.frame.Note) :
    Option (Σ ps t, {slot : Slot w.frame s src ps t // slot.map = m}) := do
  let info := inventory (w.frame.notes.filterMap m.get?) s.visible
  let x := Source.name src
  if fresh : info.specs.lookup (s.key x) = none ∧ s.pending.lookup x = none then
    guard (s.visible.values.lookup x).isNone
    let hints := Classes.Adapter.hintWorld w info.context
    let ⟨sig, cert⟩ ← (Spine.signature hints s src).toOption
    let check := fun (g : Guard) (a b : Ty sig.params.length)
        (basis : ∀ req, (Elaboration.Signature.mk sig.params a).UsesParams →
          g.signature info.context = some (scheme req (.arr a (.arr b .bool))) →
          Basis w.frame info s src sig.params sig.result req) => do
      let q ← g.signature info.context
      let [r] := q.needs | none
      if i : r.param.val < sig.params.length then
        let req : Classes.Requirement sig.params.length := ⟨r.cls, ⟨r.param.val, i⟩⟩
        if ok : (Elaboration.Signature.mk sig.params a).UsesParams ∧
            g.signature info.context = some (scheme req (.arr a (.arr b .bool))) ∧
            (scheme req sig.result).Valid then
          let slot : Slot w.frame s src sig.params sig.result := ⟨m, req, basis req ok.1 ok.2.1, ok.2.2⟩
          return (⟨slot, rfl⟩ : {u : Slot w.frame s src sig.params sig.result // u.map = m})
        else none
      else none
    let slot ← match hg : comparison? s src with
      | some g =>
        match ha : domain? sig.result g.arg with
        | some a => check g a a fun _ => .inferred g a fresh.1 fresh.2 cert hg ha
        | none => none
      | none =>
        match membership? s src with
        | some ⟨g, hm⟩ =>
          match ha : domain? sig.result g.arg with
          | some (.list a) => check g a (.list a) fun _ => .member g a fresh.1 fresh.2 cert hm ha
          | _ => none
        | none => do
          let ⟨(g, j), hk⟩ ← keyTest? s src
          let q ← g.signature info.context
          let [r] := q.needs | none
          let some (.param i) := domain? sig.result g.arg | none
          let some (.list (.prod _ v)) := domain? sig.result j | none
          let req : Classes.Requirement sig.params.length := ⟨r.cls, i⟩
          if ok : domain? sig.result g.arg = some (.param i) ∧
              domain? sig.result j = some (.list (.prod (.param i) v)) ∧
              g.signature info.context = some (keySignature r.cls) ∧
              (scheme req sig.result).Valid then
            let slot : Slot w.frame s src sig.params sig.result :=
              ⟨m, req, .keyed g j v fresh.1 fresh.2 cert hk ok.1 ok.2.1 ok.2.2.1, ok.2.2.2⟩
            some (⟨slot, rfl⟩ : {u : Slot w.frame s src sig.params sig.result // u.map = m})
          else none
    return ⟨sig.params, sig.result, slot⟩
  else none

/-- Infer only from the actual frozen predicate and a single residual
requirement on the element. The complete body is checked later. -/
def inferProbe (w : World) (s : Scope) (src : Source.Binding) (m : NoteMap Note w.frame.Note) :
    Option (Σ ps t, {slot : Slot w.frame s src ps t // slot.map = m}) := do
  let ⟨(p, k), test⟩ ← probe? s src
  let info := inventory (w.frame.notes.filterMap m.get?) s.visible
  let q ← (Guard.mk k 0).signature info.context
  let [r] := q.needs | none
  let u ← Classes.Adapter.claimUse w.frame info k (predicate r.cls).lower
  let a : Ty 1 := .param 0
  let ⟨e, _, chosen⟩ ← Classes.Adapter.claimTree u.table ⟨r.cls, p.operand a⟩
  let [req] := e.requirements | none
  let t := p.type a
  let x := Source.name src
  if fresh : info.specs.lookup (s.key x) = none ∧ s.pending.lookup x = none ∧ s.available x ∧
      (s.exports.values.lookup x = none ∧ s.visible.values.lookup x ≠ some (s.key x)) ∧
      s.visible.constructorAt [x] = none ∧ TupleShape.clear t then
    guard (s.visible.values.lookup x).isNone
    if ok : u.sig = predicate r.cls ∧ e.requirements = [req] ∧ (scheme req t).Valid then
      have residual : Residual w.frame info s src t req := by
        have eq : req.param = 0 := Subsingleton.elim _ _
        unfold Residual
        rw [eq]
        exact ⟨p, k, r.cls, u, e, test, rfl, ok.1, chosen, ok.2.1⟩
      let eta : Slot w.frame s src ["#0"] t := ⟨m, req, .residual fresh.1 fresh.2.1
        (.inferred fresh.2.1 fresh.2.2.1 fresh.2.2.2.1 fresh.2.2.2.2.1 fresh.2.2.2.2.2) residual, ok.2.2⟩
      return ⟨["#0"], t, eta, rfl⟩
    else none
  else none

def resolveSlot (w : World) (s : Scope) (src : Source.Binding) (m : NoteMap Note w.frame.Note) :=
  if (s.pending.lookup (Source.name src)).isSome then read w s src m
  else inferSlot w s src m <|> inferProbe w s src m

/-- A pending overload has no global yet. Inside its own dictionary
scope the self name is an ordinary local, including when shadowed.
Require the exact frozen slot and use the common nearest-binder rule. -/
def localSelf (w : World) {r} (hr : w.rules = some r) (m : NoteMap Note r.Note) :
    Elaboration.ExpressionHook w := fun ns ps _ ls Γ e _ =>
  match e with
  | ⟨_, .ident ⟨x, []⟩⟩ => do
    guard (ls.contains x.val)
    let k ← ns.values.lookup x.val
    guard (w.lookup k).isNone
    let (names, q) ← (inventory ((w.notesFor hr).filterMap m.get?) ns).specs.lookup k
    let [req] := q.needs | none
    guard (names == ps && ls.contains (Classes.Adapter.dictionaryName req))
    return Elaboration.identifier w ns ps ls Γ ⟨x, []⟩ none
  | _ => none

variable (slot : Slot w.frame s src ps t)

structure Checked where
  elt : Ty ps.length
  rows : Clauses slot elt
  children : ∀ c ∈ rows.premises, c.Lowered (w := w)

def check (go : Elaboration.Recur w s.visible ps) : Check (Checked slot) := do
  let fn := Source.name src
  let small := fun n (e : Surface.Expr) =>
    (bindParameters go n [slot.name, fn] ((one t).push slot.dict) e (some t)).bind (requireType e.span t)
  let large := fun n tl a u (e : Surface.Expr) =>
    (bindParameters go n [slot.name, fn, tl] ((rowCtx a t).push slot.dict) e (some u)).bind (requireType e.span u)
  if let some p := singleton? w s src then
    let some ⟨a, pos⟩ := focus? t 0 | reject src.body.span "expected a unary list function"
    if first : pos.index = 0 then
      let z ← small 1 p.empty
      let u ← requireType p.u.span (.arr a t)
        (← bindParameters go 2 [slot.name, fn] ((one t).push slot.dict) p.short (some (.arr a t)))
      let c ← large (if p.shadow then 1 else 2) p.tl a (.arr a (pos.stepType p.shadow)) p.long
      return ⟨a, .singleton pos first p z.term u.term c.term, by
        simp [Clauses.premises]
        rintro _ (rfl | rfl | rfl) <;> first | exact z.lowers | exact u.lowers | exact c.lowers⟩
    else reject src.body.span "expected a match on the first list"
  if let some ⟨(.list, k), h⟩ := probe? s src then
    let some ⟨a, pos⟩ := firstList t | reject src.body.span "expected a list domain"
    match eq : Elaboration.bindingRhs src with
    | none => reject src.body.span "expected a function"
    | some (f, e) =>
      let z ← small 2 e
      return ⟨a, .whole pos e ⟨⟨f, eq⟩, k, h⟩ z.term, fun _ hc => List.mem_singleton.mp hc ▸ z.lowers⟩
  if src.body.val matches .cases (some ⟨_, .tuple _⟩) _ then
    let ⟨a, b, l, r, p⟩ ← matrixShape w s src t
    let arm := fun e => small p.args.length (p.rhs e)
    let ⟨(nn, nc), shared⟩ ← opening p arm
    let cn ← arm p.cn
    let cc ← large (3 + p.args.length) p.tl a (.arr a (branch b t)) p.step
    return ⟨a, .matrix l r p nn.term nc.term cn.term cc.term shared, by
      simp [Clauses.premises]
      rintro _ (rfl | rfl | rfl | rfl) <;>
        first | exact nn.lowers | exact nc.lowers | exact cn.lowers | exact cc.lowers⟩
  else
    let ⟨a, l, p⟩ ← Spine.split w s src ⟨ps, t⟩
    if sep : fn ≠ p.tl ∧ ∀ arm ∈ p.rows, fn ∉ Lem.Pattern.Linker.names s.visible arm.pat then
      let z ← small p.args.length (p.rhs p.base)
      let n := 1 + (stepArgs p.args l.index p.tl p.headShadows).length
      let c ← large n p.tl a (.arr a (l.stepType p.reuses)) p.stepRhs
      return ⟨a, .list l p sep z.term c.term, by
        simp [Clauses.premises]
        rintro _ (rfl | rfl) <;> first | exact z.lowers | exact c.lowers⟩
    else reject src.body.span "list pattern shadows recursive name"

/-- The same embedding must read the frozen signature and publish
the definition. Unqualified templates cannot satisfy this condition. -/
def UsesMap {v : Elaboration.Frame} (m : NoteMap Note v.Note) :
    {a t : Ty ps.length} → Template v s src ps a t → Prop
  | _, _, .qualified (slot := d) _ => d.map = m
  | _, _, _ => False

def lower (w : World) (s : Scope) (go : ∀ ps, Elaboration.Recur w s.visible ps)
    (src : Source.Binding) (m : NoteMap Note w.frame.Note) :
    Check {x : Certified w s src // UsesMap m x.plan.code} := do
  let fn := Source.name src
  let span := src.body.span
  let some ⟨ps, _, slot, same⟩ := resolveSlot w s src m | reject span "expected one frozen recursive class constraint"
  let sig : Elaboration.Signature := ⟨ps, slot.type⟩
  match fresh : w.lookup (s.key fn) with
  | none =>
    let x ← check slot (go ps)
    let some q := compile x.rows.arms | reject span "cannot prove a decrease at the same type instance"
    return ⟨⟨⟨sig, fresh, x.elt, .qualified x.rows, .qualified x.rows⟩, x.children, q⟩, same⟩
  | some _ => reject span "expected a fresh recursive name"

end Silmaril.Logic.Lem.Recursion.Spine.Ordered.Qualified
