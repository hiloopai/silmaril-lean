module

public import Silmaril.Logic.Lem.Numeric.Source.Expression

/-! # Checking symbolic vector expressions before choosing any lengths -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source

open Elaboration (Check reject simple distinct curry)

variable {s : Signature} {F : Core.Fragment} {gs : Globals F s} {ls : Locals s} {e : Surface.ExprNode}

def requireType (sp : Surface.Span) (a : s.params.Ty) (v : Synth gs ls e) :
    Check (Checked gs ls e a) :=
  if h : Solver.compatible s.scheme.ranges v.1 a then
    .ok ⟨.convert v.2.term (Solver.compatible_sound h), .convert v.2.lowers⟩
  else reject sp "type mismatch or unproved size equality"

def identifier (gs : Globals F s) (ls : Locals s) (p : Surface.Path) :
    Check (Synth gs ls (.ident p)) :=
  match h : ls.findFinIdx? (fun x => x.1 == p.root.val) with
  | some i =>
    if plain : p.rest = [] then .ok ⟨_, var ls i, .var plain h⟩
    else reject p.root.span "unsupported projection on a local"
  | none =>
    match g : gs p with
    | some ref => .ok ⟨_, ref.expr, .global h g⟩
    | none => reject p.root.span "no resolved instance"

def domain (ps : Params) (fuel : Nat) (p : Surface.Pattern) (hint : Option ps.Ty) :
    Check {v : String × ps.Ty // Domain ps p v.1 v.2} :=
  match h : simple p with
  | none => reject p.span "expected a variable parameter"
  | some (x, none) =>
    match hint with
    | none => reject p.span "missing parameter type"
    | some a => .ok ⟨(x.val, a), x, none, h, rfl, by simp⟩
  | some (x, some t) => do
    let ⟨a, ha⟩ ← lowerType ps fuel t
    return ⟨(x.val, a), x, some t, h, rfl, by simpa using ha⟩

def access (x : Surface.Expr) (first : Surface.Length) (last : Option Surface.Length)
    (v : Synth gs ls x.val) (hint : Option s.params.Ty) :
    Check (Synth gs ls (.access x first last)) := do
  let some (a, w) := v.1.vector? | reject x.span "expected vector"
  let xs ← requireType x.span (.vector a w) v
  let ⟨lo, hl⟩ ← length s.params.sizes first
  match (dependent := true) last with
  | none =>
    if lt : Solver.proves s.scheme.ranges (.le (.add lo (.lit 1)) w) then
      return ⟨a, .index xs.term lo (Solver.sound lt), .index xs.lowers hl⟩
    else reject first.span "unproved strict index bound"
  | some last =>
    let ⟨hi, hh⟩ ← length s.params.sizes last
    if fits : Solver.proves s.scheme.ranges (.le hi w) then
      let expected := (hint.bind Ty.vector?).map Prod.snd
      match h : Solver.width? s.scheme.ranges lo hi expected with
      | none => reject first.span "unproved slice width"
      | some count =>
        return ⟨.vector a count, .slice xs.term lo hi count (Solver.width?_sound h)
          (Solver.sound fits), .slice xs.lowers hl hh⟩
    else reject last.span "unproved slice end bound"

def elements {a : s.params.Ty}
    (check : (e : Surface.Expr) → Check (Checked gs ls e.val a)) :
    (xs : List Surface.Expr) → Check (∀ i : Fin xs.length, Checked gs ls (xs.get i).val a)
  | [] => .ok fun i => i.elim0
  | x :: xs => do
    let t ← check x
    let ts ← elements check xs
    return Fin.cases t ts

/-- Hints propagate from signatures and annotations. Synthesis alone never
asserts that the result has the hinted type. -/
def synth (gs : Globals F s) :
    Nat → (ls : Locals s) → (e : Surface.Expr) → Option s.params.Ty → Check (Synth gs ls e.val)
  | 0, _, e, _ => reject e.span "expression depth exhausted"
  | fuel+1, ls, ⟨sp, node⟩, hint =>
    let go := synth gs fuel ls
    let check := fun (a : s.params.Ty) (e : Surface.Expr) => do
      requireType e.span a (← go e (some a))
    match node with
    | .ident p => identifier gs ls p
    | .lit (.bool b) => .ok ⟨.bool, .leaf fun _ _ => .bool b, .bool⟩
    | .lit (.bit b) => .ok ⟨.bit, .bit b, .bit⟩
    | .lit (.num ..) => reject sp "unsupported Num.Numeral instance"
    | .lengthVar x => do
      let ⟨w, hw⟩ ← length s.params.sizes ⟨sp, .var x⟩
      return ⟨.nat, .size w, .size hw⟩
    | .paren x => do
      let ⟨a, t, h⟩ ← go x hint
      return ⟨a, t, .paren h⟩
    | .block x => do
      let ⟨a, t, h⟩ ← go x hint
      return ⟨a, t, .block h⟩
    | .typed x t => do
      let ⟨a, ha⟩ ← lowerType s.params fuel t
      let v ← check a x
      return ⟨a, v.term, .typed ha v.lowers⟩
    | .app f x => do
      let ⟨.arr a b, u⟩ ← go f none | reject f.span "expected function"
      let v ← check a x
      return ⟨b, .app u.term v.term, .app u.lowers v.lowers⟩
    | .lambda (p :: rest) e =>
      if h : distinct (p :: rest) then do
        let (dom, cod) := match hint with | some (.arr a b) => (some a, some b) | _ => (none, none)
        let ⟨(x, a), ha⟩ ← domain s.params fuel p dom
        let ⟨b, t, ht⟩ ← synth gs fuel ((x, a) :: ls) (curry rest e) cod
        return ⟨.arr a b, .lam t, .lam h ha ht⟩
      else reject p.span "duplicate parameter"
    | .vector [] => do
      let some (a, _) := hint.bind Ty.vector? | reject sp "empty vector needs an element type"
      return ⟨.vector a (.lit 0), .literal 0 Fin.elim0, .literal fun i => i.elim0⟩
    | .vector (x :: xs) => do
      let ⟨a, head⟩ ← go x ((hint.bind Ty.vector?).map Prod.fst)
      let tail ← elements (check a) xs
      let ts : ∀ i : Fin (xs.length + 1), Checked gs ls ((x :: xs).get i).val a :=
        Fin.cases head tail
      return ⟨_, .literal (xs.length + 1) (fun i => (ts i).term), .literal fun i => (ts i).lowers⟩
    | .access x first last => do
      access x first last (← go x none) hint
    | _ => reject sp "unsupported expression in numeric signature"

/-- Use after file layout, target selection and `Elaboration.bindingRhs`. -/
def check (gs : Globals F s) (fuel : Nat) (e : Surface.Expr) :
    Check (Checked gs [] e.val s.scheme.body) := do
  requireType e.span s.scheme.body (← synth gs fuel [] e (some s.scheme.body))

end Silmaril.Logic.Lem.Numeric.Source
