module

public import Silmaril.Logic.Lem.Classes.Adapter.Defs
public import Silmaril.Logic.Lem.Recursion.NatMatch.Check
public import Silmaril.Logic.Lem.Recursion.NatMatch.Source
public import Silmaril.Logic.Lem.Recursion.Source.Unsigned.Defs

/-! # Natural patterns in a simultaneous group

Lem constrains both numeral and offset patterns by Numeral, Ord and
NumMinus. Check the actual selected fields before interpreting a
zero/successor split by the structural natural-number equations.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Source.Naturals
open Core Library
open Elaboration (World Scope Namespace Check reject)
open Classes.Adapter (Context Installed load methodKey)

variable {w : World} {a : Ty 0}

abbrev Ground (F : Fragment) (a : Ty 0) := Term F Fin.elim0 a

/-- A source class method at nat, from the visible, ordered factories.
There are no abstract dictionary parameters. -/
inductive Projects (w : World) (ns : Namespace) (ctx : Context) (path key : Elaboration.Key) :
    {a : Ty 0} → Ground w.frag a → Prop where
  | intro {c : Classes.Class} {i : c.Field} {rs}
      {u : Ground w.frag (c.dict .nat)} {p : Classes.Evidence w.frag ⟨c, .nat⟩} :
      c.path = path → Classes.Adapter.hasMetadata path ns = true →
      ctx.methods.lookup key = some ⟨c, i⟩ → methodKey c i = key →
      ctx.replacements.lookup key = none → ns.values.lookup (c.methods.get i).1 = some key →
      (w.lookup key).map Sigma.fst = some (c.signature i).lower →
      Installed w ctx.factories rs → Classes.Selected rs p → Classes.Builds (fun _ => none) p u →
      Projects w ns ctx path key (Classes.Dictionary.project w.data u i)

def project (w : World) (ns : Namespace) (ctx : Context) (rs : List (Classes.Entry w.frag))
    (installed : Installed w ctx.factories rs) (path key : Elaboration.Key) (a : Ty 0) :
    Option {t : Ground w.frag a // Projects w ns ctx path key t} :=
  match h : ctx.methods.lookup key with
  | none => none
  | some ⟨c, i⟩ =>
    if ok : c.path = path ∧ Classes.Adapter.hasMetadata path ns = true ∧ methodKey c i = key ∧
        ctx.replacements.lookup key = none ∧ ns.values.lookup (c.methods.get i).1 = some key ∧
        (w.lookup key).map Sigma.fst = some (c.signature i).lower ∧ c.field .nat i = a then
      match eq : Classes.synth rs 512 (Γ := Fin.elim0) (fun _ => none) ⟨c, (.nat : Ty 0)⟩ with
      | none => none
      | some u =>
        let t := Classes.Dictionary.project w.data u i
        have ht : Projects w ns ctx path key t := by
          obtain ⟨_, sel, builds⟩ := Classes.synth_sound eq
          exact .intro ok.1 ok.2.1 h ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2.1 ok.2.2.2.2.2.1 installed sel builds
        some (ok.2.2.2.2.2.2 ▸ ⟨t, ht⟩)
    else none

/-- Bounded, value-preserving unfolding of definitions and projections.
Never run a candidate method to test it on sample inputs. -/
def agrees (w : World) (on : w.rules.isSome) (ref : Ground w.frag a) :
    Nat → (t : Ground w.frag a) →
    Option (PLift (@Term.value _ w.types _ _ w.runtime t Fin.elim0 =
      @Term.value _ w.types _ _ w.runtime ref Fin.elim0))
  | 0, _ => none
  | k+1, t => do
    if let some ⟨eq⟩ := NatMatch.sameTerm w t ref then return ⟨by rw [eq]⟩
    let v := Ranked.field w on t
    let ⟨ok⟩ ← agrees w on ref k v.val
    return ⟨v.property.symm.trans ok⟩

def Implements (w : World) (ns : Namespace) (ctx : Context) (c k : Elaboration.Key)
    (op : Scalar.External) (base : TypeModel) (hd : w.types = Scalar.types base) : Prop :=
  letI := Scalar.types base
  ∃ t : Ground w.frag op.ty, Projects w ns ctx c k t ∧
    t.value (w.runtimeAt hd) Fin.elim0 = op.meaning base Fin.elim0

abbrev conversion := Scalar.External.fromNumeral .nat
abbrev order := Scalar.External.comparison .nat .le
abbrev minus := Scalar.External.arithmetic .nat .minus

/-- The pinned conversion instance eta-expands its scalar primitive. -/
def reference (op : Scalar.External) : Ground Scalar.fragment op.ty :=
  match op with
  | .fromNumeral .nat => .lam (.app conversion.term (.var 0))
  | other => other.term

theorem reference_value (op : Scalar.External) (base : TypeModel) :
    @Term.value _ (Scalar.types base) _ _ (Scalar.model base) (reference op) Fin.elim0 =
      op.meaning base Fin.elim0 := by
  cases op <;> first | exact Scalar.External.eval .. | (rename_i kind; cases kind <;> rfl)

private theorem atTypes {D : TypeModel} (hd : w.types = D) {u v : Ground w.frag a}
    (h : @Term.value _ w.types _ _ w.runtime u Fin.elim0 = @Term.value _ w.types _ _ w.runtime v Fin.elim0) :
    @Term.value _ D _ _ (w.runtimeAt hd) u Fin.elim0 = @Term.value _ D _ _ (w.runtimeAt hd) v Fin.elim0 := by
  cases hd; exact h

variable {base : TypeModel} {hd : w.types = Scalar.types base}

def verify (lib : Library.Adapter.Imports base w hd) (on : w.rules.isSome) (ns : Namespace)
    (ctx : Context) (rs : List (Classes.Entry w.frag)) (h : Installed w ctx.factories rs)
    (c k : Elaboration.Key) (op : Scalar.External) : Option (PLift (Implements w ns ctx c k op base hd)) := do
  let _ := Scalar.types base
  let ⟨t, ht⟩ ← project w ns ctx rs h c k op.ty
  let u := reference op
  let ⟨law⟩ ← agrees w on (u.map lib.scalar.hom) 5 t
  have eq : t.value (w.runtimeAt hd) Fin.elim0 = (u.map lib.scalar.hom).value (w.runtimeAt hd) Fin.elim0 := by
    exact atTypes hd law
  return ⟨t, ht, eq.trans ((lib.scalar.eval _ u _).trans (reference_value op base))⟩

abbrev Log (w : World) := Elaboration.NoteMap Classes.Adapter.Note w.frame.Note

def context (w : World) (ns : Namespace) (m : Log w) : Context :=
  (Classes.Adapter.inventory (w.frame.notes.filterMap m.get?) ns).context

def Methods (w : World) (ns : Namespace) : Prop :=
  ∃ (m : Log w) (base : TypeModel) (hd : w.types = Scalar.types base),
    let ctx := context w ns m
    Classes.Adapter.HasNumerals w ctx ns ∧
    Implements w ns ctx Classes.Adapter.numeralClass.path Classes.Adapter.conversionKey conversion base hd ∧
    Implements w ns ctx ["Basic_classes", "Ord"] ["Basic_classes", "<="] order base hd ∧
    Implements w ns ctx ["Num", "NumMinus"] ["Num", "-"] minus base hd

/-- Exact meaning of the two disjoint patterns at every input. -/
def Split (n : Nat → Nat) (le : Nat → Nat → Bool) (sub : Nat → Nat → Nat) : Prop :=
  n 0 = 0 ∧ ∀ x y, (le (n 1) x = true ∧ sub x (n 1) = y) ↔ x = y + 1

private theorem scalar_split (base : TypeModel) :
    Split (conversion.meaning base Fin.elim0) (order.meaning base Fin.elim0) (minus.meaning base Fin.elim0) := by
  refine ⟨rfl, fun x y => ?_⟩
  change (decide (1 ≤ x) = true ∧ x - 1 = y) ↔ x = y + 1
  simp only [decide_eq_true_eq]; omega

theorem Methods.split {ns : Namespace} (h : Methods w ns) :
    ∃ (m : Log w) (base : TypeModel) (hd : w.types = Scalar.types base)
      (n : Ground w.frag conversion.ty) (le : Ground w.frag order.ty) (sub : Ground w.frag minus.ty),
      let ctx := context w ns m
      Projects w ns ctx Classes.Adapter.numeralClass.path Classes.Adapter.conversionKey n ∧
      Projects w ns ctx ["Basic_classes", "Ord"] ["Basic_classes", "<="] le ∧
      Projects w ns ctx ["Num", "NumMinus"] ["Num", "-"] sub ∧
      letI := Scalar.types base
      Split (n.value (w.runtimeAt hd) Fin.elim0) (le.value (w.runtimeAt hd) Fin.elim0)
        (sub.value (w.runtimeAt hd) Fin.elim0) := by
  obtain ⟨m, base, hd, _, ⟨n, pn, hn⟩, ⟨le, pl, hl⟩, ⟨sub, ps, hs⟩⟩ := h
  exact ⟨m, base, hd, n, le, sub, pn, pl, ps, by rw [hn, hl, hs]; exact scalar_split base⟩

def methods (m : Log w) (lib : Library.Adapter.Imports base w hd) (on : w.rules.isSome)
    (ns : Namespace) (span : Surface.Span) : Check (PLift (Methods w ns)) := do
  let ctx := context w ns m
  if (ns.values.lookup "+").any (· != ["Num", "+"]) then reject span "shadowed recursive offset spelling"
  if hc : Classes.Adapter.HasNumerals w ctx ns then
    let some ⟨rs, h⟩ := load w ctx.factories | reject span "invalid recursive pattern instance table"
    let field := verify lib on ns ctx rs h
    let some ⟨hn⟩ := field Classes.Adapter.numeralClass.path Classes.Adapter.conversionKey conversion
      | reject span "recursive pattern requires the standard Num.Numeral nat instance"
    let some ⟨hl⟩ := field ["Basic_classes", "Ord"] ["Basic_classes", "<="] order
      | reject span "recursive pattern requires the standard Basic_classes.Ord nat comparison"
    let some ⟨hs⟩ := field ["Num", "NumMinus"] ["Num", "-"] minus
      | reject span "recursive pattern requires the standard Num.NumMinus nat subtraction"
    return ⟨m, base, hd, hc, hn, hl, hs⟩
  else reject span "recursive numerical patterns require resolved class instances"

abbrev predicate : Elaboration.Signature := ⟨[], .arr .nat .bool⟩

/-- Only add absent schemes, privately for the simultaneous check.
No declaration, alias, export, source position or key is synthesized. -/
def missing (s : Scope) (bs : List Binding) : List String :=
  (bs.map name).eraseDups.filter fun x => (s.pending.lookup x).isNone

def scope (s : Scope) (bs : List Binding) : Scope :=
  let xs := missing s bs
  {s with pending := xs.map (·, predicate) ++ s.pending
          visible := s.visible.overlay (.mk [] (xs.map fun x => (x, s.key x)) [])}

theorem scope_key (s : Scope) (bs : List Binding) (x : String) : (scope s bs).key x = s.key x := rfl

def input (b : Binding) : Option Surface.Pattern :=
  match b.head with
  | .function _ [p] => some p
  | _ => none

def anchored (s : Scope) (bs : List Binding) (x : String) : Bool :=
  (s.pending.lookup x).any (fun sig => sig.scheme.body matches .arr .nat _) ||
    bs.any fun b => name b == x && (input b).any fun p =>
      p.val matches .typed .. && NatMatch.literal s.visible p == some 0

/-- A direct argument use links the unannotated predecessor's type
to an independently annotated member. Do not look under binders. -/
def passes (pred : String) (known : String → Bool) : Surface.ExprNode → Bool
  | .app ⟨_, .ident ⟨f, []⟩⟩ ⟨_, .ident ⟨x, []⟩⟩ => x.val == pred && f.val != pred && known f.val
  | .app _ ⟨_, arg⟩ | .paren ⟨_, arg⟩ => passes pred known arg
  | _ => false

def supported (s : Scope) (bs : List Binding) (x : String) : Bool :=
  let known := fun y => (bs.map name).contains y && anchored s bs y
  s.available x && (s.visible.values.lookup x).isNone &&
    (bs.any fun b => name b == x && b.body.val matches .lit (.bool _) &&
      ((input b).bind (NatMatch.literal s.visible)) == some 0) &&
    (known x || bs.any fun b => name b == x && ((input b).bind NatMatch.offset).any fun (pred, k) =>
      k == 1 && passes pred known b.body.val)

/-- A marked import such as Bool.not may consume a recursive answer.
Check the original application with the callee bound locally in the
preceding world. For reification use the identical canonical import
whose saved body agrees at every input. No adapter runs on the
provisional runtime. All other reserved forms still fail closed. -/
def read {s : Scope} {bs : List Binding} (t : Surface.Target) (go : Elaboration.Recur w s.visible [])
    (h : Header w (scope s bs) bs) : Reader h := fun fuel ls Γ e b =>
  let ns := (scope s bs).visible
  if !Directives.Linker.inlineHead t ns ls e.val then expression h fuel ls Γ e b
  else match e with
    | ⟨span, .app ⟨fs, .ident p⟩ arg⟩ => do
      let k ← ns.resolve fs (Elaboration.components p)
      let before ← s.visible.resolve fs (Elaboration.components p)
      unless k.val == before.val && (h.lookup k.val).isNone && !ls.contains p.root.val do
        reject fs "shadowed recursive application head"
      let some saved := w.inlineAt k.val | reject fs "missing certified recursive application head"
      unless saved.scheme == ⟨0, .arr .bool .bool⟩ && b == .bool do
        reject fs "expected a monomorphic Boolean import"
      let rhs ← Elaboration.requireType (ps := []) arg.span .bool (← synth h fuel ls Γ arg (some .bool))
      let some ⟨i, _⟩ := Reify.call (F := w.frag) (S := h.sig) Γ rhs.term.erase
        | reject arg.span "expected a saturated recursive call"
      let fn := h.names.get i
      if ls.contains fn || fn == p.root.val then reject span "shadowed recursive callee"
      let e' : Surface.Expr := ⟨span, .app ⟨fs, .ident p⟩ arg⟩
      let _ ← Elaboration.requireType (ps := []) span b
        (← go (fn :: ls) (Γ.push (.arr (h.sig.dom i) (h.sig.cod i))) e' (some b))
      let op ← Elaboration.requireType (ps := []) fs (.arr .bool b)
        (← Elaboration.identifier h.declarations ns [] ls Γ p none)
      let term := Term.app op.term rhs.term
      let some ⟨body, law⟩ := reifyApplied (S := h.sig) w.data term
        | reject span "expected a strict application to a recursive answer"
      return ⟨⟨term, .app op.lowers rhs.lowers⟩, body, law⟩
    | other => expression h fuel ls Γ other b

end Silmaril.Logic.Lem.Recursion.Source.Naturals

namespace Silmaril.Logic.Lem.Recursion.Source

/-- Keep the lexical scope and the private recursive table distinct.
Rows checks every original clause at the member's type. -/
inductive Inputs (w : Elaboration.World) (s : Elaboration.Scope) (bs : List Binding) :
    {env : Elaboration.Scope} → {ps : List String} → Header w env bs ps → Prop where
  | lists {ps} (h : Header w s bs ps) : (∀ i, isList (h.sig.dom i) = true) → Inputs w s bs h
  | naturals (h : Header w (Naturals.scope s bs) bs) :
      (∀ x ∈ Naturals.missing s bs, Naturals.supported s bs x = true) →
      Naturals.Methods w s.visible → (∀ i, h.sig.dom i = .nat) → Inputs w s bs h
  | unsigned {ps adds} (h : Header w (Unsigned.scope s adds) bs ps) :
      adds ≠ [] → adds.map Prod.fst = Naturals.missing s bs →
      (∀ e ∈ adds, Unsigned.Fresh w s e) → h.names = (bs.map name).eraseDups →
      (∀ i, isList (h.sig.dom i) = true) → Inputs w s bs h

theorem Inputs.key {w s bs env ps} {h : Header w env bs ps} (ok : Inputs w s bs h) (x : String) :
    env.key x = s.key x := by cases ok <;> rfl

end Silmaril.Logic.Lem.Recursion.Source
