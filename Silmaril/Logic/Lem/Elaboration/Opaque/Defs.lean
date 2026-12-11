module

public import Silmaril.Logic.Lem.Datatype.Adapter.Defs
public import Silmaril.Logic.Lem.Library.Adapter.Defs

/-! # Client interpretations of qualified opaque type operators

Protection changes the carrier table without introducing a spelling. Ordinary
datatype allocation and linking check the source declaration. A selected
backquoted name is retained as a printer obligation on that declaration.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration.Opaque
open Core

structure Client where
  head : TypeCtor
  meaning : head.Meaning
  token : Surface.Target → Option String

def key (c : TypeCtor) := c.modulePath ++ [c.name]

variable (c : Client) (t : Surface.Target)

/-- Conflicts are on source names, even when the arities differ. -/
def Client.Fresh (prior : List TypeCtor) : Prop :=
  validKey c.head.modulePath = true ∧ c.head.name ≠ "" ∧ c.head.numArity = 0 ∧
    c.head.modulePath.headD "" ∉ Library.Adapter.libraryOwners ∧
    ∀ old ∈ prior, key c.head ≠ key old

instance (prior) : Decidable (c.Fresh prior) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

def Client.site : Publication :=
  { subjects := [key c.head], metadata := ["target_rep type " ++ c.head.name] }

/-- Check the spelling in both tables. An open cannot redirect the printer
of an earlier local declaration to a different nominal operator. -/
inductive Printer (s : Scope) : Surface.DeclNode → Prop where
  | mk {dst id loc token x params} :
      (t == dst) = true → c.token t = some token → token ≠ "" →
      s.path = c.head.modulePath → components id = [c.head.name] →
      s.visible.typeAt (components id) = some c.head →
      s.exports.typeAt (components id) = some c.head →
      s.exports.symbols.sources.lookup (key c.head) = some (.types [⟨x, params, none, .opaque⟩]) →
      (Datatype.Source.profile params).head s.path x.val = c.head →
      Printer s (.directive (.typeRep dst id [] ⟨loc, .backend token []⟩))

def rules : Rules where
  target := t
  declaration w s d p v :=
    w = v ∧ w.types.interpret c.head = c.meaning ∧ p = c.site ∧ Printer c t s d.val

def checkPrinter (s : Scope) (d : Surface.Decl) : Check (PLift (Printer c t s d.val)) :=
  match d with
  | ⟨span, .directive (.typeRep dst id [] ⟨_, .backend token []⟩)⟩ =>
    match h : s.exports.symbols.sources.lookup (key c.head) with
    | some (.types [⟨x, params, none, .opaque⟩]) =>
      if ok : (t == dst) = true ∧ c.token t = some token ∧ token ≠ "" ∧
          s.path = c.head.modulePath ∧ components id = [c.head.name] ∧
          s.visible.typeAt (components id) = some c.head ∧ s.exports.typeAt (components id) = some c.head ∧
          (Datatype.Source.profile params).head s.path x.val = c.head then
        .ok ⟨by
          obtain ⟨dst, tok, nonempty, owner, name, visible, exported, arity⟩ := ok
          exact .mk dst tok nonempty owner name visible exported h arity⟩
      else reject span "mismatched opaque type printer or subject"
    | _ => reject span "expected a preceding local opaque declaration without a printer"
  | d => reject d.span "expected a bare backend type name"

def adapter {D : TypeModel} (meaning : D.interpret c.head = c.meaning) : Adapter (rules c t) D :=
  fun r inc => {
    plan _ s d := do
      let .directive (.typeRep _ id ..) := d.val | none
      guard (s.visible.typeAt (components id) == some c.head)
      return (checkPrinter c t s d).map fun _ => c.site
    install w hr hd s d p _ :=
      if eq : p = c.site then some <| (checkPrinter c t s d).map fun h =>
        ⟨w, .id w, r, hr, inc.rules.2.2.1 _ _ _ _ _
          ⟨rfl, (congrArg (fun A : TypeModel => A.interpret c.head) hd).trans meaning, eq, h.down⟩⟩
      else none }

def policy (P : Datatype.Adapter.Prepared) := (rules c t).union (P.rules t) rfl

/-- The standalone client accepts only its designated opaque declaration.
Regular datatypes and aliases may refer to it through the ordinary scopes. -/
def allows (prior : List TypeCtor) (s : Scope) (ds : List Surface.TypeDef) (x : Surface.TypeDef) : Bool :=
  if s.key x.name.val == key c.head then
    ds.length == 1 && (x.body matches .opaque) && x.nameSection.isNone &&
      (Datatype.Source.profile x.params).head s.path x.name.val == c.head
  else !(x.body matches .opaque) && !prior.any (fun a => key a == s.key x.name.val)

def hooks (prior : List TypeCtor) (P : Datatype.Adapter.Prepared)
    (meaning : P.types.interpret c.head = c.meaning) : Hooks (some (policy c t P)) P.types :=
  let h := ((adapter c t meaning).combine (P.adapter t) rfl).hooks
  { h with plan := fun target s d =>
      if let .types ds := d.val then
        match ds.find? (fun x => !allows c prior s ds x) with
        | some x => some (reject x.name.span "unregistered or incompatible client type declaration")
        | none => h.plan target s d
      else h.plan target s d }

variable (I : TypeModel) (prior : List TypeCtor)

abbrev Prepared := Datatype.Adapter.Protected (I.bind c.head c.meaning) (c.head :: prior)

variable {c I prior}

def configured (p : Prepared c I prior) :=
  hooks c t prior p.plan ((p.agrees c.head (List.mem_cons_self ..)).trans (I.bind_self ..))

variable (c I prior)

structure Linked (ss : Sources) where
  fresh : c.Fresh prior
  prepared : Prepared c I prior
  source : SourceDevelopmentWith (policy c t prepared.plan) prepared.plan.types ss
  linked : linkSourcesWith _ _ (configured t prepared) ss = .ok source
  published : (publicNames source.development.exports).typeAt (key c.head) = some c.head

/-- Use the exact same parse for the datatype pass and the file linker. -/
def linkParsed {ss : Sources} (fs : List Surface.File) (parsed : parseSources ss = .ok fs) :
    Check (Linked c t I prior ss) := do
  if fresh : c.Fresh prior then
    let p ← Datatype.Adapter.prepareOver t (I.bind c.head c.meaning) fs (c.head :: prior)
    match h : linkFilesWith _ _ (configured t p) fs with
    | .error e => .error e
    | .ok b =>
      if found : (publicNames b.exports).typeAt (key c.head) = some c.head then
        have linked : linkSourcesWith _ _ (configured t p) ss = .ok ⟨fs, parsed, b⟩ := by
          unfold linkSourcesWith; split
          · rename_i _ eq; cases eq.symm.trans parsed
          · rename_i _ eq; cases Except.ok.inj (eq.symm.trans parsed); rw [h]; rfl
        return ⟨fresh, p, ⟨fs, parsed, b⟩, linked, found⟩
      else reject default "missing qualified opaque type declaration"
  else reject default "invalid, sized or reserved opaque client head"

/-- The client lists all registered heads of its initial model in `prior`. -/
def link (ss : Sources) : Check (Linked c t I prior ss) :=
  match h : parseSources ss with
  | .error e => .error e
  | .ok fs => linkParsed c t I prior fs h

theorem link_eq {ss fs} (parsed : parseSources ss = .ok fs) :
    link c t I prior ss = linkParsed c t I prior fs parsed := by
  unfold link; split
  · rename_i _ eq; cases eq.symm.trans parsed
  · rename_i _ eq; cases Except.ok.inj (eq.symm.trans parsed); rfl

end Silmaril.Logic.Lem.Elaboration.Opaque
