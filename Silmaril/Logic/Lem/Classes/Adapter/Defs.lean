module

public import Silmaril.Logic.Lem.Classes.Adapter.Claims
public import Silmaril.Logic.Lem.Classes.Adapter.Mixed
public import Silmaril.Logic.Lem.Classes.Adapter.Receiver
public import Silmaril.Logic.Lem.Classes.Adapter.Numerals

/-! # Type classes in the standard Lem file linker -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Adapter
open Elaboration (Frame World Rules Namespace Scope Publication Extension NoteMap Component reject)

/-- Replay the preceding component history. Lem restricts source module
names per file, but carries all earlier instances into each checking job.
The namespace argument keeps the same interface as lexical clients. -/
def inventory (notes : List Note) (_ns : Namespace) : Inventory :=
  notes.foldr (fun n info => info.add n) ({} : Inventory)

/-- Recheck a qualified installation job with updated choices. Pass the
inventory visible at the intended cutoff and the original job scope.
The latter fixes source name resolution even after a later open. -/
def Retranslated (w : World) (info : Inventory) (s : Scope) (d : Surface.Decl)
    (out : Backend.Declaration w.frag) : Prop :=
  ∃ x rhs ps, binding d.val = some (x, rhs) ∧ replacement s d.val = none ∧
    info.original s (s.key (primary s x)) = some (ps, out.1) ∧
    Defines w info.context s.visible rhs (some (ps, out.1)) out

def retranslate (w : World) (info : Inventory) (s : Scope) (d : Surface.Decl) (fuel := 512) :
    Elaboration.Check {out // Retranslated w info s d out} :=
  match hb : binding d.val, hr : replacement s d.val with
  | some (x, rhs), none =>
    match hs : info.original s (s.key (primary s x)) with
    | none => reject d.span "missing original qualified binding"
    | some (ps, q) => do
      let ⟨out, ho⟩ ← definition w info.context s.visible rhs (some (ps, q)) fuel (some (s.key (primary s x)))
      have eq : q = out.1 := by
        obtain ⟨_, _, _, _, _, _, ha, _⟩ := ho
        exact ha.1
      return ⟨out, x, rhs, ps, hb, hr, eq ▸ hs, eq ▸ ho⟩
  | _, _ => reject d.span "expected an original value declaration"

/-- The projection names the class summand of a combined policy. It
must recover every class note that the same embedding writes. -/
inductive ExpressionRule :
    (f : Frame) → Namespace → (ps ls : List String) → (Γ : Core.Ctx ps.length ls.length) →
    Surface.ExprNode → (a : Core.Ty ps.length) → Core.Term f.frag Γ a → Prop where
  | mk {policy : Rules} (w : World) (hr : w.rules = some policy) (m : NoteMap Note policy.Note)
      {ns ps ls Γ e a t} :
      Expression w (inventory ((w.notesFor hr).filterMap m.get?) ns).context ns ps ls Γ e a t →
      ExpressionRule w.frame ns ps ls Γ e a t
  | numeral {policy base} (w : World) (hr : w.rules = some policy) (m : NoteMap Note policy.Note)
      {hd : w.types = Library.Scalar.types base} (lib : Library.Adapter.Imports base w hd)
      {ns ps ls Γ raw k a t} :
      Converted (inventory ((w.notesFor hr).filterMap m.get?) ns).context ns lib (dictionaries ls Γ) k t →
      ExpressionRule w.frame ns ps ls Γ (.lit (.num raw k)) a t

/-- Use the original application and argument premises when the
dictionary choice needs information lost in the Core product type. -/
inductive ApplicationRule :
    (f : Frame) → Namespace → (ps ls : List String) → (Γ : Core.Ctx ps.length ls.length) →
    Surface.ExprNode → (a : Core.Ty ps.length) → Core.Term f.frag Γ a → List (Elaboration.Premise f.frag ps) → Prop where
  | mk {policy : Rules} (w : World) (hr : w.rules = some policy) (m : NoteMap Note policy.Note)
      {ns ps ls Γ δ f x a key t cs} :
      KeyedApplication w (inventory ((w.notesFor hr).filterMap m.get?) ns).context ns ps ls Γ
        (Inputs w (inventory ((w.notesFor hr).filterMap m.get?) ns).context ns ps ls Γ) δ (.app f x) key t cs →
      ApplicationRule w.frame ns ps ls Γ (.app f x) a t cs
  | reference {policy : Rules} (w : World) (hr : w.rules = some policy) (m : NoteMap Note policy.Note)
      {ns ps ls Γ δ f x b}
      (ref : KeyedReference w (inventory ((w.notesFor hr).filterMap m.get?) ns).context ns ps ls Γ δ f x b)
      (head : Core.Term w.frag Γ (.arr (ref.scheme.body.subst ref.args) b)) :
      ApplicationRule w.frame ns ps ls Γ (.app f x) b (ref.apply head) [⟨ls, Γ, f.val, _, head⟩]

/-- Preserve the definition note used by qualification clients. The
extra note carries grouping only when the source justifies it. -/
def record {policy : Rules} (v : World) (hr : v.rules = some policy)
    (m : NoteMap Note policy.Note) (n : Note) (extra : Option Note) : World :=
  let u := v.prepend (v.noteOf hr (m.put n))
  match extra with
  | none => u
  | some e => u.prepend (v.noteOf hr (m.put e))

def recording {policy : Rules} (v : World) (hr : v.rules = some policy)
    (m : NoteMap Note policy.Note) (n : Note) : (extra : Option Note) → Extension v (record v hr m n extra)
  | none => .note v _
  | some _ => (Extension.note v _).comp (.note _ _)

/-- The typed log must grow by the very note whose publication and
definition(s) have been justified in the preceding scope. -/
inductive DeclarationRule (t : Surface.Target) :
    Frame → Scope → Surface.Decl → Publication → Frame → Prop where
  | mk {policy : Rules} (w : World) (hr : w.rules = some policy) (m : NoteMap Note policy.Note)
      {s d p v note} (f : Extension w v)
      {extra : Option {e // InferredNote (inventory ((w.notesFor hr).filterMap m.get?) s.visible) s d note e}} :
      Installs t w s d (inventory ((w.notesFor hr).filterMap m.get?) s.visible) p v note →
      DeclarationRule t w.frame s d p (record v (f.rules_eq.trans hr) m note (extra.map Subtype.val)).frame

inductive StepRule :
    (w : Frame) → Scope → Surface.Decl → Publication → Frame → List (Elaboration.DeclPremise w.frag) → Prop where
  | mk {policy : Rules} (w : World) (hr : w.rules = some policy) (m : NoteMap Note policy.Note)
      {s d p v note cs} (f : Extension w v)
      {extra : Option {e // InferredNote (inventory ((w.notesFor hr).filterMap m.get?) s.visible) s d note e}} :
      Mixed w s d (inventory ((w.notesFor hr).filterMap m.get?) s.visible) p v note cs →
      StepRule w.frame s d p (record v (f.rules_eq.trans hr) m note (extra.map Subtype.val)).frame cs

/-- Scope-only hints for callers without a frame. The claim checker
uses `claimScheme` with the frozen inventory and selected leaves. -/
def claimInputs (q : Qualified) : Elaboration.SourceInputs q.plain := fun {n} σ =>
  q.needs.flatMap fun p =>
    let a := Inference.Pattern.encode (n := 0) (fun i => .var i.val) (σ p.param)
    (List.finRange n).filterMap fun i =>
      let req : Requirement n := ⟨p.cls, i⟩
      if a.vars.contains i.val then some (dictionaryName req, req.goal.dict) else none

def rules (t : Surface.Target) : Rules where
  target := t
  Note := Note
  sourceScheme ns k s :=
    let owner := ((ns.moduleAt k.dropLast).map Subtype.val).getD ns
    (publicQualification t ns owner k s).map fun q => ⟨q.plain, @claimInputs q⟩
  claimScheme notes f ns k s := claimOffer f (inventory notes ns) k s
  reserved := reserved
  declaration := DeclarationRule t
  declarationStep := StepRule
  expression := ExpressionRule
  step := ApplicationRule

/-- Use the same rules for the common checker and for clients of
`Hooks.expression`. The latter have no local grouping evidence. -/
def expressionKeys {t policy D} (inc : Component (rules t) policy D) (fuel : Nat)
    (w : World) (hr : w.rules = some policy) : Elaboration.KeyExpressionHook w :=
  fun ns ps go ls Γ δ e hint =>
    let ctx := (inventory (inc.readNotes hr) ns).context
    let ordinary := fun (t : Surface.Expr) => expressionWith w ctx ns ps ls Γ t hr
      (fun _ _ _ h => inc.rules.2.1 _ _ _ _ _ _ _ _ (.mk w hr inc.notes h)) go fuel hint δ
    match e with
    | ⟨span, .app f x⟩ =>
      keyedApp ctx go (inputReader ctx fuel) δ fuel hr f x
        (fun _ _ _ _ h => inc.rules.2.2.2 _ _ _ _ _ _ _ _ _ (.mk w hr inc.notes h)) hint <|>
      referenceApp ctx go δ fuel hr f x
        (fun _ ref head => inc.rules.2.2.2 _ _ _ _ _ _ _ _ _ (.reference w hr inc.notes ref head)) <|>
      ordinary ⟨span, .app f x⟩
    | t => ordinary t

/-- Construct the extension and its destination together. When no key
is inferred the runtime then reduces through a single `World.prepend`
without repeatedly inspecting the optional history in dependent casts. -/
def writeNotes {t policy D} (inc : Component (rules t) policy D)
    (v : World) (hr : v.rules = some policy) (n : Note) (extra : Option Note) :
    Σ u : World, {_f : Extension v u // u = record v hr inc.notes n extra} :=
  match extra with
  | none => ⟨_, .note v (inc.note hr n), rfl⟩
  | some e => ⟨_, recording v hr inc.notes n (some e), rfl⟩

def hooks {t policy D} (inc : Component (rules t) policy D) (fuel := 512) :
    Elaboration.Hooks (some policy) D where
  plan _ s d :=
    if handles s d fuel then some (plan t s d fuel) else none
  installKeys w hr _ s d p go :=
    if handles s d fuel then some <| do
      let info := inventory (inc.readNotes hr) s.visible
      match change t w s d info fuel with
      | .ok ⟨v, f, expected, note, h⟩ =>
        if eq : expected = p then
          let extra := inferredNote info s d note
          let ⟨u, ext, hu⟩ := writeNotes inc v (f.rules_eq.trans hr) note (extra.map Subtype.val)
          have decl : (rules t).declaration w.frame s d p u.frame :=
            hu.symm ▸ .mk w hr inc.notes f (extra := extra) (eq ▸ h)
          return ⟨_, f.comp ext, policy, hr, .inl (inc.rules.2.2.1 _ _ _ _ _ decl)⟩
        else reject d.span "publication disagrees with the frozen class signature"
      | .error err =>
        unless d.val matches .instanceDef .. | .value .. do throw err
        let ⟨v, f, expected, note, cs, h, ok⟩ ← mixed w s d info go fuel
        if eq : expected = p then
          let extra := inferredNote info s d note
          let ⟨u, ext, hu⟩ := writeNotes inc v (f.rules_eq.trans hr) note (extra.map Subtype.val)
          have decl : (rules t).declarationStep w.frame s d p u.frame cs :=
            hu.symm ▸ .mk w hr inc.notes f (extra := extra) (eq ▸ h)
          return Elaboration.Installation.step (f.comp ext) hr cs (inc.declarationStep _ _ _ _ _ _ decl) ok
        else reject d.span "publication disagrees with the checked class body"
    else none
  expressionGroup _ hr _ ns _ go _ _ δ e hint _ :=
    match e with
    | ⟨_, .app f x⟩ => if bareCallback x.val then
        callbackApp (inventory (inc.readNotes hr) ns).context go δ fuel f x hint
      else none
    | _ => none
  expressionKeys w hr _ := expressionKeys inc fuel w hr
  expression w hr _ ns ps go ls Γ := expressionKeys inc fuel w hr ns ps go ls Γ (.empty Γ)

/-- Compose with the regular hooks in a policy containing both
components. The scalar inclusion identifies the payload's exact model. -/
def numerals {t policy D base} (cls : Component (rules t) policy D)
    (scalar : Component (Library.Adapter.rules t base) policy D)
    (types : D = Library.Scalar.types base) (fuel := 512) : Elaboration.Hooks (some policy) D where
  expression w hr hd ns ps _ ls Γ e hint :=
    match e with
    | ⟨span, .lit (.num _ k)⟩ => some <| do
      let some a := hint | reject span "numeric literal needs a determined type"
      let i : Component (Library.Adapter.rules t base) policy (Library.Scalar.types base) := types ▸ scalar
      let lib := Elaboration.includeThrough (i.includes hr (hd.trans types)) (Library.Adapter.ownBasis t base)
      let ctx := (inventory (cls.readNotes hr) ns).context
      let ⟨u, h⟩ ← convert ctx ns lib (dictionaries ls Γ) span fuel k a
      return ⟨a, Elaboration.Checked.adapt u hr (cls.rules.2.1 _ _ ps ls _ _ _ _ (.numeral w hr cls.notes lib h))⟩
    | _ => none

def adapter (t : Surface.Target) (D : Core.TypeModel) (fuel := 512) :
    Elaboration.Adapter (rules t) D := fun _ inc => hooks inc fuel

end Silmaril.Logic.Lem.Classes.Adapter
