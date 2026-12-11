module

public import Silmaril.Logic.Lem.Library.Collections.Adapter.Symbols
public import Silmaril.Logic.Lem.Library.Collections.Pattern.Sites
public import Silmaril.Logic.Lem.Library.Adapter.Defs

/-! # Collection declarations in the common Lem linker -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections
open Core Elaboration

def Op.publication (o : Op) : Publication where
  values := [o.slot.name]
  aliases := o.slot.ascii.toList.map fun x => (x, o.slot.key)
  metadata := if o.profile.needs.isEmpty then [] else [Classes.Adapter.qualifiedTag o.slot.name]

def imports : Surface.Target → Key → Option (List String)
  | .hol, ["Set"] => some ["lemTheory"]
  | .isabelle, ["Set"] => some ["$LIB_DIR/Lem"]
  | .hol, ["Map"] => some ["finite_mapTheory", "finite_mapLib"]
  | .hol, ["Relation"] => some ["set_relationTheory"]
  | _, _ => none

def external? (t : Surface.Target) (k : Key) : Option Op :=
  catalog.find? fun o => o.external t && o.slot.key == k

def mapToken : Surface.Target → Option String
  | .hol => some "fmap"
  | .isabelle => some "Map.map"
  | _ => none

def mapSite : Publication := {metadata := ["target_rep type map"]}

def proposal (t : Surface.Target) (s : Scope) (d : Surface.Decl) : Option Publication :=
  match d.val with
  | .spec x .. => (external? t (s.key x.val)).map Op.publication
  | .directive (.patternMatch ..) =>
    if Patterns.family s.path d.val then some Patterns.publication else none
  | .directive (.typeRep dst id _ _) =>
    if t == dst && s.path == ["Map"] && components id == ["map"] then some mapSite else none
  | .directive (.termRep dst .function id _ _) => do
    guard (t == dst)
    let k ← (s.visible.resolve d.span (components id)).toOption
    guard (k.val.dropLast == s.path && (printer? t k.val).isSome)
    return Lists.publication k.val
  | .backendModules .openImport ts names =>
    if selected t ts && imports t s.path == some names then some Library.Adapter.importSite else none
  | _ => none

/-- No foreign text justifies an equation. A scoped source specification
must resolve to the exact class and type identities of the selected slot. -/
inductive Origin (t : Surface.Target) (s : Scope) (info : Classes.Adapter.Inventory) (o : Op) :
    Surface.DeclNode → Prop where
  | spec {x ascii ty} (a : Classes.Source.SignatureIn s.visible (Classes.Adapter.lookupClass s.visible info.classes) ty) :
      o.external t = true → s.key x.val = o.slot.key → ascii = o.slot.ascii →
      s.available x.val = true → s.validAlias x.val ascii = true →
      a.qualified = o.slot.profile → project info.context a.qualified = o.profile →
      Origin t s info o (.spec x ascii ty)

/-- Compare the body and requirements separately after aligning just the
arity. Compare method lists, flags and parameter positions independently.
This avoids casting data by extensional equality of nominal type vectors. -/
def sameProfile : DecidableEq Classes.Qualified
  | ⟨⟨n, x⟩, qs⟩, ⟨⟨m, y⟩, rs⟩ =>
    if h : n = m then by
      subst m
      letI : DecidableEq (Classes.Requirement n)
        | ⟨⟨path, ms, flag⟩, i⟩, ⟨⟨path', ms', flag'⟩, j⟩ =>
          decidable_of_iff (path = path' ∧ ms = ms' ∧ flag = flag' ∧ i = j) (by simp [and_assoc])
      exact decidable_of_iff (x = y ∧ qs = rs) (by simp)
    else isFalse (fun e => h (congrArg (fun q : Classes.Qualified => q.plain.arity) e))

/-- Check a source slot independently of the availability of a value. -/
def checkSource (t : Surface.Target) (s : Scope) (info : Classes.Adapter.Inventory) (o : Op)
    (d : Surface.Decl) : Check (PLift (Origin t s info o d.val)) :=
  match d with
  | ⟨span, .spec x ascii ty⟩ => do
    let sig ← Classes.Source.signatureIn s.visible (Classes.Adapter.lookupClass s.visible info.classes)
      (1 + (span.stop.offset - span.start.offset)) ty
    letI := sameProfile
    if ok : o.external t = true ∧ s.key x.val = o.slot.key ∧ ascii = o.slot.ascii ∧
        s.available x.val = true ∧ s.validAlias x.val ascii = true ∧ sig.qualified = o.slot.profile ∧
        project info.context sig.qualified = o.profile then
      return ⟨by
        obtain ⟨on, key, alt, free, valid, profile, projected⟩ := ok
        exact .spec sig on key alt free valid profile projected⟩
    else reject span ("incorrect collection specification for " ++ x.val)
  | d => reject d.span "expected a collection specification"

variable {D : TypeModel} {t : Surface.Target} (lib : Supply D)

inductive Declaration (t : Surface.Target) : Frame → Scope → Surface.Decl → Publication → Frame → Prop where
  | imports {s span ts names w} : selected t ts = true → imports t s.path = some names →
      Declaration t w s ⟨span, .backendModules .openImport ts names⟩ Library.Adapter.importSite w
  | family {s span ts ex id ps cs elim w} :
      Patterns.family s.path (.directive (.patternMatch ts ex id ps cs elim)) = true →
      Patterns.checked t w s = true → Lists.free s Patterns.publication = true →
      Declaration t w s ⟨span, .directive (.patternMatch ts ex id ps cs elim)⟩ Patterns.publication w
  | mapType {s span dst id loc token w} :
      (t == dst) = true → s.path = ["Map"] → components id = ["map"] →
      s.exports.symbols.types.lookup "map" = some mapHead →
      TypeIn s.visible ["k", "v"] (Directives.Linker.appliedSource id ["k", "v"]) (mapTy (.param 0) (.param 1)) →
      mapToken t = some token → Maps w.types → Lists.free s mapSite = true →
      Declaration t w s ⟨span, .directive (.typeRep dst id [] ⟨loc, .backend token []⟩)⟩ mapSite w
  | printer {s span dst id xs rhs w k e pr} :
      (t == dst) = true → s.visible.Resolves (components id) k →
      printer? t k = some pr → printerSlot? k = some e → e.key = k →
      matchesSite t s id xs rhs e pr = true →
      (w.lookup k).map Sigma.fst = some e.selected.lower → Lists.free s (Lists.publication k) = true →
      Declaration t w s ⟨span, .directive (.termRep dst .function id xs rhs)⟩ (Lists.publication k) w
  | op {r} (cls : Component (Classes.Adapter.rules t) r D) (w : World) (hr : w.rules = some r)
      {s d} (o : Op) (h : (lib o).isSome) {v : World} (ext : Extension w v) :
      Origin t s (Classes.Adapter.inventory (cls.readNotes hr) s.visible) o d.val →
      w.lookup o.slot.key = none → Realized o ((lib o).get h) v.frame →
      Declaration t w.frame s d o.publication
        (v.prepend (cls.note (ext.rules_eq.trans hr) (.definition o.slot.key o.profile))).frame

def rules (t : Surface.Target) : Rules where
  target := t
  basis := Basis.onWith (model lib) (symbolEq lib)
  declaration := Declaration lib t

variable {r : Rules} (inc : Component (rules lib t) r D) (cls : Component (Classes.Adapter.rules t) r D)

def install (carrier : Option (PLift (Maps D))) (w : World) (hr : w.rules = some r) (hd : w.types = D)
    (s : Scope) (d : Surface.Decl) (p : Publication) :
    Check { i : Installation w s d p // Declaration lib t w.frame s d p i.world.frame } :=
  match d with
  | ⟨span, .directive (.patternMatch ts ex id ps cs elim)⟩ =>
    if ok : Patterns.family s.path (.directive (.patternMatch ts ex id ps cs elim)) = true ∧
        Patterns.checked t w.frame s = true ∧ Lists.free s Patterns.publication = true ∧
        p = Patterns.publication then
      have law : Declaration lib t w.frame s ⟨span, .directive (.patternMatch ts ex id ps cs elim)⟩ p w.frame :=
        ok.2.2.2.symm ▸ .family ok.1 ok.2.1 ok.2.2.1
      .ok ⟨⟨w, .id w, r, hr, inc.rules.2.2.1 _ _ _ _ _ law⟩, law⟩
    else reject span "invalid Set pattern family or missing preceding constructors"
  | ⟨span, .backendModules .openImport ts names⟩ =>
    if ok : selected t ts = true ∧ imports t s.path = some names ∧ p = Library.Adapter.importSite then
      if (s.exports.symbols.sources.lookup (s.key "backend imports")).isSome then
        reject span "duplicate collection theory imports"
      else
        have law : Declaration lib t w.frame s ⟨span, .backendModules .openImport ts names⟩ p w.frame :=
          ok.2.2.symm ▸ .imports ok.1 ok.2.1
        .ok ⟨⟨w, .id w, r, hr, inc.rules.2.2.1 _ _ _ _ _ law⟩, law⟩
    else reject span "incorrect collection theory imports"
  | ⟨span, .directive (.typeRep dst id [] ⟨loc, .backend token []⟩)⟩ =>
    match carrier with
    | none => reject span "no checked carrier for Map.map"
    | some maps =>
      (lowerTypeIn s.visible ["k", "v"] 8
        ⟨loc, Directives.Linker.appliedSource id ["k", "v"]⟩).bind fun ⟨a, formed⟩ =>
      if ok : (t == dst) = true ∧ s.path = ["Map"] ∧ components id = ["map"] ∧
          s.exports.symbols.types.lookup "map" = some mapHead ∧ a = mapTy (.param 0) (.param 1) ∧
          mapToken t = some token ∧ Lists.free s mapSite = true ∧ p = mapSite then
        have law : Declaration lib t w.frame s ⟨span, .directive (.typeRep dst id [] ⟨loc, .backend token []⟩)⟩ p w.frame := by
          obtain ⟨on, owner, name, declared, eq, tok, free, pub⟩ := ok
          exact pub.symm ▸ .mapType on owner name declared (eq ▸ formed) tok (Eq.mpr (congrArg Maps hd) maps.down) free
        .ok ⟨⟨w, .id w, r, hr, inc.rules.2.2.1 _ _ _ _ _ law⟩, law⟩
      else reject span "invalid Map.map type representation"
  | ⟨span, .directive (.termRep dst .function id xs rhs)⟩ =>
    (s.visible.resolve span (components id)).bind fun ⟨k, resolves⟩ =>
    match shape : printer? t k, slot : printerSlot? k with
    | some pr, some e =>
      if ok : (t == dst) = true ∧ e.key = k ∧ matchesSite t s id xs rhs e pr = true ∧
          (w.lookup k).map Sigma.fst = some e.selected.lower ∧ Lists.free s (Lists.publication k) = true ∧
          p = Lists.publication k then
        have law : Declaration lib t w.frame s ⟨span, .directive (.termRep dst .function id xs rhs)⟩ p w.frame := by
          obtain ⟨on, key, valid, known, free, pub⟩ := ok
          exact pub.symm ▸ .printer on resolves shape slot key valid known free
        .ok ⟨⟨w, .id w, r, hr, inc.rules.2.2.1 _ _ _ _ _ law⟩, law⟩
      else reject span ("unexpected collection representation, duplicate or missing definition of " ++ e.name)
    | _, _ => reject span "unknown collection representation"
  | ⟨span, .spec x ascii ty⟩ => do
    let some o := external? t (s.key x.val) | reject span "unknown collection external"
    let info := Classes.Adapter.inventory (cls.readNotes hr) s.visible
    (checkSource t s info o ⟨span, .spec x ascii ty⟩).bind fun source => do
      if pub : p = o.publication then
        if h : (lib o).isSome then
          match fresh : w.lookup o.slot.key with
          | some _ => reject span "duplicate collection external"
          | none =>
            let i := includeThrough (inc.includes hr hd) (Basis.onSelf (model lib))
            let u := (body lib o h).map i.hom
            let v := w.extend o.slot.key o.profile.lower u
            let ext : Extension w v := .add _ _ _ u fresh
            let note := cls.note (ext.rules_eq.trans hr) (.definition o.slot.key o.profile)
            have law : Declaration lib t w.frame s ⟨span, .spec x ascii ty⟩ p (v.prepend note).frame :=
              pub.symm ▸ .op cls w hr o h ext source.down fresh (realize lib i o h)
            return ⟨⟨_, ext.comp (.note v note), r, hr, inc.rules.2.2.1 _ _ _ _ _ law⟩, law⟩
        else reject span ("missing collection interpretation for " ++ o.slot.owner ++ "." ++ x.val)
      else reject span "incorrect collection publication"
  | d => reject d.span "expected a collection specification or theory import"

def hooks (carrier : Option (PLift (Maps D)) := none) : Hooks (some r) D where
  plan _ s d := (proposal t s d).map Except.ok
  install w hr hd s d p _ :=
    if proposal t s d == some p then
      some ((install lib inc cls carrier w hr hd s d p).map Subtype.val)
    else none

/-- Prepend to the selected policy. Read and write its existing class log. -/
def over (a : Elaboration.Adapter r D) (c : Component (Classes.Adapter.rules t) r D)
    (carrier : Option (PLift (Maps D)) := none) :
    Elaboration.Adapter ((rules lib t).union r c.rules.1) D := fun _ i =>
  let h : (rules lib t).target = r.target := c.rules.1
  let rest := (Component.right h).trans i
  (hooks lib ((Component.left h).trans i) (c.trans rest) carrier).orElse (a _ rest)

end Silmaril.Logic.Lem.Library.Collections
