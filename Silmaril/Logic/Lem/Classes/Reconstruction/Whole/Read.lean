module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Defs
public import Silmaril.Logic.Lem.Classes.Reconstruction.Indexed.Read

/-! # Reading an actual class-adapter installation in its lexical world -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Whole
open Core Elaboration Lem.Reconstruction.Expression
open Linked (qualified namedTerm locals)

variable {w v : World} {t : Surface.Target} {r : Elaboration.Rules} {D : TypeModel}

def notes? : {w v : World} → (f : Extension w v) → Option (PLift (Notes f))
  | _, _, .note .. => some ⟨.one⟩
  | _, _, .comp f g => do
    let ⟨a⟩ ← notes? f
    let ⟨b⟩ ← notes? g
    return ⟨.comp a b⟩
  | _, _, _ => none

def added? (k : Key) (sig : Scheme) :
    {w v : World} → (f : Extension w v) → Option {b // Adds w k sig b f}
  | _, _, .comp (.add _ j a b h none) post =>
    letI := Library.Adapter.sameScheme
    if eq : j = k ∧ a = sig then by
      obtain ⟨rfl, rfl⟩ := eq
      exact (notes? post).map fun n => ⟨b, .mk h post n.down⟩
    else none
  | _, _, _ => none

def written? : (node : Surface.DeclNode) → Option {b // Written b node}
  | .value (.plain _ b) => some ⟨b, .plain⟩
  | .value (.inline _ b) => some ⟨b, .inline⟩
  | .value (.transform .all b) => some ⟨b, .transform⟩
  | _ => none

theorem replacement_rhs {s node k rhs x e}
    (hr : Adapter.replacement s node = some (k, rhs)) (hb : Adapter.binding node = some (x, e)) :
    rhs = e := by
  unfold Adapter.replacement at hr
  split at hr <;> simp_all [Adapter.binding, Option.bind_eq_some_iff]
  grind

variable (inc : Component (Adapter.rules t) r D) (f : Extension w v)
    (on : w.rules = some r) (hd : w.types = D) (s : Scope) (d : Surface.Decl) (p : Publication)

/-- The plain scheme, names and ordered requirements are proposals.
Compare against the frozen specification (if any) and the fresh note. -/
def header? (sig : Elaboration.Signature) (needs : List (Requirement sig.params.length)) :
    Option (Header inc f s d p) := do
  let ⟨b, hb⟩ ← written? d.val
  let old := Adapter.inventory (inc.readNotes on) s.visible
  let now := Adapter.inventory (inc.readNotes (f.rules_eq.trans on)) s.visible
  let q := qualified sig needs
  if ok : Elaboration.active t d.val ∧ q.Valid then
    match wrap : bindingRhs b with
    | none => none
    | some (x, rhs) =>
      have bind := hb.binding.trans wrap
      match repl : Adapter.replacement s d.val with
      | none =>
        let y := Adapter.primary s x
        let k := s.key y
        if recorded : Adapter.definitionNames y = p ∧ old.context.qualified.lookup k = none ∧
            now.context.qualified.lookup k = some q then
          if decl : old.spec s y = some (sig.params, q) ∨ old.spec s y = none ∧
              sig.params = inferredNames q.plain.arity ∧ ∀ i : Fin q.plain.arity, i.val ∈ parameters q.plain then
            some ⟨on, hd, ok.1, b, hb, x, rhs, wrap, sig, needs, ok.2, k, .definition k q,
              recorded.1 ▸ .value x rhs sig.params q bind repl decl, recorded.2⟩
          else none
        else none
      | some (k, _) =>
        let j := Adapter.alternative k
        if recorded : Adapter.replacementNames k = p ∧ old.original s k = some (sig.params, q) ∧
            old.context.replacements.lookup k = none ∧ now.context.replacements.lookup k = some j then
          let ⟨sym, hs⟩ ← Link.qualified? w k q
          have same := replacement_rhs repl bind
          return ⟨on, hd, ok.1, b, hb, x, rhs, wrap, sig, needs, ok.2, j, .replacement k,
            recorded.1 ▸ .replacement k rhs (sig.params, q) sym (same ▸ repl) recorded.2.1 hs, recorded.2.2⟩
        else none
  else none

/-- Discover a candidate without deriving a qualification from erasure. -/
def discover? : Option (Header inc f s d p) := do
  let (x, _) ← Adapter.binding d.val
  let old := Adapter.inventory (inc.readNotes on) s.visible
  let now := Adapter.inventory (inc.readNotes (f.rules_eq.trans on)) s.visible
  let y := Adapter.primary s x
  let (ps, q) ← match Adapter.replacement s d.val with
    | none => old.spec s y <|> now.original s (s.key y)
    | some (k, _) => old.original s k
  if h : q.plain.arity = ps.length then
    header? inc f on hd s d p ⟨ps, h ▸ q.plain.body⟩ (h ▸ q.needs)
  else none

variable {inc f s d p} (x : Header inc f s d p)

def Header.read? (P : Profile r D) (ext : Read.Step w s.visible (x.expr P).code (x.expr P).ready)
    (fuel := 256) : Option (Body P x) := do
  let some ⟨b, hb⟩ := added? x.key x.q.lower f | none
  let some ⟨u, hu⟩ := openArgs? (a := x.sig.result) (x.q.domains Ty.param) b | none
  let a ← Read.read w s.visible _ _ ext fuel (Adapter.slots x.q) (locals x.q) x.rhs.val (namedTerm x.q u)
  return ⟨u, hu.symm ▸ hb, a⟩

end Silmaril.Logic.Lem.Classes.Reconstruction.Whole
