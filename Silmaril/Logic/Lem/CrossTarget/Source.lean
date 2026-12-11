module

public import Silmaril.Logic.Lem.Elaboration.File.Defs

/-! # Target sets and lexical definitions in an original Lem batch -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget

open Elaboration

/-- Walk module bodies in place. Opening or including a module does not redeclare its values. -/
def block (path : Key) : List Surface.Decl → List (Key × Surface.Decl)
  | [] => []
  | d :: ds =>
    let nested := match d with
      | ⟨_, .moduleDef x body⟩ => block (path ++ [x.val]) body
      | _ => []
    (path, d) :: (nested ++ block path ds)
termination_by ds => sizeOf ds

def declarations (fs : List Surface.File) : List (Key × Surface.Decl) :=
  fs.flatMap fun f => (moduleName f).toList.flatMap fun n => block [n] f.decls

inductive Kind where
  | spec | ordinary | inline | representation | unsupported
  deriving DecidableEq

structure Site where
  key : Key
  span : Surface.Span
  kind : Kind
  targets : Surface.Targets

/-- One row per *name* in a recursive equation group. Record unqualified
function representations even on other targets. Secondary spellings are
normalized later, using the actual publications of both selections. -/
def sites (k : Key) (d : Surface.Decl) : List Site :=
  let entry (x : String) kind ts := Site.mk (k ++ [x]) d.span kind ts
  let bindings kind ts := match inactiveBindings d.val with
    | some xs => xs.eraseDups.map fun x => entry x kind ts
    | none => [⟨k, d.span, .unsupported, ts⟩]
  match d.val with
  | .spec n .. => [entry n.val .spec .all]
  | .value (.plain ts _) | .value (.recursive ts _) => bindings .ordinary ts
  | .value (.inline ts _) => bindings .inline ts
  | .directive (.termRep t .function ⟨n, []⟩ _ _) => [entry n.val .representation (.only [t])]
  | _ => []

def inventory (fs : List Surface.File) := (declarations fs).flatMap fun (k, d) => sites k d

def Site.on (s : Site) (t : Surface.Target) : Bool := selected t s.targets

def Site.body (s : Site) : Bool := s.kind matches .ordinary | .inline

def Site.tagged (s : Site) : Bool := !(s.targets matches .all)

/-- Writes the constant's backend representation, even if the RHS is empty. -/
def Site.writes (s : Site) : Bool := s.kind matches .inline | .representation

/-- The order matters. An inline can override an ordinary body or a
fallback inline. A tagged write locks its own targets. A later unrestricted
ordinary let may not extend even an explicit Lem-only definition. -/
def Site.Separate (a b : Site) : Prop :=
  a.key = b.key → a.kind ≠ .spec →
    (b.kind = .ordinary ∨ (a.writes ∧ a.tagged ∧ b.writes)) →
    ∀ t ∈ Directives.targets, a.on t → (b.kind = .ordinary → b.tagged) ∧ b.on t = false

instance (a b : Site) : Decidable (a.Separate b) := by
  unfold Site.Separate
  infer_instance

/-- Optional §6.2.2 discipline for ordinary lets. The pinned checker
permits a fresh target-specific name without a val. -/
def Preceded (specs : List Key) : List Site → Prop
  | [] => True
  | s :: ss => (s.kind = .ordinary → s.tagged → s.key ∈ specs) ∧
      Preceded (if s.kind = .spec then s.key :: specs else specs) ss

/-- After a joint link, `compare_manual` reduces the stricter check
to this one walk. There is no need to repeat either link or recheck. -/
instance precededDecidable (specs : List Key) : (xs : List Site) → Decidable (Preceded specs xs)
  | [] => isTrue trivial
  | s :: ss =>
    let next := if s.kind = .spec then s.key :: specs else specs
    letI := precededDecidable next ss
    (inferInstance : Decidable ((s.kind = .ordinary → s.tagged → s.key ∈ specs) ∧ Preceded next ss))
termination_by structural xs => xs

structure Audit (manual : Bool) (specs : List Key) (ss : List Site) : Prop where
  named : ∀ s ∈ ss, s.kind ≠ .unsupported
  separate : ss.Pairwise Site.Separate
  preceded : manual → Preceded specs ss

/-- Retain evidence for each member while short-circuiting on the first diagnostic. -/
def checkAll {α : Type} {P : α → Prop} (f : ∀ x, Check (PLift (P x))) :
    (xs : List α) → Check (PLift (∀ x ∈ xs, P x))
  | [] => .ok ⟨by simp⟩
  | x :: xs => do
    let a ← f x
    let b ← checkAll f xs
    return ⟨List.forall_mem_cons.mpr ⟨a.down, b.down⟩⟩

def targetName : Surface.Target → String
  | .hol => "hol" | .isabelle => "isabelle" | .ocaml => "ocaml" | .coq => "coq"
  | .lem => "lem" | .tex => "tex" | .html => "html"

def checkSeparate (a b : Site) : Check (PLift (a.Separate b)) :=
  if neq : a.key ≠ b.key then .ok ⟨fun eq => (neq eq).elim⟩
  else if h : a.Separate b then .ok ⟨h⟩ else
    let overlap := Directives.targets.filter fun t =>
      a.on t && (b.on t || (!b.tagged && decide (b.kind = .ordinary)))
    let names := ", ".intercalate (overlap.map targetName)
    reject b.span s!"overlapping definitions of {repr b.key} on {names} (earlier line {a.span.start.line})"

def audit (manual : Bool) (specs : List Key) : (ss : List Site) → Check (PLift (Audit manual specs ss))
  | [] => .ok ⟨⟨by simp, .nil, fun _ => trivial⟩⟩
  | s :: ss => do
    let sep ← checkAll (checkSeparate s) ss
    if h : s.kind ≠ .unsupported then
      if pre : manual → s.kind = .ordinary → s.tagged → s.key ∈ specs then
        let more ← audit manual (if s.kind = .spec then s.key :: specs else specs) ss
        return ⟨⟨List.forall_mem_cons.mpr ⟨h, more.down.named⟩, .cons sep.down more.down.separate,
          fun m => ⟨pre m, more.down.preceded m⟩⟩⟩
      else reject s.span s!"no preceding val for target-specific {repr s.key}"
    else reject s.span "expected named top-level bindings or matching scoped pattern publications and types"

end Silmaril.Logic.Lem.CrossTarget
