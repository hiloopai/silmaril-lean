module

public import Silmaril.Logic.Lem.Elaboration.Layout.Thms
public import Silmaril.Logic.Lem.Elaboration.Thms
import Silmaril.Proofs.Logic.Lem.NameRestriction.CharacterClasses
import Silmaril.Proofs.Logic.Lem.NameRestriction.Rules
import Silmaril.Proofs.Logic.Lem.NameRestriction.Validation
import Silmaril.Proofs.Logic.Lem.NameRestriction.Input
import Silmaril.Proofs.Logic.Lem.NameRestriction.Sites
import Silmaril.Proofs.Logic.Lem.NameRestriction.Inventory

/-! # Name validation at actual typed binders and their uses -/

public section
namespace Silmaril.Logic.Lem.NameRestriction
open Core Elaboration

/-- Exact syntax after the opening bracket, including the quantifier and optional anchor. -/
theorem class?_iff {cs g} : class? cs = some g ↔ ClassSyntax cs g :=
  Proofs.class_iff

theorem CharClass.matches_iff (g : CharClass) (xs : List Char) :
    g.matches xs ↔ ∃ ys, ys <+: xs ∧ (g.anchored → ys = xs) ∧
      g.count.allows ys.length ∧ ∀ c ∈ ys, g.accepts c :=
  Proofs.matches_iff g xs

theorem Rule.fromClass_iff (name : String) (pre : List Char) (g : CharClass) :
    (Rule.fromClass pre g).Admits name ↔ pre <+: name.toList ∧ g.matches (name.toList.drop pre.length) :=
  Proofs.fromClass_iff name pre g

/-- Exact grammar for one branch. Matching starts at offset zero. -/
theorem atom?_iff {cs r} : atom? cs = some r ↔ Atom cs r :=
  ⟨Proofs.sound, Proofs.complete⟩

/-- All branches after splitting on the source spelling of Str alternation. -/
theorem rule?_iff {s r} : rule? s = some r ↔ Parses (alternatives s) r :=
  Proofs.parses_iff

section
variable {F G : Fragment} {n : Nat} {ls : List String} {ns : Namespace}
    {Γ : Ctx n ls.length} {t : Linked F n ls.length}
    {e : Surface.ExprNode} {xs ys : List (Site n)} {rs : Table}

/-- Even when a pattern ignores the input, each local use in the source
has its ambient domain. No branch or field can hide an unchecked binder. -/
theorem input_iff (e : Surface.Expr) :
    (∃ xs, scrutinee? ls Γ e = some xs ∧ ∀ i ∈ xs, Allowed rs i.type i.name.val) ↔
      InputNames rs ls Γ e.val :=
  Proofs.input_iff e

/-- The sites belong to the checked body independently of the traversal budget. -/
theorem Sites.unique (a : Sites ns ls Γ e t xs) (b : Sites ns ls Γ e t ys) : xs = ys :=
  Proofs.Sites_unique a b

/-- Reallocation of globals preserves local names, locations and types. -/
theorem Sites.map (f : Hom F G) (h : Sites ns ls Γ e t xs) : Sites ns ls Γ e (t.map f) xs :=
  Proofs.Sites_map f h

/-- With sufficient depth the traversal returns exactly the declaratively aligned sites. -/
theorem Sites.collect (h : Sites ns ls Γ e t xs) :
    ∃ k, ∀ fuel ≥ k, NameRestriction.collect ns fuel ls Γ e t = some ⟨xs, h⟩ :=
  Proofs.eventually h

/-- Exact validation of the supported lowering relation, allowing the depth budget to vary. -/
theorem validate_iff {expr : Surface.Expr} :
    (∃ fuel, (validate ns rs fuel ls Γ expr t).isOk) ↔ Safe rs ns ls Γ expr.val t :=
  Proofs.valid_iff

/-- Every aligned site satisfies all restrictions at its nominal type head. -/
theorem Safe.every (ok : Safe rs ns ls Γ e t) (h : Sites ns ls Γ e t xs) :
    ∀ x ∈ xs, Allowed rs x.type x.name.val :=
  Proofs.Safe_every ok h

theorem Safe.map (f : Hom F G) (ok : Safe rs ns ls Γ e t) : Safe rs ns ls Γ e (t.map f) :=
  Proofs.Safe_map f ok

/-- The variable is the nearest binder with that spelling, at its actual context type. -/
theorem Safe.local {p i} (h : Safe rs ns ls Γ (.ident p) (.var (F := F) i)) :
    p.rest = [] ∧ ls.finIdxOf? p.root.val = some i ∧ Allowed rs (Γ i) p.root.val :=
  Proofs.Safe_local h

/-- A constant has no spelling restriction, regardless of its result type. -/
theorem Safe.global_iff {p} {r : Ref F n} :
    Safe rs ns ls Γ (.ident p) (.global r) ↔ ls.finIdxOf? p.root.val = none := by
  refine ⟨?_, fun h => ⟨[], .global h, by simp⟩⟩
  rintro ⟨_, h, _⟩
  cases h; assumption

/-- A checked ascription neither introduces a name nor hides a binder. -/
theorem Safe.typed_iff {u : Surface.Expr} {ty} :
    Safe rs ns ls Γ (.typed u ty) t ↔ Safe rs ns ls Γ u.val t := by
  refine ⟨?_, fun ⟨xs,h,ok⟩ => ⟨xs, .typed h, ok⟩⟩
  rintro ⟨xs, h, ok⟩
  cases h; exact ⟨xs, by assumption, ok⟩

/-- The declared parameter must match even if the body does not use it. -/
theorem Safe.lambda {p rest body a t' x ty} (spell : simple p = some (x, ty))
    (h : Safe rs ns ls Γ (.lambda (p :: rest) body) (.lam (F := F) a t')) :
    Allowed rs a x.val ∧ Safe rs ns (x.val :: ls) (Γ.push a) (curry rest body).val t' :=
  Proofs.Safe_lambda spell h

/-- Check the new binding, its right-hand side and the scope in which it is visible. -/
theorem Safe.letIn {b body a t' rhs u x} (spell : bindingRhs b = some (x, rhs))
    (var : ns.constructorAt [x.val] = none)
    (h : Safe rs ns ls Γ (.letIn b body) (.app (.lam (F := F) a t') u)) :
    Allowed rs a x.val ∧ Safe rs ns ls Γ rhs.val u ∧ Safe rs ns (x.val :: ls) (Γ.push a) body.val t' :=
  Proofs.Safe_letIn spell var h

/-- Includes the inferred domains of universally closed claims. -/
theorem CodeOK.obligation {w jobs v} {code : Code w jobs v} (h : CodeOK rs code)
    (c : Obligation v) (mem : c ∈ code.obligations) : BodyOK rs c.body :=
  Proofs.CodeOK_obligation h c mem

/-- Inspect the actual concrete term after subsequent jobs have renamed its globals. -/
theorem CodeOK.claim {w jobs v} {code : Code w jobs v} (h : CodeOK rs code)
    (c : Claim v) (mem : c ∈ code.claims) : Safe rs c.scope [] Fin.elim0 c.source.val c.term.erase :=
  Proofs.CodeOK_claim h c mem

end

section
variable {rs : Table} {w v z : World} {k : Key} {ns : Namespace}
  {spec : Option Signature} {e : Surface.Expr}

/-- The checked body denotes the named symbol in the final runtime at every assignment. -/
theorem CodeOK.definition {jobs} {code : Code w jobs v} (ok : CodeOK rs code)
    (tail : Extension v z) (job : Job.definition k ns spec e ∈ jobs) :
    DefinitionOK rs z k ns e :=
  Proofs.CodeOK_definition ok tail job

end

variable {k : Key} {d : Surface.TypeDef} {ds : List Surface.TypeDef}
    {label : Surface.Name} {pat : String} {r : Rule}

variable {t : Surface.Target} {reg out : Registry} {w v : World} {f : Surface.File}
    {fs : List Surface.File}

/-- Every source type declaration, including inside a nested module, contributes its rule. -/
theorem local_entry (a : TypedFile t reg w f v)
    (src : Occurs (.types ds) [a.name] f.decls k) (mem : d ∈ ds)
    (sect : d.nameSection = some (label, pat)) (pattern : rule? pat = some r) (nontrivial : r ≠ .begins []) :
    (k ++ [d.name.val], r) ∈ a.jobs.flatMap introduced :=
  Proofs.local_entry a src mem sect pattern nontrivial

/-- Canonical keys and restrictions are imported together, including transitive requirements. -/
theorem imported {x : String} {i : Interface} {jobs} {a : Key × Rule}
    (member : (x, i) ∈ reg) (visible : x ∈ accessible reg (f.imports.map components))
    (h : a ∈ i.restrictions) : a ∈ nameRules reg f jobs :=
  Proofs.imported member visible h

/-- The entire file chain retains the nontrivial rule at its defining file. -/
theorem registered (chain : Files t reg w fs out v)
    (file : f ∈ fs) {x} (name : moduleName f = some x)
    (src : Occurs (.types ds) [x] f.decls k) (mem : d ∈ ds)
    (sect : d.nameSection = some (label, pat)) (pattern : rule? pat = some r) (nontrivial : r ≠ .begins []) :
    ∃ i, (x, i) ∈ out ∧ (k ++ [d.name.val], r) ∈ i.restrictions :=
  Proofs.registered chain file name src mem sect pattern nontrivial

/-- Inspect any actual checked file with a local or imported restriction. -/
theorem file_checked (a : TypedFile t reg w f v) {entry}
    (h : entry ∈ nameRules reg f a.jobs) : CodeOK (nameRules reg f a.jobs) a.code :=
  a.namesOK (List.ne_nil_of_mem h)

/-- The original declaration is checked in its lexical module, even if its
body is absent from the file's runtime jobs. -/
theorem file_alternative (a : TypedFile t reg w f v) {entry node}
    (h : entry ∈ nameRules reg f a.jobs) (off : recorded t node = true)
    (src : Occurs node [a.name] f.decls k) :
    ∃ s, s.path = k ∧ ∃ prev next, Alternative (nameRules reg f a.jobs) v prev s node next := by
  obtain ⟨_, trace, checked⟩ := (a.namesChecked (List.ne_nil_of_mem h)).2
  obtain ⟨s, _, path, mem⟩ := trace.locate off src
  exact ⟨s, path, Proofs.inspects_mem checked mem⟩

theorem file_inactive (a : TypedFile t reg w f v) {entry node}
    (h : entry ∈ nameRules reg f a.jobs) (off : active t node = false)
    (src : Occurs node [a.name] f.decls k) :
    ∃ s, s.path = k ∧ ∃ prev next, Alternative (nameRules reg f a.jobs) v prev s node next :=
  file_alternative a h (by simp [recorded, off]) src

end Silmaril.Logic.Lem.NameRestriction
