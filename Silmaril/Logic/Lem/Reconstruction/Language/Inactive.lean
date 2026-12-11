module

public import Silmaril.Logic.Lem.Reconstruction.Language.Files
public import Silmaril.Logic.Lem.Resolution.Modules.Thms
public import Silmaril.Logic.Lem.Pattern.Occurrence.Thms
import Silmaril.Proofs.Logic.Lem.Reconstruction.Language.Inactive

/-! # Lexical effects of excluded source declarations -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Inactive
open Elaboration

variable {t : Surface.Target} {s z : Scope} {d : Surface.Decl} {xs : List String}

/-- The only successor of an excluded declaration with admissible
reservations has the same store, including constraints, families and foreign tokens. -/
theorem decl_iff {g u} (off : active t d.val = false) (names : reservations s d.val = some xs)
    (free : xs.any s.aliases.contains = false) :
    DeclTyped t s g d z u ↔ z = s.skip d.val xs ∧ u = g :=
  Proofs.decl_iff off names free

/-- A trace retains the original declaration, span and preceding scope.
Every job belongs to the continuation at the updated scope. -/
theorem trace_iff {ds js sites} (off : active t d.val = false) (names : reservations s d.val = some xs)
    (free : xs.any s.aliases.contains = false) :
    Elaboration.Trace t s (d :: ds) z js sites ↔
      ∃ rest, sites = (s, d) :: rest ∧ Elaboration.Trace t (s.skip d.val xs) ds z js rest :=
  Proofs.trace_iff off names free

/-- A reserved value shadows imports at exactly its local canonical key
in both namespaces. All other value lookups are unchanged. -/
theorem lookup (s : Scope) (d : Surface.DeclNode) (xs : List String) (x : String) :
    let u := s.skip d xs
    u.visible.values.lookup x = (if x ∈ xs then some (s.key x) else s.visible.values.lookup x) ∧
    u.exports.values.lookup x = (if x ∈ xs then some (s.key x) else s.exports.values.lookup x) :=
  Proofs.lookup s d xs x

/-- If the reserved key had no value, neither scope can use an older
imported implementation for the unqualified spelling. -/
theorem unavailable {g u x} (off : active t d.val = false) (names : reservations s d.val = some xs)
    (free : xs.any s.aliases.contains = false) (h : DeclTyped t s g d z u)
    (reserved : x ∈ xs) (absent : g.values.lookup (s.key x) = none) :
    ∀ ns ∈ [z.visible, z.exports], ¬∃ k a, ns.Resolves [x] k ∧ u.known k a :=
  Proofs.unavailable off names free h reserved absent

/-- Generated witness constructors retain their lexical role. -/
theorem constructor {ts rs rules x} (tag : x ∈ Indreln.Source.constructorNames rs rules) :
    let u := s.skip (.relations ts rs rules) (Indreln.Source.valueNames rs rules)
    u.visible.constructorAt [x] = some (s.key x) ∧ u.exports.constructorAt [x] = some (s.key x) :=
  Proofs.constructor tag

/-- A witness has its own nominal identity. An imported abbreviation or
class cannot supply the type of the same spelling. -/
theorem witness {ts rs rules x} (mem : x ∈ Indreln.Source.witnessNames rs) :
    let u := s.skip (.relations ts rs rules) xs
    x ∈ u.typeNames ∧ ∀ ns ∈ [u.visible, u.exports],
      ns.typeAt [x] = some (Indreln.Source.Adapter.nullary s.path x) ∧
      ns.typeBindingAt [x] = none ∧ ns.symbols.typeReservations.lookup x = none :=
  Proofs.witness mem

/-- For a pattern LHS, use the very pattern chosen by the active linker.
An ASCII spelling of a local promise has a separate rule. -/
theorem destructure {ts b pat rhs}
    (original : Pattern.Linker.lhs? s.visible (.value (.plain ts b)) = some (pat, rhs))
    (primary : (bindingRhs b).any (fun a => s.specAlias a.1.val) = false) :
    reservations s (.value (.plain ts b)) = patternReservations s.visible pat :=
  Proofs.destructure original primary

open Core
/-- On resolution with the same bare-name roles, the inactive list is
exactly the ordered binding occurrences of the typed pattern. -/
theorem binders {I : TypeModel} {O : @Pattern.Observations I} {F : Fragment} {M : Model F}
    {n : Nat} {a : Ty n} (R : Pattern.Resolver M n) {pat : Surface.Pattern} {v : {p : Pattern.Pat M a // p.Linear}}
    (roles : ∀ x, R.bindsName [] x = NameRestriction.rowBinder s.visible [] x)
    (typed : R.resolve [] pat a = .ok v) (names : patternReservations s.visible pat = some xs) :
    v.val.occurrences.map Pattern.BindingAt.name = xs :=
  Proofs.binders R roles typed names

/-- Active and inactive groups use the same original requests and rule
labels. This includes the nominal type names, in their separate namespace. -/
theorem relations {ts rs rules} (valid : ({types := s.witnessTypes rs} : Publication).valid s) :
    let p := Indreln.Source.Adapter.publication s rs rules
    reservations s (.relations ts rs rules) = some p.values ∧ s.witnessTypes rs = p.types ∧
      Indreln.Source.constructorNames rs rules = p.constructors := by
  simp only [reservations, valid, ite_true, inactiveBindings]
  exact ⟨rfl, rfl, rfl⟩

end Silmaril.Logic.Lem.Reconstruction.Language.Inactive
