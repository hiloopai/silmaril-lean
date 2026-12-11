module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.HOL4
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Isabelle

/-! # Checking dependencies of emitted ground equations in order -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted

open Core

variable {F : Fragment}

/-- Evidence for one ground equation in a fixed interpretation.
Construct a row from a native certificate with `mixedStep` or `inlineStep`. -/
structure Equation (ok : Ref F 0 → Prop) where
  lhs : Ref F 0
  uses : List (Ref F 0)
  holds : Prop
  local_iff : (∀ r ∈ uses, ok r) → (holds ↔ ok lhs)

namespace Equation

variable {ok : Ref F 0 → Prop}

def covers (eq : F.SymbolEq) (known needed : List (Ref F 0)) : Bool :=
  needed.all fun r => known.any fun s => (Directives.Linker.sameRef eq r s).isSome

/-- A definition contributes its instance only after its dependencies
have been checked. The last check concerns the requested observations. -/
def check (eq : F.SymbolEq) (known : List (Ref F 0)) :
    List (Equation ok) → List (Ref F 0) → Bool
  | [], goal => covers eq known goal
  | d :: ds, goal => covers eq known d.uses && check eq (d.lhs :: known) ds goal

/-- Work backwards from the actual uses in a decoded term. A matching
row replaces the occurrences it supplies with its own dependencies.
Keep their order, and leave an unresolved requirement as an import. -/
def slice (eq : F.SymbolEq) : List (Equation ok) → List (Ref F 0) →
    List (Ref F 0) × List (Equation ok)
  | [], goal => (goal, [])
  | d :: ds, goal =>
    let later := slice eq ds goal
    let hit := fun r => (Directives.Linker.sameRef eq r d.lhs).isSome
    if later.1.any hit then
      (d.uses ++ later.1.filter (!hit ·), d :: later.2)
    else later

variable {eq : F.SymbolEq} {imports goal : List (Ref F 0)}

theorem covers_subset (h : covers eq imports goal) : goal ⊆ imports := by
  intro r hr
  obtain ⟨s, hs, same⟩ := List.any_eq_true.mp (List.all_eq_true.mp h r hr)
  exact ((Directives.Linker.sameRef eq r s).get same).down.symm ▸ hs

end Equation

variable {w : Elaboration.World} {reg fs} {retain : Selection} {xs : Fields} {expand : Bool}
  {P : Development.InstallPolicy} {C : Development.Contract w.frag}

section HOL4

open HOL4.FromLem
open Basic.Lowering (Required Target fragment)

variable {O : HOL4.TypeOps} {p : Mapping.Plan} {B : HOL4.FromLem.Library O} {S : HOL4.Signature O}
  {v : Elaboration.World}

/-- The plan has an injective map to qualified names. Pair identities
and the unique installed structural comparator have their own tags. -/
def mixedSymbolEq : (fragment p v B S).SymbolEq
  | _, .named r, .named s =>
    if h : r.route.target = s.route.target then
      some ⟨congrArg Target.named (eq_of_heq (Sigma.mk.inj
        (Mapping.link_injective p v B S (a₁ := ⟨_, r⟩) (a₂ := ⟨_, s⟩) h)).2)⟩
    else none
  | _, .pair _, .pair _ => some ⟨rfl⟩
  | _, .equality c hc, .equality d hd => some ⟨by
      have same : c = d := eq_of_heq (Sigma.mk.inj (Option.some.inj (hc.symm.trans hd))).2
      cases same; rfl⟩
  | _, _, _ => none

variable {b : Elaboration.Build .hol reg w fs} {N : HOL4.Model S}
  (adm : Development.runtime b.world ∈ (Development.linked b P C).contract.admitted)
  (std : @HOL4.FromLem.Standard O b.world.types B N.families)
  {rs : List (Ref (fragment p b.world B S) 0)}

/-- Dependencies are all references of the original decoded term,
including equality and pairs. -/
def Checked.mixedStep {k sig} {value : Shallow.Value b k sig} {job} {args : Fin sig.arity → Ty 0}
    (u : Mapping.Visible p b.world B S sig) (key : u.route.source = value.key)
    (rhs : Checked (.specialize value job args) retain (mixedTable rs) (Basic.Lowering.forget p b.world B S)
      (["hol", "def", u.route.target.thy, u.route.target.name] ++ xs) expand) :
    Equation (F := fragment p b.world B S) (Required N Fin.elim0) where
  lhs := ⟨sig, .named u, args⟩
  uses := Lem.ToHOL.refs rhs.term
  holds := (rhs.mixedEquation u).closed N = true
  local_iff h := rhs.mixed_local_iff adm std u key ((Mapping.onUses_iff _ _).mpr h)

end HOL4

section Isabelle

open ToIsabelle.Basic

variable {b : Elaboration.Build .isabelle reg w fs} {I : ImportsTable b.world.frag}
  (adm : Development.runtime b.world ∈ (Development.linked b P C).contract.admitted)
  {A : Ty 0} (e : EqualityAt b.world I A) {K : @Model b.world.types b.world.frag}

/-- Use one operation interpretation across layouts. Only the selected
equality instance is compiled away. -/
def Checked.inlineStep {k sig} {v : Shallow.Value b k sig} {job} {args : Fin sig.arity → Ty 0}
    (rhs : Checked (.specialize v job args) retain I (.id _) xs expand)
    {N : HOLLight.Model (Inline.layout b.world.symbolEq e.val A rhs.term).sig}
    (R : Lem.ToHOL.Representation (Inline.binding b.world.symbolEq e.val A rhs.term) K Fin.elim0 N)
    (found : I.find ((xs.take 4).drop 2) (sig.body.subst args) = some ⟨sig, v.symbol, args⟩) :
    Equation (slotAgrees b.world K) where
  lhs := ⟨sig, v.symbol, args⟩
  uses := (Inline.binding b.world.symbolEq e.val A rhs.term).refs
  holds := rhs.inlineEquation e R
  local_iff h := (rhs.inline_local_iff adm e R h).trans (and_iff_right found)

end Isabelle

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
