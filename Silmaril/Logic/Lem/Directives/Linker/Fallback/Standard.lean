module

public import Silmaril.Logic.Lem.Standard.Thms

/-! # Recovering an unavailable inline and its selected equation at a canonical key -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Fallback
open Elaboration

variable {t : Surface.Target} {ss : Sources}

/-- The first job identifies the original bare reference. Its discharge
locates the selected sibling and proves the equation in the final world. -/
structure Certificate (b : Standard.Linked t ss) (k : Key) where
  scope : Scope
  span : Surface.Span
  bare : Bare
  pub : Publication
  key : scope.key bare.name.val = k
  job : Job.install scope ⟨span, bare.node⟩ pub ∈ b.development.files.jobs
  discharged : Discharged b.development scope span bare pub

/-- Only explicitly targeted inline jobs for this primary can be the
second half of the pair. Other keys can use specialized rules. -/
def ordinaryOverride (k : Key) : Job → Bool
  | .install s ⟨_, .value (.inline (.only ts) body)⟩ p =>
    decide ((bindingRhs body).map (fun x => s.key x.1.val) = some k →
      Standard.OrdinaryInline s (.value (.inline (.only ts) body)) p)
  | _ => true

theorem ordinaryOverride_sound {k s l a m o q p fs}
    (key : s.key a.name.val = k) (site : Site t fs s l a m o)
    (ok : ordinaryOverride k (.install (s.install p a.node) ⟨m, o.node⟩ q)) :
    Standard.OrdinaryInline (s.install p a.node) o.node q := by
  obtain ⟨x, e, rhs, eq⟩ := site.selected.2
  apply of_decide_eq_true ok
  rw [rhs, Option.map_some, eq]; exact congrArg some key

/-- Find a deferred fresh primary, rejecting competing class and Bool
rules at the two sites. No user-supplied proof of coverage is needed. -/
def certificate? (b : Standard.Linked t ss) (k : Key) : Option (Certificate b k) :=
  if all : b.development.files.jobs.all (ordinaryOverride k) then
    b.development.files.jobs.attach.findSome? fun
      | ⟨.install s ⟨l, d⟩ p, member⟩ => do
        let ⟨a, he⟩ ← bare? d
        if h : s.key a.name.val = k ∧ Standard.OrdinaryInline s a.node p ∧
            a.name.val ∉ s.aliases ∧ a.name.val ∉ s.defined ∧ p.values = [] then
          have job : Job.install s ⟨l, a.node⟩ p ∈ b.development.files.jobs := he ▸ member
          have result := b.inlineDefault job h.2.1 fun _ _ _ site second =>
            ordinaryOverride_sound h.1 site (List.all_eq_true.mp all _ second)
          have discharge : Discharged b.development s l a p := by
            obtain ⟨_, _, primary, fresh, noValues⟩ := h
            exact result.resolve_left fun eq =>
              List.cons_ne_nil _ _ ((fresh_values eq primary fresh).symm.trans noValues)
          return ⟨s, l, a, p, h.1, job, discharge⟩
        else none
      | _ => none
  else none

end Silmaril.Logic.Lem.Directives.Linker.Fallback
