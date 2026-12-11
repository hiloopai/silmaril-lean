module

public import Silmaril.Logic.HOL4.FromLem.Family.Source
public import Silmaril.Logic.Lem.Elaboration.Examples.Thms
public import Silmaril.Logic.HOL4.FromLem.Examples
public import Silmaril.Logic.Lem.ToHOL.Examples

@[expose] public section

namespace Silmaril.Logic.HOL4.FromLem.Family.Examples

open Lem

def names : Names 2 := Names.allocate "demo" (by decide)
  [⟨"demo", "flag"⟩, ⟨"other", "flag_"⟩] fun _ => "flag"

example : names.key 0 = ⟨"demo", "flag_"⟩ ∧ names.key 1 = ⟨"demo", "flag__"⟩ := by decide

open FromLem.Examples FromLem.Examples.Projection in
theorem projection (V : Supply) :
    let c := Silmaril.Inst.Comorphism.comp (lower V) toSorted
    ((family.expanded sorted expand).plain.room functions).Entails
      (c.sen functions '' {premise}) (c.sen functions conclusion) :=
  (composed_entails_iff V {premise} conclusion).1 Projection.borrowed

open Elaboration in
/-- The dependent file comes first. Both assertions are read by label
from the successful result of the source linker. -/
theorem linked (V : Supply) :
    ∃ d, linkSources .hol Elaboration.Examples.sources = .ok d ∧
      ∃ p q, d.development.claim? ["B", "p"] = some p ∧ d.development.claim? ["B", "q"] = some q ∧
        (family.plain.room d.development.world.frag).Entails
          (sentence V '' {s | s ∈ [p.term.close]}) (claim V q) ∧
        ∀ T, family.holds ⟨T, @d.development.world.model T⟩ (claim V p) := by
  obtain ⟨d, ok, p, q, hp, hq, _, _, ⟨c⟩, _, h⟩ := Elaboration.Examples.verified
  exact ⟨d, ok, p, q, hp, hq, certificate V q c, fun T => (claim_iff V p T).2 (h T).1⟩

open Lem.ToHOL.Examples (table flags ref values bind assignment)

variable (V : Vocabulary 1)

def layout : Layout 1 := ⟨V, table, names⟩

def first : Sentence (layout V).sig := (layout V).at (j := 0) (a := .bool) rfl
def second : Sentence (layout V).sig := (layout V).at (j := 1) (a := .bool) rfl

variable {T : Core.TypeModel} (M : Core.Model flags) (δ : Core.TyEnv 1)

theorem first_value (tag : Bool) :
    (first V).closed (model (l := layout V) (bind tag) M δ) = (ref true).eval M δ :=
  eq_of_heq (eval_at (l := layout V) (j := 0) (r := ref true) (bind tag) M δ rfl rfl _)

theorem second_value (tag : Bool) :
    (second V).closed (model (l := layout V) (bind tag) M δ) = (ref tag).eval M δ :=
  eq_of_heq (eval_at (l := layout V) (j := 1) (r := ref tag) (bind tag) M δ rfl rfl _)

/-- The same two distinct symbols alias one instance under this binding. -/
theorem induced :
    (family.plain.room flags).Entails
      (family.atBinding (l := layout V) (bind true) '' {first V})
      (family.atBinding (l := layout V) (bind true) (second V)) :=
  fun N h δ => (second_value V N.terms δ true).trans
    ((first_value V N.terms δ true).symm.trans (h _ ⟨_, rfl, rfl⟩ δ))

noncomputable def separate := model (l := layout V) (bind false) values (assignment false)

theorem unrestricted_fails : ¬(room (layout V).sig).Entails {first V} (second V) :=
  fun h => Bool.false_ne_true ((second_value V values _ false).symm.trans
    (h (.mk (separate V)) fun _ e => e ▸ first_value V values _ false))

theorem no_coverage : ¬family.CoversTheories (l := layout V) (bind true) :=
  fun cov => unrestricted_fails V ((family.entails_at_iff cov _ _).2 (induced V))

end Silmaril.Logic.HOL4.FromLem.Family.Examples
