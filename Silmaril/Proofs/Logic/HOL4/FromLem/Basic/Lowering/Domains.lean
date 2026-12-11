module

public import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Domains.Defs

public section

/-! # Independent implementations of the six exports -/

namespace Silmaril.Proofs.Logic.HOL4.FromLem.Basic.Lowering.Domains

open Silmaril.Logic Lem HOL4 HOL4.FromLem HOL4.FromLem.Basic
open HOL4.FromLem.Basic.Lowering HOL4.FromLem.Basic.Lowering.Domains

theorem distinct : Function.Injective name := by
  intro i j e
  rcases i with _ | _ | _ | _ | (_ | _) <;> rcases j with _ | _ | _ | _ | (_ | _) <;>
    first | rfl | simp [name, label] at e

variable {ss : Elaboration.Sources} {d : Lem.Standard.Linked .hol ss}
variable {O : TypeOps} (B : Library O)
  (unused : O HOL4.FromLem.Datatype.Maybe.head = none)

variable (free : Word.free (pin B unused).ops)
variable (H : Families (pin B unused).ops)
  (std : @FromLem.Standard _ d.development.world.types (pin B unused).library H)

theorem models (cs : Accepted d) :
    ∃ K : KernelModel (Word.ops (pin B unused).ops),
      K.restrict (Product.sig (library B unused free)) = Product.model (Word.standard H free std) ∧
      ∀ i, Realizes B unused free H std cs K i := by
  let ds := decl B unused free
  obtain ⟨K, parent, eq⟩ := Definition.parallel_models ds (Product.model (Word.standard H free std)) distinct
  refine ⟨K, parent, fun i σ ν => ?_⟩
  obtain ⟨G, v⟩ := K
  have fam : G = Word.families H := congrArg Model.families parent
  subst G
  apply (Comparator.Checked.kernel_via_iff (target B unused free i) (fresh B unused free i)
    (covers B unused free i) (cs.comparisons i) _ σ _ (representation B unused free H std i σ) ν).mpr
  change (kernelRoom _).Sat (.mk _) ((ds i).equation σ).lower
  rw [sat_lower, eq]
  exact (ds i).expand_models _ σ

theorem available (T : Core.TypeModel) :
    ∃ (O : TypeOps) (B : Library O) (unused : O HOL4.FromLem.Datatype.Maybe.head = none),
      Word.free (pin B unused).ops ∧ ∃ H, @FromLem.Standard _ T (pin B unused).library H := by
  obtain ⟨O, B, sep, _, slots⟩ := exists_library_fresh 0
  let unused := slots HOL4.FromLem.Datatype.Maybe.head (by decide)
  refine ⟨O, B, unused, ?_, realize_types ((pin B unused).separated sep) T⟩
  intro q h
  simp only [Word.heads, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> exact slots _ (by decide)

end Silmaril.Proofs.Logic.HOL4.FromLem.Basic.Lowering.Domains
