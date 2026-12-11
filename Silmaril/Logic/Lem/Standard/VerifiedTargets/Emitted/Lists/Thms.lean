module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Lists.HOL4
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Lists.Isabelle

/-! # Semantics of the reconstructed expressions and proposition -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Lists

open HOL4.FromLem

variable {O : HOL4.TypeOps} (B : HOL4.FromLem.Library O) {S : HOL4.Signature O}
  (dc : S.lookup Examples.route.target = some (Examples.consScheme B))
  (df : S.lookup localRoute.target = some (firstScheme B))

attribute [local irreducible] project holAdd holFirst holClaim

def targetTerm {a} (t : Core.Term (named B (S := S)) Fin.elim0 (n := 0) a) :=
  (HOL4.FromLem.closed (Mapping.link plan (world false) B S) t).subst (Fin.elim0 : Fin 0 → HOL4.Ty O 0)

variable (N : HOL4.Model S) (std : @HOL4.FromLem.Standard _ (world false).types B N.families)

theorem compatible_iff :
    Mapping.Compatible (world false).runtime N Fin.elim0 (holAdd B dc).annotated ↔
      HEq (N.value _ _ dc (fun _ => .bool)) (@List.cons Bool) := by
  erw [(holAdd B dc).compatible_iff, hol_add_uses]
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_self, forall_eq]
  exact iff_of_eq (congrArg (HEq (N.value _ _ dc (fun _ => .bool))) (cons_value false (fun _ => ⟨Bool, false⟩)))

include std in
/-- The entire read function, for every input and tail. -/
theorem hol4_add (op : HEq (N.value _ _ dc (fun _ => .bool)) (@List.cons Bool)) :
    HEq ((targetTerm B (holAdd B dc).term).closed N) (fun (x y : Bool) (xs : List Bool) => x :: y :: xs) :=
  ((holAdd B dc).hol4 (Development.adaptedModel (build false)).property std
    ((compatible_iff B dc N).mpr op)).trans (heq_of_eq (add_value false))

def equation : HOL4.Sentence S :=
  (HOL4.Term.const ⟨localRoute.target, firstScheme B, Fin.elim0⟩ df).eq
    (targetTerm B (holFirst B).term)

private theorem no_uses : Mapping.Compatible (world false).runtime N Fin.elim0
    (holFirst B (S := S)).annotated := by
  erw [(holFirst B (S := S)).compatible_iff, hol_first_uses]; simp

include std in
private theorem local_iff : (equation B df).closed N = true ↔
    AgreesAt (Mapping.link plan (world false) B S)
      (@Core.Model.reduct (world false).types _ _ (Mapping.forget plan (world false) B S) (world false).runtime)
      N Fin.elim0 (localRef B df) := by
  have h := Checked.hol4_local_iff (xs := (firstFields false).drop 4) (Development.adaptedModel (build false)).property
    std (localRef B df).sym (first_key false).symm (holFirst B (S := S)) (no_uses B N)
  exact (HOL4.Term.denote_eq_iff _ _ _ _).trans (heq_iff_eq.symm.trans h)

include std in
theorem local_check : (equation B df).closed N = true ↔
    Mapping.Compatible (world false).runtime N Fin.elim0 (holClaim B df).annotated := by
  erw [(holClaim B df).compatible_iff, hol_claim_uses]
  exact (local_iff B df N std).trans (List.forall_mem_singleton.symm)

include std in
theorem hol4_claim (law : (equation B df).closed N = true) :
    (targetTerm B (holClaim B df).term).closed N = true :=
  (eq_of_heq ((holClaim B df).hol4 (Development.adaptedModel (build false)).property std
    ((local_check B df N std).mp law))).trans (keep_true false)

/-- Both native assumptions hold together in a standard model of the
given signature. Additional library laws would need further witnesses. -/
theorem hol4_model (sep : B.Separated) :
    ∃ N : HOL4.Model S, @HOL4.FromLem.Standard _ (world false).types B N.families ∧
      HEq (N.value _ _ dc (fun _ => .bool)) (@List.cons Bool) ∧ (equation B df).closed N = true := by
  obtain ⟨_, std⟩ := realize_types sep (world false).types
  obtain ⟨N, rfl, h⟩ := realize std (Mapping.link_injective plan (world false) B S)
    (@Core.Model.reduct (world false).types _ _ (Mapping.forget plan (world false) B S) (world false).runtime)
  exact ⟨N, std, (compatible_iff B dc N).mp (h.uses _ _), (local_check B df N std).mpr (h.uses _ _)⟩

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Lists
