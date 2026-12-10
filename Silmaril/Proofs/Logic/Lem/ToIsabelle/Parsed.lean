module

public import Silmaril.Logic.Lem.ToIsabelle.Parsed.Defs
import Silmaril.Logic.Lem.Shallow.Notation

namespace Silmaril.Logic.Lem.ToIsabelle.Parsed.Proofs

open Core Elaboration Isabelle

open scoped Silmaril.Logic.Lem.Shallow

private theorem transfer {fs} (parsed : parseSources sources = .ok fs)
    {b : Development .isabelle fs} (linked : linkFiles .isabelle fs = .ok b)
    (f : Lem.Shallow.Value b ["A", "echo"] scheme) {p : Claim b.world} (hp : b.claim? ["Use", "yes"] = some p)
    (kind : p.kind = .lemma)
    (key : f.key = ["A", "echo"])
    (eq : p.term = result f.symbol)
    (identity : ∀ (T : TypeModel) (δ : TyEnv 0),
      @b.world.model T scheme f.symbol δ = fun x => x) :
    ∃ d, linkSources .isabelle sources = .ok d ∧ Verified d := by
  let c := f.symbol
  refine ⟨_, linkSources_ok parsed linked, c, p, ?_, hp, kind, eq, ?_⟩
  · exact (congrArg b.world.lookup key).symm.trans f.found
  intro T
  have hv (δ : TyEnv 0) :
      Pure.Valid (Isabelle.HOL.expand ((frame (applyX c)).model (@b.world.model T) δ)) (law c) := by
    apply ((xFits c).valid_equation_iff _ δ (fits (applyX c))).mpr
    intro xs
    exact (congrFun (identity T (fun i => @Ty.denote _ T δ (Fin.elim0 i))) (xs 0)).symm
  have h : @Claim.value _ T p = true := by
    apply claim_of_derives T p (eq.symm ▸ resultFits c) (E := {law c})
    · simp only [eq]; exact (certificate c).derives
    · rintro δ _ rfl; exact hv δ
  exact ⟨hv, h, (claim_valid_iff T p).mpr h⟩

public theorem verified : ∃ d, linkSources .isabelle sources = .ok d ∧ Verified d := by
  let b := Lem.Shallow.success (linkFiles .isabelle client.2.val) (by decide +kernel)
  let f := lem_export% b.val ["A", "echo"] scheme
  let c := lem_claim% b.val ["Use", "yes"]
  refine transfer client.2.property b.property f c.found ?_ ?_ ?_ ?_
  all_goals intros; lem_rfl

end Silmaril.Logic.Lem.ToIsabelle.Parsed.Proofs
