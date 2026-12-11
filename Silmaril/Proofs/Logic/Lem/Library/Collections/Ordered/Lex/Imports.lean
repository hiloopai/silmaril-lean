module

public import Silmaril.Logic.Lem.Library.Collections.Ordered.Lex.Defs
public import Silmaril.Logic.Lem.Library.Collections.Ordered.Defs

namespace Silmaril.Logic.Lem.Library.Collections.Ordered.Lex.Proofs
open Core Elaboration ToIsabelle.Basic.Order

private theorem excludes {D w v s l ds pub} {sup : Supply D}
    (h : Collections.Declaration sup .hol w s ⟨l, .types ds⟩ pub v) : False := by
  cases h with
  | op _ _ _ _ _ _ src _ _ => cases src

public theorem exported (p : Standard.Prepared .hol) (arb : Arbitrary) {fs}
    (b : DevelopmentWith (policy p arb) p.types fs) (job : b.files.jobs.any orderingJob)
    {old} (unique : Standard.Variant.Unique p.groups (schema old)) :
    Standard.Variant.Exported b.world (schema old) := by
  obtain ⟨j, mem, yes⟩ := List.any_eq_true.mp job
  unfold orderingJob at yes
  split at yes
  next s d pub =>
    obtain ⟨path, shape⟩ := Bool.and_eq_true_iff.mp yes
    rcases d with ⟨l, node⟩
    change Directives.Linker.OrderingTokens.schema node = true at shape
    unfold Directives.Linker.OrderingTokens.schema at shape
    split at shape
    next x r cs =>
      have name := eq_of_beq (Bool.and_eq_true_iff.mp shape).1
      obtain ⟨w, i, tail, _⟩ := b.installed mem
      have hr := (i.extension.comp tail).rules_eq.symm.trans b.files.extension.rules_eq
      obtain ⟨_, reg, h⟩ := i.justified
      cases Option.some.inj (reg.symm.trans hr)
      let ds : List Surface.TypeDef := [⟨x, [], r, .variant cs⟩]
      have rule : Datatype.Adapter.Declaration p.groups w.frame s ⟨l, .types ds⟩ pub i.world.frame := by
        apply p.datatypeDecl
        · rcases h with (extra | std) | ⟨cs, no | std, _⟩
          · exact (excludes extra).elim
          · exact .inl std
          · exact no.elim
          · exact .inr ⟨cs, std⟩
        · intro y c eq decl; cases List.singleton_inj.mp eq; cases decl
        · intro e; simp [eq_of_beq path] at e
      obtain ⟨_, _, _, eq, a, same, meaning⟩ := rule.after tail
      cases Surface.DeclNode.types.inj eq
      have orig : Datatype.Adapter.Declared p.groups b.world ["Basic_classes"] ds :=
        ⟨s, eq_of_beq path, a, same ▸ (b.install_origin mem).2.2.1, meaning⟩
      obtain ⟨layout, exp⟩ := orig.regular (S := schema old) (congrArg (fun n => [n]) name) unique
      exact ⟨layout, exp⟩
    next => cases shape
  next => cases yes

end Silmaril.Logic.Lem.Library.Collections.Ordered.Lex.Proofs
