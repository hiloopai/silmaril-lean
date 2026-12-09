module

public import Silmaril.Logic.ACL2.Translated.Guards.Defs

@[expose] public section

namespace Silmaril.Proofs.Logic.ACL2.Translated.Guards

open Silmaril.Logic.ACL2 Silmaril.Logic.ACL2.Translated Silmaril.Logic.ACL2.Translated.Guards
open Silmaril.Logic.ACL2.Standard

variable {S : Signature} (M : Interpretation S) (G : GuardTable S)

mutual
  theorem guarded_of_obligation {scope : List Name} : ∀ {raw : Raw} (c : Checked S scope raw)
      (env : Fin scope.length → Object), obligation M G env c = true → guarded M G env c = some (c.eval M env)
    | _, .var _ _, _, _ => rfl
    | _, .quote _ _, _, _ => rfl
    | _, .ite test yes no, env, h => by
      simp only [obligation, Bool.and_eq_true] at h
      obtain ⟨ht, hb⟩ := h
      simp only [guarded, guarded_of_obligation test env ht, Option.bind_eq_bind, Option.bind_some,
        Checked.eval]
      by_cases e : test.eval M env = Object.nil
      · simp only [e, ↓reduceIte] at hb ⊢
        exact guarded_of_obligation no env hb
      · simp only [e, ↓reduceIte] at hb ⊢
        exact guarded_of_obligation yes env hb
    | _, .call callee args, env, h => by
      simp only [obligation, Bool.and_eq_true] at h
      obtain ⟨ha, hg⟩ := h
      simp only [guarded, guardedArgs_of_obligation args env ha, Option.bind_eq_bind, Option.bind_some,
        hg, ↓reduceIte]
      rfl
    | _, .lambda _ arity body args, env, h => by
      simp only [obligation, Bool.and_eq_true] at h
      obtain ⟨ha, hb⟩ := h
      simp only [guarded, guardedArgs_of_obligation args env ha, Option.bind_eq_bind, Option.bind_some]
      exact guarded_of_obligation body _ hb

  theorem guardedArgs_of_obligation {scope : List Name} : ∀ {raw : RawArgs} (c : CheckedArgs S scope raw)
      (env : Fin scope.length → Object), obligationArgs M G env c = true →
      guardedArgs M G env c = some (c.eval M env)
    | _, .nil, _, _ => rfl
    | _, .cons head tail, env, h => by
      simp only [obligationArgs, Bool.and_eq_true] at h
      obtain ⟨hh, ht⟩ := h
      simp only [guardedArgs, guarded_of_obligation head env hh, guardedArgs_of_obligation tail env ht,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      rfl
end

end Silmaril.Proofs.Logic.ACL2.Translated.Guards
