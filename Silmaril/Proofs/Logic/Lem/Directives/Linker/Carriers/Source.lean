module

public import Silmaril.Logic.Lem.Directives.Linker.Carriers.Prepare

public section
namespace Silmaril.Logic.Lem.Directives.Linker.Carriers.Proofs
open Core Elaboration
variable {D : TypeModel} {n m : Nat}

theorem inContext (a : Ty m) (σ τ : Fin m → Ty n) (h : ∀ i, EqualAt D (σ i) (τ i)) :
    EqualAt D (a.subst σ) (a.subst τ) := by
  let _ := D
  intro δ
  rw [Ty.denote_subst, Ty.denote_subst]
  exact congrArg (fun env => a.denote env) (funext fun i => h i δ)

theorem linked {t inputs owner dst p xs rhs} {q : Prepared}
    (b : DevelopmentWith (q.rules t) q.groups.types inputs)
    (src : InSources inputs owner (.directive (.typeRep dst p xs rhs)))
    (on : active t (.directive (.typeRep dst p xs rhs))) :
    ∃ (s : Scope) (k : Key) (ps : List String) (a r : Ty ps.length),
      s.path = owner ∧ Address s.visible .ty p k ∧ typeFormals xs = some ps ∧ ps.Nodup ∧
      TypeIn s.visible ps (appliedSource p ps) a ∧ TypeIn s.visible ps rhs.val r ∧
      EqualAt b.world.types a r := by
  obtain ⟨s, span, pub, path, _, w, i, f, _⟩ := b.adapted src on rfl
  have e := i.extension.comp f
  have hr := e.rules_eq.symm.trans b.files.extension.rules_eq
  have h := i.direct hr (fun _ h => h.elim id id)
  rcases h with ⟨k, site, _, _⟩ | ⟨_, _, _, bad, _⟩
  · cases site with
    | mk _ addr params unique lhs rhs eq =>
      exact ⟨s, k, _, _, _, path, addr, params, unique, lhs, rhs, e.types_eq.symm ▸ eq⟩
  · cases bad

end Silmaril.Logic.Lem.Directives.Linker.Carriers.Proofs
