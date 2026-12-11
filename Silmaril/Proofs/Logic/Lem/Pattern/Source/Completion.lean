module

public import Silmaril.Logic.Lem.Pattern.Source.Completion.Defs
import Silmaril.Proofs.Logic.Lem.Pattern.Source.License
import Silmaril.Proofs.Logic.Lem.Pattern.Source.Meaning
import Silmaril.Proofs.Logic.Lem.Pattern.Source.Rows

public section
namespace Silmaril.Logic.Lem.Pattern.Source.Proofs
open Core Linker Elaboration Reconstruction.Expression
variable {w : World} {P : Profile} {r : Rules} {ns : Namespace} {ps : List String}

theorem completion_licensed (hr : w.rules = some r) (lib : Imports w.frame) (v : P.Evidence w.frame)
    (L : @Includes w.types _ _ w.runtime (@Lists.model w.types)) :
    Licensed w ns (code (R := P.resolver v lib ns ps) L) (Completion.ready P r) := by
  let _ := w.types
  let _ := P.observations v
  let R := P.resolver v lib ns ps
  intro q n xs tag bs allow children
  have checked : ∀ c ∈ premises xs bs, Justified w ns c := by
    intro c hc
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
    exact children i
  refine (Checked.adaptStep (code L tag bs) (premises xs bs) hr ?_ checked).lowers
  cases tag with
  | @input ls Γ e src rows l a b s h A =>
    cases h with
    | letIn => exact allow.elim
    | cases =>
      obtain ⟨_, inc⟩ := allow
      apply inc.2.2.2
      right
      let u := (scope l).property.inward (bs 0)
      let ys : ∀ i, (A.sites b i).Code w.frag := fun i => bs i.succ
      refine ⟨_, _, rfl, A.nonempty, A.arities, lib, v, l, s, a, u, A.clauses ys,
        aligned A ys, input_premises A bs, ?_⟩
      intro δ ρ
      erw [code, s.in_out]
      exact (Partial.atInput_iff R L u (A.clauses ys) δ ρ _).mp rfl
  | @function ls Γ e k rows l b s ts h A =>
    let cs := A.clauses bs
    have ret : ∀ δ ρ xs, Partial.Returns δ ρ (Pattern.Expression.pack δ ts xs) cs (b.denote δ).point
        (Curried.uncurry δ ts b ((s.inward (s.outward (functionCode R L ts cs))).eval w.runtime δ ρ) xs) := by
      rw [s.in_out]
      exact function_returns L ts cs
    erw [← bodies_eq A bs]
    cases h with
    | cases =>
      obtain ⟨_, inc⟩ := allow
      exact inc.2.2.2 _ _ _ _ _ _ _ _ _ (.inr (.cases _ A.nonempty lib v l s ts b cs _ (aligned A bs) A.arities ret))
    | lambda =>
      obtain ⟨_, inc⟩ := allow
      exact inc.2.2.2 _ _ _ _ _ _ _ _ _ (.inr (.lambda _ _ _ lib v l s ts b cs _ (aligned A bs) A.arities ret))

end Silmaril.Logic.Lem.Pattern.Source.Proofs
