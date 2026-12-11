module

public import Silmaril.Logic.Lem.Recursion.Targets.Native.NatMatch.Power
public import Silmaril.Logic.Lem.Recursion.Targets.Native.NatMatch.Source
public import Silmaril.Logic.Lem.Recursion.NatMatch.Examples
import Silmaril.Proofs.Logic.Lem.Recursion.Targets.Native.NatMatch.Linked

/-! # The checked operator of the original Num.gen_pow_aux -/

public section
namespace Silmaril.Logic.Lem.Recursion.NatMatch.Examples.Power
open Core

/-- One source occurrence and set of checked arms work at every
assignment. The excerpt supplies a small prelude of scalar imports. -/
theorem determines (isa : Bool) :
    ∃ (s : Elaboration.Scope) (ts : Surface.Targets) (b : Source.Binding) (w : Elaboration.World)
      (o : Origin w s b) (h : o.kind = Kind.square),
      letI := w.types
      let e : Arms w.frag .square := h ▸ o.arms
      Elaboration.InSources (project isa).inputs s.path (.value (.recursive ts [b])) ∧
      s.key (Source.name b) = ["Num", "gen_pow_aux"] ∧ w.rules = some (policy (Examples.target isa)) ∧
      ∀ δ, Native.Determines (e.operator w.data) (w.runtime.sum Pattern.Primitives.model) δ (value isa δ) :=
  Proofs.power isa

open HOL4.FromLem in
/-- Ground witnesses for the original rows, including the local
bindings for the quotient and the accumulator. -/
theorem native (isa : Bool) :
    ∃ (s : Elaboration.Scope) (ts : Surface.Targets) (b : Source.Binding) (w : Elaboration.World)
      (o : Origin w s b) (h : o.kind = Kind.square),
      letI := w.types
      let u := (show Arms w.frag .square from h ▸ o.arms).operator w.data
      let M := w.runtime.sum Pattern.Primitives.model
      Elaboration.InSources (project isa).inputs s.path (.value (.recursive ts [b])) ∧
      s.key (Source.name b) = ["Num", "gen_pow_aux"] ∧ w.rules = some (policy (Examples.target isa)) ∧
      ∀ (δ : TyEnv 1), Isabelle.Pure.Valid (Isabelle.HOL.expand ((ToHOL.binding u).model M δ)) (Native.judgment u) ∧
        ∀ (V : Family.Vocabulary 1) (stem : String),
          let d := Native.definition V u stem
          HEq ((d.ref Fin.elim0).closed (d.expand (Family.parent V u M δ))) (value isa δ) := by
  obtain ⟨s, ts, b, w, o, hk, src, key, rules, law⟩ := determines isa
  exact ⟨s, ts, b, w, o, hk, src, key, rules,
    fun δ => ⟨Native.valid (law δ), fun V stem => Native.expanded V (law δ) stem⟩⟩

/-- Exact criterion for retaining the named higher-order function
under a new interpretation that validates the powering template. -/
theorem agrees_iff {I : TypeModel} {F : Fragment} (isa : Bool) (e : Arms F .square)
    {M : Model F} {g : Hom Data.fragment F} (std : M.reduct g = Data.model)
    {p : Input F .bool} (ok : (Program.square p).Validates M e) (δ : TyEnv 1) :
    Native.Determines (e.operator g) (M.sum Pattern.Primitives.model) δ (value isa δ) ↔
      Subsingleton (δ 0).carrier ∨ ∀ n, 2 ≤ n → (predicate M δ p n = true ↔ n % 2 = 0) := by
  erw [linked, e.square_iff test std ok δ]
  exact or_congr_right (forall_congr' fun n => imp_congr_right fun _ =>
    Bool.eq_iff_iff.trans (iff_congr Iff.rfl (parity n)))

example (isa : Bool) : value isa (fun _ => ⟨Bool, false⟩) ≠ @square Bool (fun _ => true) := by
  rw [linked, ne_eq, square_eq_iff]
  rintro (h | h)
  exacts [not_subsingleton Bool h, by simpa [test] using h 3 (by decide)]

example (isa : Bool) : value isa (fun _ => ⟨Unit, ()⟩) = @square Unit (fun _ => true) :=
  (linked _ _).trans ((square_eq_iff _ _).mpr (.inl inferInstance))

end Silmaril.Logic.Lem.Recursion.NatMatch.Examples.Power
