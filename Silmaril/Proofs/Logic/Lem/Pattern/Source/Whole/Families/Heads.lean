module

public import Silmaril.Logic.Lem.Pattern.Source.Whole.Families.Defs

/-! # Specialization of both heads in the importing frame -/

namespace Silmaril.Logic.Lem.Pattern.Source.Whole.Families.Proofs
open Core Elaboration Library
open Scalar (char string)

variable {n : Nat} {D : TypeModel} {F : Fragment} {f : Frame}

private theorem string_heads {M : @Model (Scalar.types D) F}
    (k : Strings.Patterns.Kit D M) (T : Datatype.Adapter.Coverage.Table (Scalar.types D)) :
    Recognizes (bytes (n := n) D) 1 true (some (k.head T false)) (some (k.head T true)) := by
  let _ := Scalar.types D
  let _ := Datatype.Adapter.Coverage.observations (Strings.Patterns.table T rfl)
  refine ⟨_, _, k.nil T, k.make, k.cons T, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl, ?_⟩
  · simp [Strings.Patterns.Kit.head]
  · simp [Strings.Patterns.Kit.head]
  · intro d Γ δ ρ u
    constructor
    · exact (k.empty_test δ ρ u).trans (by rw [k.empty_eval]; rfl)
    · intro y
      exact (k.cons_test δ ρ u y).symm.trans (by erw [k.make_eval δ y]; rfl)

private theorem string_at (scalar : Linker.ImportAt f (Scalar.model D))
    (ls : @Includes f.types _ _ f.runtime (@Core.Lists.model f.types))
    (T : Datatype.Adapter.Coverage.Table f.types)
    (R : @Resolver f.types (Datatype.Adapter.Coverage.observations (Strings.Patterns.table T scalar.types))
      _ f.runtime n) :
    Recognizes (scalar.types.symm ▸ bytes D) 1 true
      (some (Strings.Patterns.headAt scalar ls T R false)) (some (Strings.Patterns.headAt scalar ls T R true)) := by
  obtain ⟨eq, i⟩ := scalar
  cases f; cases eq
  exact string_heads _ _

private theorem set_heads {h : Collections.Carriers D} {lib : Collections.Supply D}
    {M : @Model D F} [@Observations D] (k : Collections.Patterns.Kit h lib M)
    (R : Resolver M n) (ls : Includes M Core.Lists.model) (a : Ty n) :
    Recognizes (sets h a) 0 false (some (k.head R ls false)) (some (k.head R ls true)) := by
  refine ⟨_, _, k.zero a, k.make a, k.one R ls a, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl, ?_⟩
  · simp [Collections.Patterns.Kit.head, Collections.set, Sugar.Sets.ty, Sugar.Sets.head]
  · simp [Collections.Patterns.Kit.head, Collections.set, Sugar.Sets.ty, Sugar.Sets.head]
  · exact fun δ ρ u => ⟨k.test_empty δ ρ u, k.test_singleton δ ρ u _⟩

private theorem set_at {h : Collections.Carriers D} {lib : Collections.Supply D}
    (sup : Collections.Patterns.Support f h lib) {obs : @Observations f.types}
    (R : @Resolver f.types obs _ f.runtime n) (a : Ty n) :
    Recognizes (sup.basis.types.symm ▸ sets h a) 0 false (some (sup.head R false)) (some (sup.head R true)) := by
  obtain ⟨laws, ⟨eq, i⟩, ls⟩ := sup
  cases eq
  let _ := f.types
  let _ := obs
  exact set_heads _ R ls a

variable {t : Surface.Target} {p : Standard.Prepared t} (v : Standard.Views p f)
  (R : @Resolver f.types v.observations _ f.runtime n) {ns : Namespace} {e m : Surface.Path}

public theorem string_views (has : v.strings?.isSome) (reg : Registered ns e m .bytes) :
    letI := f.types
    letI := v.observations
    Recognizes ((v.data.types.trans p.scalars.eq_types.symm).symm ▸ bytes p.types) 1 true
      ((v.extend ns R).head? e) ((v.extend ns R).head? m) := by
  obtain ⟨⟨c, ls⟩, hc⟩ := Option.isSome_iff_exists.mp has
  obtain ⟨he, hm⟩ := reg
  simp only [Standard.Views.extend, hc, UnitLiteral.extend, StringLiteral.extend, Character.extend,
    NominalNat.extend, he, hm]
  exact string_at c ls _ R

public theorem set_views (has : v.sets?.isSome) (reg : Registered ns e m .sets) (a : Ty n) :
    letI := f.types
    letI := v.observations
    Recognizes ((show f.types = p.types from v.data.types).symm ▸ sets p.carriers a) 0 false
      ((v.extend ns R).head? e) ((v.extend ns R).head? m) := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp has
  obtain ⟨h₀, h₁, he, hm⟩ := reg
  cases hs : v.strings? <;>
    simp only [Standard.Views.extend, hc, hs, UnitLiteral.extend, StringLiteral.extend, Character.extend,
      NominalNat.extend, h₀, h₁, he, hm] <;>
    exact set_at c R a

variable {r : Rules} (inc : Component p.rules r p.types) {w : World} (hr : w.rules = some r) (hd : w.types = p.types)

public theorem meaning {k : Kind} (reg : Registered ns e m k) (on : k = .sets → p.collections?.isSome) :
    Meaning p inc hr hd ns e m k := by
  intro ps
  let i := p.patternImports inc w hr hd
  let v : Standard.Views p w.frame := i.2
  let R := i.1.resolver ns ps v.observations
  cases k with
  | bytes => exact string_views v R rfl reg
  | sets =>
    have yes : v.sets?.isSome := by
      simp only [v, i, Standard.Prepared.patternImports, Standard.Prepared.setPatterns, dite_eq_left (on rfl)]
      rfl
    exact set_views v R yes reg

end Silmaril.Logic.Lem.Pattern.Source.Whole.Families.Proofs
