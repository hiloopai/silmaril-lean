module

public import Silmaril.Logic.Lem.Library.Collections.Sets.Thms
public import Silmaril.Logic.Lem.Library.Collections.Pattern.Terms
import Silmaril.Proofs.Logic.Lem.Library.Collections.Pattern.Views

/-! # Inexhaustive Set pattern views -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Patterns
open Core Pattern Elaboration

section

variable {D : TypeModel} {lib : Supply D} {F : Fragment} {M : Model F}
  {h : Carriers D} (k : Kit h lib M)
  {n d : Nat} {Γ : Ctx n d} {a b : Ty n} (δ : TyEnv n) (ρ : Env δ Γ)

theorem Kit.empty_eval : h.elts δ a ((k.empty a).eval M δ ρ) = ∅ :=
  Proofs.empty_eval k δ ρ

theorem Kit.make_eval (x : Val δ a) : h.elts δ a ((k.make a).value M δ x) = {x} :=
  Proofs.make_eval k δ x

theorem Kit.dispatch_eq (s : Term F Γ (set a)) (e : Term F Γ b) (one : Term F Γ (.arr a b))
    (many : Term F Γ b) :
    (k.dispatch s e one many).eval M δ ρ =
      Sets.cases (h.elts δ a (s.eval M δ ρ)) (e.eval M δ ρ) (one.eval M δ ρ) (many.eval M δ ρ) :=
  Proofs.dispatch k δ ρ s e one many

theorem Kit.test_empty (s : Term F Γ (set a)) :
    (k.test false s).eval M δ ρ = true ↔ h.elts δ a (s.eval M δ ρ) = ∅ :=
  Proofs.is_empty k δ ρ s

theorem Kit.test_singleton (s : Term F Γ (set a)) (off : Term F Γ a) (x : Val δ a) :
    ((k.test true s).eval M δ ρ = true ∧ (k.pick s off).eval M δ ρ = x) ↔
      h.elts δ a (s.eval M δ ρ) = {x} :=
  Proofs.is_singleton k δ ρ s off x

/-- Both tests fail on every larger set, including infinite sets. -/
theorem Kit.miss (s : Term F Γ (set a)) (ne : h.elts δ a (s.eval M δ ρ) ≠ ∅)
    (ns : ¬ ∃ x, h.elts δ a (s.eval M δ ρ) = {x}) (single : Bool) :
    (k.test single s).eval M δ ρ = false := by
  rw [Kit.test, k.dispatch_eq]
  exact Sets.cases_many (!single) (fun _ => single) false ne ns

theorem Kit.empty_test (s : Term F Γ (set a)) :
    (k.test false s).eval M δ ρ = true ↔ s.eval M δ ρ = (k.empty a).value M δ :=
  Proofs.empty_test k δ ρ s

theorem Kit.singleton_test (s : Term F Γ (set a)) (off : Term F Γ a) (x : Val δ a) :
    s.eval M δ ρ = (k.make a).value M δ x ↔
      (k.test true s).eval M δ ρ = true ∧ (k.pick s off).eval M δ ρ = x :=
  Proofs.singleton_test k δ ρ s off x

variable [@Observations D]

def Kit.zero (a : Ty n) : Constant M (set a) where
  value := k.empty a
  test := k.test false
  law := k.empty_test

/-- Extract the carrier point from the common list selector on its
empty input. The singleton law permits *any* term in this position. -/
def fallback (r : Resolver M n) (ls : Includes M Core.Lists.model) (a : Ty n) : Term F Γ a :=
  .app ((Data.fst a (.list a)).map r.data.hom)
    (.app ((Pattern.Primitives.uncons a).map r.primitives.hom) ((Core.Lists.nil a).map ls.hom))

def Kit.one (r : Resolver M n) (ls : Includes M Core.Lists.model) (a : Ty n) :
    View M (.ctor (k.make a)) where
  test := k.test true
  select s := k.pick s (fallback r ls a)
  law δ ρ s x := k.singleton_test δ ρ s (fallback r ls a) x

/-- Neither constructor supplies a total coverage route. -/
def Kit.head (r : Resolver M n) (ls : Includes M Core.Lists.model) (single : Bool) : Head M n where
  arity := if single then 1 else 0
  instantiate ty := do
    let .named c _ args := ty | none
    if pos : 0 < c.arity then
      let a := args ⟨0, pos⟩
      if e : set a = ty then
        return e ▸ (if single then .applied 0 a (k.make a) (k.one r ls a) else .constant (k.zero a))
      else none
    else none

end

variable {D : TypeModel} {lib : Supply D} {h : Carriers D} {n : Nat}

/-- A resolver gets the same basis in the actual preceding world. -/
structure Support (f : Frame) (h : Carriers D) (lib : Supply D) where
  laws : Laws h lib
  basis : Linker.ImportAt f (model lib)
  lists : @Includes f.types _ _ f.runtime (@Core.Lists.model f.types)

def Support.head {f : Frame} (v : Support f h lib) {obs : @Observations f.types}
    (r : @Resolver f.types obs _ f.runtime n) (single : Bool) : @Head f.types obs _ f.runtime n := by
  obtain ⟨laws, ⟨hd, i⟩, ls⟩ := v
  cases hd
  letI := f.types
  letI := obs
  exact (Kit.mk laws i).head r ls single

end Silmaril.Logic.Lem.Library.Collections.Patterns
