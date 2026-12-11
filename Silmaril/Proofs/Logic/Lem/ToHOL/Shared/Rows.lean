module

public import Silmaril.Logic.Lem.ToHOL.Shared.Defs

public section
namespace Silmaril.Logic.Lem.ToHOL.Shared.Proofs
open Core Lem.ToHOL Development.Target
open Elaboration (Build Extension World)
open Institution.Metatheory.HOL (room)

variable {F : Fragment} {n : Nat} {l : Layout n}

universe u
theorem row_iff [DecidableEq (Ref F n)] {B : Binding F l} {M : Interpretation F} {δ : TyEnv n}
    {N : HOLLight.Model.{u} l.sig} (R : Representation B M.terms δ N)
    (x : Row F n) (ht hr) :
    (room l.sign).Sat (.mk N) (x.sequent B ht hr) ↔ x.At M δ := by
  cases x <;> rw [Row.sequent, Row.At]
  · exact R.equation_iff _ _ _
  · exact R.sat_iff _ _

private theorem into {w z : World} (e : Extension w z) (f : Core.Hom z.frag F) :
    (Compilation.equationsInto (fun x y => (⟨_, .equation x y⟩ : Entry F)) e f).map
      (fun x => (x.1, x.2.2.source)) = hol.equationsInto e f := by
  induction e with
  | id | add | install | note | replace => rfl
  | comp a b ih jh =>
    simp only [Compilation.equationsInto, EquationCompiler.equationsInto, List.map_append, ih, jh]
    rfl

variable {t reg w fs} (b : Build t reg w fs)

theorem equations_eq :
    (collect b).equations.map (fun x => (x.1, x.2.2.source)) = hol.equations b.files.extension :=
  into _ _

theorem solves_iff (M : Interpretation b.world.frag) :
    (∀ i ∈ laws b, Lem.ToHOL.family.holds M i.val.2.source) ↔ hol.Solves b.files.extension M := by
  unfold EquationCompiler.Solves
  rw [← equations_eq b]
  constructor
  · rintro h _ hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    have he := List.mem_map_of_mem (f := Prod.snd) hr
    exact h ⟨r.2, List.mem_append_left _ he⟩ he
  · intro h i hi
    obtain ⟨r, hr, e⟩ := List.mem_map.mp hi
    rw [← e]
    exact h _ (List.mem_map_of_mem (f := fun x => (x.1, x.2.2.source)) hr)

end Silmaril.Logic.Lem.ToHOL.Shared.Proofs
