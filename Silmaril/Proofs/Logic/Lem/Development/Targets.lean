module

public import Silmaril.Logic.Lem.Development.Targets.Defs

/-! # Consequence on the models admitted by a development -/

public section

namespace Silmaril.Logic.Lem.Development.Target.Proofs

open Core
open Silmaril.Inst (Comorphism)

universe u v

variable {B : Silmaril.Inst.Institution.{u, v, 0, 0, 1}} (c : Comorphism Core.institution B)
  (S : Signature)

variable (ps : Set (Sentence S.frag)) (q : Sentence S.frag)

theorem borrow {A : Set (B.Sen (c.sig S.frag))}
    (cover : ∀ M : S.Model, (∀ p ∈ ps, p.holds M.val) →
      ∃ N ∈ (B.I.obj (c.sig S.frag)).modelsOf A, c.mod S.frag N = M.val)
    (h : (B.I.obj (c.sig S.frag)).Entails (A ∪ c.sen S.frag '' ps) (c.sen S.frag q)) :
    (Development.plain.room S).Entails ps q := by
  intro M hp
  obtain ⟨N, hN, eq⟩ := cover M hp
  have read (p : Sentence S.frag) : (B.I.obj (c.sig S.frag)).Sat N (c.sen S.frag p) ↔ p.holds M.val :=
    ((c.ρ.app S.frag).sat N p).trans (iff_of_eq (congrArg (p.holds ·) eq))
  apply (read q).mp
  apply h N
  rintro s (ha | ⟨p, he, rfl⟩)
  · exact hN s ha
  · exact (read p).mpr (hp p he)

open Lem.ToHOL.Equation
open Institution.Metatheory.HOL (Derivable)

/-- Symmetry and equality modus ponens in the existing HOL kernel. -/
theorem of_equation {F : Fragment} {n d : Nat} {Γ : Ctx n d} (x y : Term F Γ .bool) :
    Derivable (layout x y).sign {sequent x y, (represents_right x y).sequent (fits x y)}
      ((represents_left x y).sequent (fits x y)) := by
  let a := sequent x y
  let b := (represents_right x y).sequent (fits x y)
  right
  refine ⟨[a.concl, b.concl], ?_, ?_⟩
  · intro s hs
    rcases List.mem_cons.mp hs with rfl | hb
    · exact ⟨a, Or.inl rfl, rfl, rfl⟩
    · exact ⟨b, Or.inr rfl, rfl, (List.mem_singleton.mp hb).symm⟩
  · exact (HOLLight.Derives.axiom (List.mem_cons_self ..) a.typing).symm.eqMp
      (.axiom (List.mem_cons_of_mem _ (List.mem_singleton_self _)) b.typing)

end Silmaril.Logic.Lem.Development.Target.Proofs
