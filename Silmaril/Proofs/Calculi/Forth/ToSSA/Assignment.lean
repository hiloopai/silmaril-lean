module

public import Silmaril.Calculi.Forth.ToSSA.Assignment
public import Silmaril.Calculi.Forth.Premonoidal.Kleisli.Defs

public section
namespace Silmaril.Calculi.Forth.ToSSA.Proofs

open Typed Isotope Premonoidal

variable {A P T : Type} {S : Spec A P T} [∀ t a, Decidable (S.cell t a)]

theorem unpack_encode {i : Shape T} (x : Stack S i) : unpack S i (encode x) = some x := by
  obtain ⟨xs, hx⟩ := x
  induction hx with
  | nil => rfl
  | cons ha hs ih =>
    simp only [encode] at ih ⊢
    simp [pack, unpack, ha, ih, Data.cons]

theorem encode_unpack {i : Shape T} {v : Value A} {x : Stack S i}
    (hu : unpack S i v = some x) : encode x = v := by
  induction i generalizing v with
  | nil => cases v <;> cases hu; rfl
  | cons t i ih =>
    cases v <;> try cases hu
    case pair a b =>
      cases a <;> try cases hu
      case atom a =>
        simp only [unpack] at hu
        split at hu
        · obtain ⟨xs, hs, rfl⟩ := Option.map_eq_some_iff.mp hu
          exact congrArg (Value.pair (.atom a)) (ih hs)
        · cases hu

theorem compatible {m : Type → Type} [Monad m] (test : A → Bool)
    (h : Concrete.Prefix S m) (bad : m (Value A)) :
    Compatible test (Concrete.handler h) (assignment test h bad) where
  lit _ := rfl
  flag _ _ _ ha := by simp [assignment, ha]
  prim p e ok x := by
    refine ⟨h p e ok x, by simp [assignment, unpack_encode], ?_⟩
    intro s y
    simp [Concrete.handler]

end Silmaril.Calculi.Forth.ToSSA.Proofs
