module

public import Silmaril.Calculi.Forth.Premonoidal.Defs
public import Silmaril.Calculi.Forth.Typed.Framing
import Silmaril.Proofs.Calculi.Forth.Premonoidal.Frame

/-! # Sequencing, structural operations and preservation of a stack frame -/

public section
namespace Silmaril.Calculi.Forth.Premonoidal
open Typed CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory

universe u v u' v'
variable {A N P T : Type} {C : Type u} [Category.{v} C] [PremonoidalCategory C]
  {V : Type u'} [Category.{v'} V] {i j o : Shape T}

namespace Layout
variable (L : Layout T C) (s : Shape T)

@[simp] theorem frame_id (i : Shape T) :
    L.frame s (𝟙 (L.obj i)) = 𝟙 (L.obj (i ++ s)) := by
  simp [frame]

theorem frame_comp (f : L.Arrow i j) (g : L.Arrow j o) :
    L.frame s (f ≫ g) = L.frame s f ≫ L.frame s g := by
  simp [frame, PremonoidalCategory.whiskerLeft_comp]

theorem frame_map [MonoidalCategory V] (K : Layout T V)
    (J : Functor V C) [J.StrongPremonoidal] (s : Shape T) (f : K.obj i ⟶ K.obj o) :
    (K.lift J).frame s (J.map f) =
      J.map ((K.split i s).hom ≫ K.obj s ◁ f ≫ (K.split o s).inv) :=
  Proofs.frame_map K J s f

/-- In particular this applies to the pure structural operations dup, drop and swap. -/
theorem frame_map_central [MonoidalCategory V] (K : Layout T V)
    (J : Functor V C) [J.StrongPremonoidal] (s : Shape T) (f : K.obj i ⟶ K.obj o) :
    PremonoidalCategory.IsCentral ((K.lift J).frame s (J.map f)) := by
  rw [frame_map]
  exact Functor.StrongPremonoidal.map_central _

end Layout

variable [HasBinaryCoproducts C] [DistributiveTensor C]

/-- A fixed frame travels into the selected arm, even for noncentral arms. -/
theorem whisker_desc (Z : C) {X Y U : C} (f : X ⟶ U) (g : Y ⟶ U) :
    Z ◁ coprod.desc f g =
      (DistributiveTensor.leftIso Z X Y).inv ≫ coprod.desc (Z ◁ f) (Z ◁ g) :=
  Proofs.whisker_desc Z f g

namespace Model

variable {S : Spec A P T} {L : Layout T C} (M : Model S L)
  {d : Dictionary A N P} {xs ys : Code A N P}

theorem denote_seq (p : Finite S d xs i j) (q : Finite S d ys j o) :
    M.denote (.seq p q) = M.denote p ≫ M.denote q := rfl

theorem denote_call {n : N} (found : d n = some xs) (p : Finite S d xs i o) :
    M.denote (.call found p) = M.denote p := rfl

theorem denote_branch {t : T} {l r : N} (h : S.flag t)
    (p : Finite S d [.call l] i o) (q : Finite S d [.call r] i o) :
    M.denote (.branch h p q) = M.route h i ≫ coprod.desc (M.denote p) (M.denote q) := rfl

theorem branch_comp {t : T} (h : S.flag t) (f g : L.Arrow i j) (k : L.Arrow j o) :
    M.algebra.branch h f g ≫ k = M.algebra.branch h (f ≫ k) (g ≫ k) := by
  simp [algebra, coprod.desc_comp]

theorem code_seq {sig : Signatures N T} (names : Names L sig)
    (p : HasType S sig xs i j) (q : HasType S sig ys j o) :
    M.code names (p.seq q) = M.code names p ≫ M.code names q := by
  induction p with
  | nil => simp [code, HasType.seq]
  | cons w p ih => simp [code, HasType.seq, ih]

end Model
end Silmaril.Calculi.Forth.Premonoidal
