module

public import Silmaril.Logic.Lem.Library.Word.Bodies.View

public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies.Proofs
open Core Representation Silmaril.Logic.Lem.Datatype
open Silmaril.Logic.Lem.Datatype.Adapter (anchor)

variable {base} (s : Shapes (Scalar.types base)) (x : BitSeq)
  (a : Ty 0) (y : Den base a)

private theorem makeAt (δ : TyEnv 0) :
    s.sequenceLaw.evalOp δ (.ctor (G := sg s) (ν := anchor) (i := (0 : Fin 1)) (c := (0 : Fin 1)))
      (option s .nat x.len) x.sign x.low = isoAt s δ x := by
  rw [show δ = Fin.elim0 from Subsingleton.elim _ _]
  let _ := Scalar.types base
  exact Curried.uncurry_curry _ _ _ (s.sequenceLaw.make anchor Fin.elim0 (0 : Fin 1) (0 : Fin 1))
    (arguments s.maybeLaw s.mem x)

theorem make_iso : make s (option s .nat x.len) x.sign x.low = iso s x :=
  makeAt s x empty

theorem read_iso : readFields s (iso s x) = (option s .nat x.len, x.sign, x.low) := by
  rw [← make_iso]
  unfold readFields make
  dsimp only [Group.Realizes.evalOp, Curried.curry]
  erw [s.sequenceLaw.select_make]; rfl

theorem hit_iso : hit s (iso s x) = true := by
  rw [← make_iso]
  unfold hit make
  dsimp only [Group.Realizes.evalOp, Curried.curry]
  erw [s.sequenceLaw.test_make]; rfl

private theorem option_eq (ν : Sizes 0) (δ : TyEnv 1) (z : Option (δ 0).carrier) :
    optionAt s ν δ z = match z with
      | none => s.maybeLaw.make ν δ 0 (0 : Fin 2) (fun j : Fin 0 => j.elim0)
      | some b => s.maybeLaw.make ν δ 0 (1 : Fin 2) (fun _ => b) := by
  rw [show ν = Fin.elim0 from Subsingleton.elim _ _]
  cases z <;> rfl

theorem nothing_eq : nothing s a = option s a none := by
  unfold option; erw [option_eq]; rfl

theorem just_eq : just s a y = option s a (some y) := by
  unfold option; erw [option_eq]
  let _ := Scalar.types base
  exact Curried.uncurry_curry _ _ _ (s.maybeLaw.make anchor (params base a) 0 (1 : Fin 2)) (fun _ => y)

theorem test_eq (c : Fin 2) (z : Option (Den base a)) :
    test s a c (option s a z) = decide ((if z.isSome then 1 else 0 : Fin 2) = c) := by
  unfold test option
  erw [option_eq]
  cases z <;> dsimp only <;> erw [s.maybeLaw.test_make] <;> simp <;> rfl

theorem get_eq : get s a (option s a (some y)) = y := by
  unfold get option
  erw [option_eq, s.maybeLaw.select_make]

end Silmaril.Logic.Lem.Library.Word.Bodies.Proofs
