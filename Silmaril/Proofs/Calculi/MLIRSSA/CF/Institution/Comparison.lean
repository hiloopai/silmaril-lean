module

public import Silmaril.Calculi.MLIRSSA.CF.Institution.Defs

public section

namespace Silmaril.Proofs.MLIRSSA.CF

open Silmaril.MLIRSSA.CF
open MLIR.Arith (Env)
open MLIR.Pure (OpSignature Eval)
open Presentation

variable {O : OpSignature} {a : Interface}

theorem encoded_injective (ev : Eval O) : Function.Injective (encoded (a := a) ev) := by
  intro r s h
  funext x y
  have he := congrFun (congrFun (congrFun h x) 0) (wordPacket ev y)
  simpa only [encoded, true_and, (wordPacket_injective ev).eq_iff, exists_eq_right] using he

theorem observe_compile (p : Presentation) (M : Model O) (g : Program O a) :
    p.observe M (p.compile g) = encoded M.eval (returns M.eval g.2) := by
  cases p with
  | mlir => rfl
  | lexical =>
    apply congrArg (encoded M.eval)
    exact funext fun x => funext fun y => propext (lexical_iff M.eval g.2 x y)
  | ordinary =>
    apply congrArg (encoded M.eval)
    exact funext fun x => funext fun y => propext (ordinary_iff M.eval g.2 x y)
  | lambdaSSA =>
    funext x l v
    exact propext (native_returns M.eval g.2 x l v)

theorem class_eq (p : Presentation) (g h : Program O a) :
    p.classOf g = p.classOf h ↔ ∀ ev : Eval O, returns ev g.2 = returns ev h.2 := by
  constructor
  · intro he ev
    have hh := congrArg (fun q : p.Classes O a => q.val ⟨ev⟩) he
    simp only [classOf, observe_compile] at hh
    exact encoded_injective ev hh
  · intro he
    apply Subtype.ext
    funext M
    simp only [classOf, observe_compile, he M.eval]

end Silmaril.Proofs.MLIRSSA.CF
