module

public import Silmaril.Calculi.Forth.Premonoidal.Recursive.Solutions.SmallModel.Defs

public section
namespace Silmaril.Calculi.Forth.Premonoidal.Recursive.SmallModel.Proofs
open Typed Concrete

universe v
variable {m : Type → Type v} [∀ X, Small.{0} (m X)] [Monad m] [LawfulMonad m]
  {A P T W : Type} {S : Spec A P T} {s : Shape T}
  {raw : Effects.HandlerM m A P W} {h : Prefix S (StateT W (Carrier m))}

private theorem decode_frame {p : P} {e : Effect T} (ok : S.prim p e)
    (x : Stack S e.input) (tail : Stack S s) (w : W) :
    decode (reply <$> (handler h p ⟨e, ok, s, rfl, rfl⟩ (Data.append x tail)).run w) =
      observe tail <$> decode ((h p e ok x).run w) := by
  simp [handler, reply, ← bind_pure_comp, bind_assoc, observe]

theorem realizes_iff : Realizes (encodeHandler raw) h ↔
    ∀ p e (ok : S.prim p e) s (x : Stack S e.input) (tail : Stack S s) w,
      raw p ⟨x.val ++ tail.val, w⟩ = observe tail <$> decode ((h p e ok x).run w) := by
  constructor
  · intro hm p e ok s x tail w
    rw [← decode_frame ok x tail w, ← hm p, Data.append_val]
    exact (decode.apply_symm_apply _).symm
  · rintro hm p i o ⟨e, ok, s, rfl, rfl⟩ x w
    apply decode.injective
    rw [← Data.append_cut x, decode_frame, Data.append_val, ← hm]
    exact decode.apply_symm_apply _

end Silmaril.Calculi.Forth.Premonoidal.Recursive.SmallModel.Proofs
