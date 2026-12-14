module

public import Silmaril.Proofs.Calculi.Forth.Premonoidal.Recursive.Step
public import Silmaril.Semantics.Elgot.Transfer.Thms

public section
namespace Silmaril.Calculi.Forth.Premonoidal.Recursive.Proofs
open Typed Concrete
open scoped Elgot.Nondet

variable {A N P T W : Type} {S : Spec A P T} {sig : Signatures N T}
  {i j o s : Shape T} {xs ys ws : Code A N P}
  {m : Type → Type} [Monad m] [LawfulMonad m] [Elgot.Iterate m] [Elgot.LawfulElgotMonad m]
  (rules : Effects.Rules A N P) (b : Bodies S sig rules.dict)
  {raw : Effects.HandlerM m A P W} {h : Prefix S (StateT W m)}

theorem code_frame (hm : Realizes raw h) (f : HasType S sig ws i o) (x : Stack S i)
    (tail : Stack S s) (w : W) :
    Denotation.code rules raw ws ⟨x.val ++ tail.val, w⟩ =
      observe tail <$> (run rules b h f x).run w := by
  have he := Elgot.iter_transfer (Elgot.StateT.body (next (model rules.test h) b))
    (Effects.stepM rules raw) (erase tail) (Sum.inl ∘ observe tail)
    (square rules b hm tail) (⟨point f .stop, x⟩, w)
  unfold run meaning
  rw [closed_of, Elgot.StateT.run_iter, ← bind_pure_comp]
  exact he

theorem code_eq (hm : Realizes raw h) (f : HasType S sig ws i o) (x : Stack S i) (w : W) :
    Denotation.code rules raw ws ⟨x.val, w⟩ = reply <$> (run rules b h f x).run w := by
  have he := code_frame rules b hm f x Data.empty w
  have ho : observe (S := S) (o := o) (W := W) Data.empty = reply := by
    funext y
    simp [observe, reply, Data.empty]
  rw [ho] at he
  simpa [Data.empty] using he

-- The image of the typed reply has a Kleisli retraction. Even if the
-- result stack type is empty, the computation u is a valid fallback.
omit [Elgot.Iterate m] [Elgot.LawfulElgotMonad m] in
theorem reply_inj {u v : m (Stack S o × W)} (he : reply <$> u = reply <$> v) : u = v := by
  classical
  let decode : Effects.Reply A W → m (Stack S o × W)
    | .ok st => if ok : Fits S o st.stack then pure (⟨st.stack, ok⟩, st.world) else u
    | .error _ _ => u
  have ht (y : Stack S o × W) : decode (reply y) = pure y := by
    simp [decode, reply, y.1.property]
  have hh := congrArg (fun z => z >>= decode) he
  simpa [← bind_pure_comp, bind_assoc, ht] using hh

theorem run_frame (hm : Realizes raw h) (f : HasType S sig ws i o) (x : Stack S i)
    (tail : Stack S s) :
    run rules b h (f.frame s) (Data.append x tail) =
      (fun z => Data.append z tail) <$> run rules b h f x := by
  funext w
  apply reply_inj
  change reply <$> (run rules b h (f.frame s) (Data.append x tail)).run w =
    reply <$> ((fun z => Data.append z tail) <$> run rules b h f x).run w
  rw [← code_eq rules b hm, Data.append_val, code_frame rules b hm f x tail]
  simp [StateT.run_map, reply]
  rfl

theorem run_seq (hm : Realizes raw h) (f : HasType S sig xs i j) (g : HasType S sig ys j o)
    (x : Stack S i) :
    run rules b h (f.seq g) x = run rules b h f x >>= run rules b h g := by
  funext w
  apply reply_inj
  change reply <$> (run rules b h (f.seq g) x).run w =
    reply <$> (run rules b h f x >>= run rules b h g).run w
  rw [← code_eq rules b hm, Denotation.code_append, code_eq rules b hm f]
  simp only [StateT.run_bind, ← bind_pure_comp, bind_assoc, pure_bind, reply, Denotation.after]
  congr 1
  funext y
  rw [code_eq rules b hm g]
  exact (bind_pure_comp _ _).symm

open CategoryTheory

theorem meaning_frame (hm : Realizes raw h) (f : HasType S sig ws i o) (s : Shape T) :
    meaning rules b h (f.frame s) =
      ((stackLayout S).lift (J (StateT W m))).frame s (meaning rules b h f) := by
  apply Kleisli.hom_ext
  apply ConcreteCategory.coe_ext
  funext x
  change Stack S (i ++ s) at x
  rw [← Data.append_cut x, frame_append]
  exact run_frame rules b hm f _ _

theorem meaning_seq (hm : Realizes raw h) (f : HasType S sig xs i j) (g : HasType S sig ys j o) :
    meaning rules b h (f.seq g) = meaning rules b h f ≫ meaning rules b h g := by
  apply Kleisli.hom_ext
  apply ConcreteCategory.coe_ext
  rw [Kleisli.Type.comp_of_eq_kleisliRight]
  exact funext (run_seq rules b hm f g)

theorem coherent {sig' : Signatures N T} (b' : Bodies S sig' rules.dict) (hm : Realizes raw h)
    (f : HasType S sig ws i o) (g : HasType S sig' ws i o) :
    meaning rules b h f = meaning rules b' h g := by
  apply Kleisli.hom_ext
  apply ConcreteCategory.coe_ext
  funext x w
  exact reply_inj ((code_eq rules b hm f x w).symm.trans (code_eq rules b' hm g x w))

end Silmaril.Calculi.Forth.Premonoidal.Recursive.Proofs
