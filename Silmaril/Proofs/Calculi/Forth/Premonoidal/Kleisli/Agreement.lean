module

public import Silmaril.Proofs.Calculi.Forth.Premonoidal.Kleisli.Combinators

public section
namespace Silmaril.Calculi.Forth.Premonoidal.Concrete.Proofs
open Typed CategoryTheory CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A N P T : Type} {S : Spec A P T} {m : Type → Type} [Monad m] [LawfulMonad m]
  {i o : Shape T} (test : A → Bool) (h : Prefix S m)
  {d : Dictionary A N P} {ws : Code A N P}

theorem frame_append (s : Shape T) (f : ((stackLayout S).lift (J m)).Arrow i o)
    (x : Stack S i) (y : Stack S s) :
    (((stackLayout S).lift (J m)).frame s f).of (Data.append x y) =
      (fun z => Data.append z y) <$> (show m (Stack S o) from f.of x) := by
  erw [frame_of]
  change (fun z => Data.append z (Data.cut i s (Data.append x y)).1) <$>
    (show m (Stack S o) from f.of (Data.cut i s (Data.append x y)).2) = _
  rw [Data.cut_append]

theorem lit_of (a : A) (x : Stack S i) :
    ((model test h).algebra.lit a i).of x = (pure (x.push a) : m _) := by
  change (((stackLayout S).lift (J m)).frame i ((model test h).lit a)).of
    (Data.append Data.empty x) = _
  rw [frame_append]
  change (fun z => Data.append z x) <$> (pure (Data.empty.push a) : m _) = _
  rw [map_pure]
  rfl

theorem prim_of (p : P) (hp : PrimType S p i o) (x : Stack S i) :
    ((model test h).algebra.prim p hp).of x = handler h p hp x := by
  obtain ⟨e, ok, s, rfl, rfl⟩ := hp
  exact frame_of (stackLayout S) s ((model test h).prim p e ok) x

theorem branch_pop {t : T} {U : K m} (ok : S.flag t)
    (f g : ((stackLayout S).lift (J m)).obj i ⟶ U) (x : Stack S (t :: i)) :
    ((model test h).route ok i ≫ coprod.desc f g).of x =
      if test x.pop.1.val then f.of x.pop.2 else g.of x.pop.2 := by
  rw [← Data.cons_pop x]
  exact branch_of (stackLayout S) (operations test h) ok f g
    (Data.cons x.pop.1 Data.empty) x.pop.2

theorem agreement (p : Finite S d ws i o) (x : Stack S i) :
    ((model test h).denote p).of x = p.denote test (handler h) x := by
  induction p with
  | skip => rfl
  | lit a => exact lit_of test h a x
  | prim hp => exact prim_of test h _ hp x
  | call found p ih => exact ih x
  | seq p q ih ih' =>
    rw [Model.denote_seq, comp_apply]
    exact congrArg₂ (fun u k => u >>= k) (ih x) (funext ih')
  | branch ok p q ih ih' =>
    refine (branch_pop test h ok _ _ x).trans ?_
    change (if test x.pop.1.val then ((model test h).denote p).of x.pop.2
      else ((model test h).denote q).of x.pop.2) = _
    rw [ih, ih']
    rfl

end Silmaril.Calculi.Forth.Premonoidal.Concrete.Proofs
