module

public import Silmaril.Calculi.Forth.Premonoidal.Kleisli.Thms

public section
namespace Silmaril.Calculi.Forth.Premonoidal.Concrete.Proofs
open Typed CategoryTheory Data

variable {A N P T : Type} {S : Spec A P T} {m : Type → Type} [Monad m] [LawfulMonad m]
  {i o s : Shape T} (test : A → Bool) (h : Prefix S m)
  {d : Dictionary A N P} {ws : Code A N P}

private theorem cast_val (e : i = o) (x : Stack S i) :
    (e ▸ x : Stack S o).val = x.val := by cases e; rfl

omit [LawfulMonad m] in
private theorem handler_apply {p : P} (hp : PrimType S p i o)
    (a : Stack S hp.effect.input) (b : Stack S hp.tail) (x : Stack S i)
    (hx : x.val = a.val ++ b.val) :
    handler h p hp x =
      (fun z => (hp.output.symm ▸ append z b : Stack S o)) <$> h p hp.effect hp.valid a := by
  obtain ⟨e, ok, u, rfl, rfl⟩ := hp
  have : x = append a b := Subtype.ext (hx.trans (append_val _ _).symm)
  subst x
  simp [handler]

theorem handler_frame {p : P} (hp : PrimType S p i o) (x : Stack S i) (y : Stack S s) :
    handler h p (hp.frame s) (append x y) = (fun z => append z y) <$> handler h p hp x := by
  obtain ⟨e, ok, u, rfl, rfl⟩ := hp
  let hp : PrimType S p (e.input ++ u) (e.output ++ u) := ⟨e, ok, u, rfl, rfl⟩
  let a := (cut e.input u x).2
  let b := (cut e.input u x).1
  have hx : x.val = a.val ++ b.val := (congrArg Subtype.val (append_cut x)).symm.trans
    (append_val _ _)
  have hxy : (append x y).val = a.val ++ (append b y).val := by simp [hx]
  change handler h p (hp.frame s) _ = _ <$> handler h p hp x
  rw [handler_apply h hp a b x hx, handler_apply h (hp.frame s) a (append b y) _ hxy]
  simp only [Functor.map_map]
  congr 1
  funext z
  apply Subtype.ext
  simp only [cast_val, append_val]
  change Stack S e.output at z
  change (append z (append b y)).val = (append z b).val ++ y.val
  simp

theorem denote_frame (p : Finite S d ws i o) (x : Stack S i) (y : Stack S s) :
    (p.frame s).denote test (handler h) (append x y) =
      (fun z => append z y) <$> p.denote test (handler h) x := by
  induction p with
  | skip => exact (map_pure (f := m) (fun z => append z y) x).symm
  | lit a => exact (map_pure (f := m) (fun z => append z y) (x.push a)).symm
  | prim hp => exact handler_frame h hp x y
  | call _ _ ih => exact ih x
  | seq p q ih ih' =>
    change (p.frame s).denote test (handler h) (append x y) >>=
      (q.frame s).denote test (handler h) = _ <$> (p.denote test (handler h) x >>=
      q.denote test (handler h))
    rw [ih]
    simp [← bind_pure_comp, bind_assoc, ih']
  | branch ok p q ih ih' =>
    change (if test x.pop.1.val then (p.frame s).denote test (handler h) (append x.pop.2 y)
      else (q.frame s).denote test (handler h) (append x.pop.2 y)) =
        _ <$> (if test x.pop.1.val then p.denote test (handler h) x.pop.2
          else q.denote test (handler h) x.pop.2)
    split <;> first | exact ih _ | exact ih' _

theorem frame_agreement (p : Finite S d ws i o) (s : Shape T) :
    (model test h).denote (p.frame s) =
      ((stackLayout S).lift (J m)).frame s ((model test h).denote p) := by
  apply Kleisli.hom_ext
  apply ConcreteCategory.coe_ext
  funext x
  change Stack S (i ++ s) at x
  rw [← append_cut x, frame_append, agreement, agreement]
  exact denote_frame test h p _ _

end Silmaril.Calculi.Forth.Premonoidal.Concrete.Proofs
