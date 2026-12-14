module

public import Silmaril.Calculi.Forth.ToSSA.Model
import Silmaril.Calculi.Forth.Premonoidal.Stack.Thms

public section
namespace Silmaril.Calculi.Forth.ToSSA.Proofs

open Typed Isotope Isotope.LambdaSSA.Semantics Premonoidal

universe v
variable {A N P T Φ : Type} {S : Spec A P T} {m : Type → Type v} [Monad m] [LawfulMonad m]

theorem pack_injective : Function.Injective (pack (A := A)) := by
  intro xs ys h
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [pack]
  | cons a xs ih =>
    cases ys with
    | nil => cases h
    | cons b ys =>
      obtain ⟨hab, hxs⟩ := Value.pair.inj h
      rw [Value.atom.inj hab, ih hxs]

private theorem length_eq {i : Shape T} {xs} (h : Fits S i xs) : i.length = xs.length := by
  induction h <;> simp_all

variable (bad : m (Value A)) (op : Erasure.Primitive m Φ A)

theorem split_eval (xs ys : List A) (env : Env A) (he : env 0 = pack (xs ++ ys)) :
    Erasure.term bad op env (split xs.length) = pure (.pair (pack xs) (pack ys)) := by
  induction xs generalizing env with
  | nil => simp [split, Erasure.term, pack, he]
  | cons a xs ih =>
    simp only [List.length_cons, split, Erasure.term, pure_bind, he, List.cons_append, pack]
    rw [ih _ rfl]
    simp [extend]

theorem join_eval (xs ys : List A) (env : Env A) (k : Nat)
    (hx : env 0 = pack xs) (hy : env k = pack ys) :
    Erasure.term bad op env (join xs.length k) = pure (pack (xs ++ ys)) := by
  induction xs generalizing env k with
  | nil => simp [join, Erasure.term, hy]
  | cons a xs ih =>
    simp only [List.length_cons, join, Erasure.term, pure_bind, hx, List.cons_append, pack]
    rw [ih (extend (extend env (.atom a)) (pack xs)) (k + 2) rfl hy]
    simp

variable {test : A → Bool} {h : Handler S m} {instr : Erasure.Primitive m (Op S) A}

private theorem primitive_eval (compat : Compatible test h instr) (p : P) (e : Effect T)
    (ok : S.prim p e) {s} (x : Stack S e.input) (y : Stack S s) (env : Env A)
    (he : env 0 = encode (Data.append x y)) :
    Erasure.term bad instr env (primitive p e ok) =
      encode <$> h p ⟨e, ok, s, rfl, rfl⟩ (Data.append x y) := by
  obtain ⟨reply, hi, hh⟩ := compat.prim p e ok x
  rw [encode, Data.append_val] at he
  rw [primitive, Erasure.term, length_eq x.property, split_eval bad instr _ _ _ he]
  simp only [pure_bind, Erasure.term, extend_succ, extend_zero]
  rw [← encode, hi, hh s y]
  simp only [← bind_pure_comp, bind_assoc, pure_bind]
  apply congrArg (Bind.bind reply)
  funext z
  simp only [encode, Data.append_val]
  rw [length_eq z.property]
  exact join_eval bad instr _ _ _ _ rfl rfl

theorem agreement {d : Dictionary A N P} {ws i o} (f : Finite S d ws i o)
    (compat : Compatible test h instr) (x : Stack S i) (env : Env A) (he : env 0 = encode x) :
    Erasure.term bad instr env (compile f) = encode <$> f.denote test h x := by
  induction f generalizing env with
  | skip => simp [compile, Finite.denote, Finite.fold, algebra, kleisli, Erasure.term, he]
  | lit a =>
    simp [compile, Finite.denote, Finite.fold, algebra, kleisli, Erasure.term, compat.lit, he,
      Stack.push, encode, pack]
  | call _ _ ih => exact ih x env he
  | prim hp =>
    obtain ⟨e, ok, s, rfl, rfl⟩ := hp
    rw [← Data.append_cut x] at he ⊢
    exact primitive_eval bad compat _ e ok _ _ env he
  | seq f g ih ig =>
    change (Erasure.term bad instr env (compile f) >>= fun z =>
      Erasure.term bad instr (extend env z) (compile g)) =
      encode <$> (f.denote test h x >>= g.denote test h)
    rw [ih x env he]
    simp only [← bind_pure_comp, bind_assoc, pure_bind]
    apply congrArg (Bind.bind (f.denote test h x))
    funext y
    rw [ig y _ rfl, bind_pure_comp]
  | @branch _ _ t _ _ ok f g ih ig =>
    have hs : env 0 = .pair (.atom x.pop.1.val) (encode x.pop.2) := by
      rw [he, ← Data.cons_pop x]
      rfl
    change Erasure.term bad instr env (branch ok (compile f) (compile g)) =
      encode <$> (if test x.pop.1.val then f.denote test h x.pop.2 else g.denote test h x.pop.2)
    simp only [branch, Erasure.term, hs, pure_bind, extend_succ, extend_zero]
    rw [compat.flag t ok _ x.pop.1.property]
    cases test x.pop.1.val <;> simp [decision]
    · exact ig _ _ rfl
    · exact ih _ _ rfl

theorem execute_seq {d : Dictionary A N P} {xs ys i j o} (f : Finite S d xs i j)
    (g : Finite S d ys j o) (compat : Compatible test h instr) (x : Stack S i) :
    execute bad instr (compile (f.seq g)) (encode x) =
      (execute bad instr (compile f) (encode x) >>= execute bad instr (compile g)) := by
  unfold execute
  rw [agreement bad (f.seq g) compat x _ rfl, agreement bad f compat x _ rfl]
  change encode <$> (f.denote test h x >>= g.denote test h) = _
  simp only [← bind_pure_comp, bind_assoc, pure_bind]
  apply congrArg (Bind.bind (f.denote test h x))
  funext y
  rw [agreement bad g compat y _ rfl, bind_pure_comp]

end Silmaril.Calculi.Forth.ToSSA.Proofs
