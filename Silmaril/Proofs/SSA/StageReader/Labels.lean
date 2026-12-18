module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBack.Thms

/-! Independent proofs for Neel Krishnaswami's loop stage. -/

public section

universe u

namespace SSA.Pool.StageReader

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.Ve2a996fe.SC.Pool.Env (lazy)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml X Z Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] [Nominal 𝔸 Z] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {G D : Finset 𝔸} {hid : E.Q → Finset 𝔸}
  {R : X → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {T : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}

namespace Proofs

variable {l : MvLbl 𝔸 W Fml X} {l' : MvLbl 𝔸 W Fml Z}
  {x x' : LzSt 𝔸 S W Fml Y E.Q} {B N : Finset 𝔸} {b : Bool}

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [Nominal 𝔸 X] [Nominal 𝔸 Z] [Nominal 𝔸 Y] in
private theorem third (h : LRel NoRes l l') {k : MvLbl 𝔸 W Fml Y} (a : LRel NoRes l k) :
    LRel NoRes l' k := by
  cases h with
  | quiet => cases a; exact .quiet
  | node v => cases a; exact .node v
  | cont _ _ _ e => exact e.elim

private theorem thread (h : LRel NoRes l l') (a : LzThr M sem E G R x B N l x') :
    LzThr M sem E G T x B N l' x' := by
  cases a with
  | out k step made rel stop prod =>
    rw [h.names_noRes.2]
    exact .out (third h k) step made rel stop prod
  | own a s no j k prod shown supp =>
    cases h
    exact .own a s no j k prod shown supp
  | resume => exact h.not_cont.elim

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [MulAction (FinPerm 𝔸) E.Q] in
private theorem pub (h : LRel NoRes l l') (a : LzPub sem E x l x') : LzPub sem E x l' x' := by
  cases a with
  | rel key priv prod =>
    rw [h.names_noRes.2]
    cases h
    exact .rel key priv prod
  | stop key priv strip j k prod =>
    rw [h.names_noRes.2]
    cases h
    exact .stop key priv strip j k prod

private theorem bd (h : LRel NoRes l l') (a : LzBd x l x') : LzBd x l' x' := by
  induction a with
  | one w g u no =>
    exact .one w (h.names_noRes.1 ▸ g) u (h.names_noRes.2 ▸ no)
  | more prev w g u ih => exact .more (ih h) w (h.names_noRes.1 ▸ g) u

private theorem rest (h : LRel NoRes l l')
    (a : (SSA.Ve2a996fe.SC.Pool.Env.rest M sem E G hid R F).move x B N l b x') :
    (SSA.Ve2a996fe.SC.Pool.Env.rest M sem E G hid T F).move x B N l' b x' := by
  obtain ⟨evt, no, no', know, stop⟩ := a
  have eq := h.names_noRes.2
  refine ⟨?_, eq ▸ no, eq ▸ no', know, ?_⟩
  · rcases evt with ⟨s, acc, dis⟩ | ⟨p, emp, emp', acc, dis⟩ | ⟨k, rel, step, a, w, pr, c, seen, park⟩
    · exact .inl ⟨thread h s, acc, eq ▸ dis⟩
    · exact .inr (.inl ⟨pub h p, emp, emp', acc, eq ▸ dis⟩)
    · exact .inr (.inr ⟨k, third h rel, step, a, w, pr, c, eq ▸ seen, park⟩)
  · intro t p e
    subst l'
    cases h
    exact stop t p rfl

theorem event {q q' : (lazy M sem E G hid R F).Q} (h : LRel NoRes l l')
    (a : (lazy M sem E G hid R F).move q B N l b q') :
    (lazy M sem E G hid T F).move q B N l' b q' := by
  rcases q with x | x <;> rcases q' with y | y
  · exact rest h a
  · obtain ⟨z, bind, mv, ok⟩ := a
    refine ⟨z, bd h bind, rest h mv, ?_⟩
    cases h with
    | quiet => exact ok
    | node => exact ok
    | cont _ _ _ e => exact e.elim
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := a
    cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact a

end Proofs
end SSA.Pool.StageReader
