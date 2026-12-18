module

public import Silmaril.SSA.StageDemand.Defs
public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong2.Thms

/-! Independent inversion of Neel Krishnaswami's rest and late observer rules. -/

public section

universe u

namespace SSA.Pool.StageDemand

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.Ve2a996fe.SC.Pool.Env (lazy)

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y Z : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {U : Set E.Q}
  {G : Finset 𝔸} {hid : E.Q → Finset 𝔸}
  {R : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}

namespace Proofs

private theorem binds {x x' : LzSt 𝔸 S W Fml Y E.Q} {l : MvLbl 𝔸 W Fml Z}
    (wait : WaitsForResult E F U) (bd : LzBd x l x') (hx : x.env ∈ U) : x'.env ∈ U := by
  induction bd with
  | one => exact wait.swap _ _ _ hx
  | more _ _ _ _ ih => exact wait.swap _ _ _ ih

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
private theorem beside {l : MvLbl 𝔸 W Fml Z} {l' : MvLbl 𝔸 W Fml Y}
    {σ σ' : Cfg 𝔸 S W Fml Y} {p p' : Part 𝔸 W Fml} {q q' : E.Q}
    {B N : Finset 𝔸} {b : Bool} (wait : WaitsForResult E F U) (hq : q ∈ U)
    (labels : LRel NoRes l l') (act : BsEnv sem E (σ, p, q) B N l' b (σ', p', q'))
    (same : σ' = σ) : q' ∈ U ∧ b = false := by
  cases act with
  | env mv _ _ _ =>
    apply wait.other _ _ _ _ _ _ hq mv
    rintro t y r tk rfl
    exact labels.flip.not_cont
  | @take _ _ _ _ _ _ _ t _ _ _ _ hit _ _ _ =>
    have eq := congrArg (fun a : Cfg 𝔸 S W Fml Y => a.out.val t) same
    change (σ.out.erase t).val t = σ.out.val t at eq
    rw [FMap.val_erase_self, hit] at eq
    cases eq

private theorem rest {x x' : LzSt 𝔸 S W Fml Y E.Q} {l : MvLbl 𝔸 W Fml Z}
    {B N : Finset 𝔸} {b : Bool} (wait : WaitsForResult E F U)
    (act : (SSA.Ve2a996fe.SC.Pool.Env.rest M sem E G hid R F).move x B N l b x')
    (hx : x.env ∈ U) : x'.env ∈ U ∧ b = false := by
  rcases act.1 with ⟨thr, mark, _⟩ | ⟨pub, _, _, unmarked, _⟩ | ⟨l', labels, mv, same, _⟩
  · have unmarked : b = false := Bool.eq_false_iff.mpr fun h => wait.unmarked _ hx (mark h)
    cases thr <;> exact ⟨hx, unmarked⟩
  · cases pub <;> exact ⟨hx, unmarked⟩
  · exact beside wait hx labels mv same

/-- Even the two moves through a late binding state preserve the wait and are unmarked. -/
theorem WaitsForResult.move (wait : WaitsForResult E F U)
    {x x' : (lazy M sem E G hid R F).Q} {l : MvLbl 𝔸 W Fml Z} {B N : Finset 𝔸} {b : Bool}
    (hx : (lzOf x).env ∈ U) (act : (lazy M sem E G hid R F).move x B N l b x') :
    (lzOf x').env ∈ U ∧ b = false := by
  rcases x with x | x <;> rcases x' with x' | x'
  · exact rest wait act hx
  · obtain ⟨_, bd, evt, _⟩ := act
    exact rest wait evt (binds wait bd hx)
  · obtain ⟨rfl, _, _, _, unmarked⟩ := act
    exact ⟨hx, unmarked⟩
  · exact act.elim

variable {u v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (lazy M sem E G hid R F).Q}

/-- Arbitrary pool steps and lazy events cannot reach a first marked move. -/
theorem WaitsForResult.no_mark (wait : WaitsForResult E F U) (hu : (lzOf u.2.2).env ∈ U)
    (path : (sys M sem (lazy M sem E G hid R F)).Reach u v) :
    ¬ ∃ w, (sys M sem (lazy M sem E G hid R F)).move v true w := by
  have here : (lzOf v.2.2).env ∈ U := by
    induction path with
    | refl => exact hu
    | tail _ go ih =>
      rcases go with step | ⟨_, mv⟩
      · cases step
        exact ih
      · cases mv with
        | mk _ evt _ _ _ => exact (WaitsForResult.move wait ih evt).1
  rintro ⟨_, mv⟩
  cases mv with
  | mk _ evt _ _ _ => exact Bool.noConfusion (WaitsForResult.move wait here evt).2

/-- A waiting observer rules out infinite marks independently of the round pool. -/
theorem WaitsForResult.not_inf (wait : WaitsForResult E F U) (hu : (lzOf u.2.2).env ∈ U) :
    ¬ (sys M sem (lazy M sem E G hid R F)).Inf u := by
  intro inf
  obtain ⟨_, _, path, mark, _⟩ := inf.unfold
  exact WaitsForResult.no_mark wait hu path ⟨_, mark⟩

variable {A : Type u} [Nominal 𝔸 A]
  {Rs : Y ⊕ A → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}

/-- Neither an initially open gate nor an arbitrary gate exception restores marks. -/
theorem WaitsForResult.not_gated_inf (wait : WaitsForResult E F U)
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml (Y ⊕ A)} {x : (lazy M sem E G hid Rs F).Q}
    (hx : (lzOf x).env ∈ U) (ok : (lazy M sem E G hid Rs F).Q → Prop) (flag : Bool) :
    ¬ Infs M sem ((lazy M sem E G hid Rs F).gate ok) D σ (x, flag) := by
  intro inf
  exact WaitsForResult.not_inf wait hx ((gate_sim _).inf rfl inf)

end Proofs
end SSA.Pool.StageDemand
