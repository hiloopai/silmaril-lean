module

public import Silmaril.SSA.StageReader.Heads.Thms
public import Silmaril.SSA.StageReader.Labels.Thms
public import Silmaril.SSA.KrishnaswamiPEKnown.Thread.PoolSidesPEGiven.Thms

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

variable {d : X → Tree (thrSigF 𝔸 Fml S).R Z}
  {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (lazy M sem E G hid R F).Q}
  {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (lazy M sem E G hid R F).Q} {b : Bool}

namespace Proofs

private theorem part_eq :
    (lazy M sem E G hid R F).part = (lazy M sem E G hid T F).part := by
  funext q
  cases q <;> rfl

omit [Nominal 𝔸 Z] in
private theorem advance (h : Reading M sem (lazy M sem E G hid R F) d u v)
    (tr : (sys M sem (lazy M sem E G hid R F)).tr u u')
    (eq : v'.1 = u'.1) (state : v'.2.2 = u'.2.2) (pool : PRel (Cont d) NoRes u'.2.1 v'.2.1) :
    Reading M sem (lazy M sem E G hid R F) d u' v' := by
  have path : (sys M sem (lazy M sem E G hid R F)).Reach u u' := Relation.ReflTransGen.single tr
  exact ⟨eq, state, pool, SSA.Veacde6ef.SC.Pool.sys_reach_fits path h.fit,
    fun w more => h.empty w (path.trans more)⟩

theorem step (h : Reading M sem (lazy M sem E G hid R F) d u v)
    (st : (sys M sem (lazy M sem E G hid R F)).step u u') :
    ∃ v', (sys M sem (lazy M sem E G hid T F)).step v v' ∧
      Reading M sem (lazy M sem E G hid R F) d u' v' := by
  have go := st
  cases go with
  | @mk D σ σ' q t B N w fit st' fresh =>
    obtain ⟨K, ρ, r⟩ := v
    have names : K = D := h.names
    have state : r = q := h.state
    subst K; subst r
    obtain ⟨ρ', next, rel⟩ := Step.rel h.pool st' (by
      intro c b p a e no
      rcases h.head a e with ⟨bot, _⟩ | heads
      · exact (no bot).elim
      · exact heads)
    rw [part_eq (R := R) (T := T)] at fit next
    exact ⟨(_, ρ', q), EStep.mk (h.pool.fitsAt fit) next fresh, advance h (.inl st) rfl rfl rel⟩

theorem step_back (h : Reading M sem (lazy M sem E G hid R F) d u v)
    (st : (sys M sem (lazy M sem E G hid T F)).step v v') :
    ∃ u', (sys M sem (lazy M sem E G hid R F)).step u u' ∧
      Reading M sem (lazy M sem E G hid R F) d u' v' := by
  cases st with
  | @mk D ρ ρ' q t B N w fit st fresh =>
    obtain ⟨K, σ, r⟩ := u
    have names : D = K := h.names
    have state : q = r := h.state
    subst K; subst r
    obtain ⟨σ', next, rel⟩ := Step.rel h.pool.flip st (by
      intro b c p e a no
      rcases h.head a e with ⟨_, bot⟩ | heads
      · exact (no bot).elim
      · exact heads.flip)
    rw [part_eq (R := T) (T := R)] at fit next
    have go : (sys M sem (lazy M sem E G hid R F)).step (D, σ, q)
        (D ∪ N ∪ supp (𝔸 := 𝔸) w.1, σ', q) := EStep.mk (h.pool.flip.fitsAt fit) next fresh
    exact ⟨_, go, advance h (.inl go) rfl rfl rel.flip⟩

theorem move (h : Reading M sem (lazy M sem E G hid R F) d u v)
    (mv : (sys M sem (lazy M sem E G hid R F)).move u b u') :
    ∃ v', (sys M sem (lazy M sem E G hid T F)).move v b v' ∧
      Reading M sem (lazy M sem E G hid R F) d u' v' := by
  have go := mv
  cases go with
  | @mk D σ σ' q q' B N l w fit obs act post fresh =>
    obtain ⟨K, ρ, r⟩ := v
    have names : K = D := h.names
    have state : r = q := h.state
    subst K; subst r
    obtain ⟨_, ρ', next, rel, label⟩ := Move.rel h.pool act
    rw [part_eq (R := R) (T := T)] at fit next post
    refine ⟨(_, ρ', q'), ?_, advance h (.inr ⟨b, mv⟩) rfl rfl rel⟩
    exact EMove.mk (h.pool.fitsAt fit) (event label obs) next (rel.fits_iff.mpr post) fresh

theorem move_back (h : Reading M sem (lazy M sem E G hid R F) d u v)
    (mv : (sys M sem (lazy M sem E G hid T F)).move v b v') :
    ∃ u', (sys M sem (lazy M sem E G hid R F)).move u b u' ∧
      Reading M sem (lazy M sem E G hid R F) d u' v' := by
  cases mv with
  | @mk D ρ ρ' q q' B N l w fit obs act post fresh =>
    obtain ⟨K, σ, r⟩ := u
    have names : D = K := h.names
    have state : q = r := h.state
    subst K; subst r
    obtain ⟨l', σ', next, rel, label⟩ := Move.rel h.pool.flip act
    change LRel NoRes l l' at label
    rw [part_eq (R := T) (T := R)] at fit next post
    have go : (sys M sem (lazy M sem E G hid R F)).move (D, σ, q) b
        (D ∪ N ∪ supp (𝔸 := 𝔸) w.1, σ', q') :=
      EMove.mk (h.pool.flip.fitsAt fit) (event (R := T) (T := R) label obs) next (rel.fits_iff.mpr post) fresh
    exact ⟨_, go, advance h (.inr ⟨b, go⟩) rfl rfl rel.flip⟩

end Proofs
end SSA.Pool.StageReader
