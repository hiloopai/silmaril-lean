module

public import Silmaril.SSA.StagePrefix.First.Thms
public import Silmaril.SSA.KrishnaswamiUnifForward.Thread.PoolLazyFwd.Shared.Defs

/-! Independent proofs for the loop stage proposed by Neel Krishnaswami
in *ssa-v2*, §4.15. See `docs/ssa/ssa-v2/comparisons/stage-prefix.md`. -/

public section

universe u

namespace SSA.Pool.StagePrefix

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open SSA.Vc314fd3e.SC.Pool.Env (goOn)
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y A : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
  {R : Y ⊕ A → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}

namespace Proofs

variable {ok : (Env.lazyOf M sem E G R F).Q → Prop} {u v : Point S E A}
  (d : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R Y)

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem no_pub {E₁ : SSA.Pool.Env 𝔸 W Fml Y} {x y : LzSt 𝔸 S W Fml Y E₁.Q}
    {l : MvLbl 𝔸 W Fml (Y ⊕ A)} (h : LzPub sem E₁ x l y) (e : x.pool.toTbl = Tbl.nil) : False := by
  cases h with
  | rel hl =>
    have eq := congrArg (fun s => s.lk) e
    dsimp only at eq
    rw [eq] at hl
    cases hl
  | stop ha =>
    have eq := congrArg (fun s => s.th) e
    dsimp only at eq
    rw [eq] at ha
    cases ha

-- At a start there is no rest thread that could step.
private theorem thr_label {g : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q}
    {sn B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml (Y ⊕ A)} {x}
    (h : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E F) G R (LzSt.start S Y g o sn) B N l x) :
    ∃ t z p tk, l = .cont t z p tk := by
  cases h with
  | out _ hb =>
    cases hb <;> contradiction
  | own _ st =>
    have bad := st.mem_pool
    exact (Finset.notMem_empty _ bad).elim
  | resume => exact ⟨_, _, _, _, rfl⟩

/-- One gated move preserves its mark when the flag is forgotten. -/
theorem drop_move {acc : Bool} (h : (sys M sem ((Env.lazyOf M sem E G R F).gate ok)).move u acc v) :
    (sys M sem (Env.lazyOf M sem E G R F)).move (u.1, u.2.1, u.2.2.1) acc (v.1, v.2.1, v.2.2.1) := by
  cases h with
  | mk fit act mv post hd => exact EMove.mk fit act.1 mv post hd

theorem drop_step (h : (sys M sem ((Env.lazyOf M sem E G R F).gate ok)).step u v) :
    (sys M sem (Env.lazyOf M sem E G R F)).step (u.1, u.2.1, u.2.2.1) (v.1, v.2.1, v.2.2.1) := by
  cases h with
  | mk fit st hd => exact EStep.mk fit st hd

/-- Until collection the same steps are available with any continuation. -/
theorem step (start : AtStart u) (h : (before M sem ((Env.lazyOf M sem E G R F).gate ok)).step u v) :
    AtStart v ∧ (sys M sem (goOn M sem E F d)).step (beside u) (beside v) := by
  have st := drop_step h
  unfold AtStart at start
  rw [start] at st
  obtain ⟨eq, run⟩ := lazy_pre_step d st
  change v.2.2.1 = _ at eq
  constructor
  · unfold AtStart
    rw [eq]
    rfl
  · unfold beside
    rw [eq, start]
    exact run

/-- A noncollecting observer move keeps the rest empty, including in the
projection to the liberal observer with a fixed continuation. -/
theorem move {acc : Bool} (start : AtStart u)
    (h : (before M sem ((Env.lazyOf M sem E G R F).gate ok)).move u acc v) :
    AtStart v ∧ (before M sem (goOn M sem E F d)).move (beside u) acc (beside v) := by
  have mv := drop_move h.1
  unfold AtStart at start
  rw [start] at mv
  rcases lazy_pre_move d mv with ⟨g', o', sn', eq, _, hm⟩ | ⟨x, _, t, _, _, _, _, eq, thr⟩
  · change v.2.2.1 = _ at eq
    refine ⟨?_, ?_, h.2⟩
    · unfold AtStart
      rw [eq]
      rfl
    · unfold beside
      rw [eq, start]
      exact hm
  -- A continuation installs a thread. An alternative realization of
  -- this same move cannot have a different kind of label.
  change v.2.2.1 = _ at eq
  rw [eq] at mv
  have same := h.2
  obtain ⟨_, _, _, pool, _⟩ := LzThr.cont_start thr
  generalize hstart : lzOf u.2.2.1 = st at mv pool
  generalize u.1 = D, u.2.1 = σ, v.1 = D', v.2.1 = ρ at mv same
  cases mv with
  | mk _ act m _ _ =>
    rcases act.1 with ⟨ht, _⟩ | ⟨hp, _⟩ | ⟨_, _, _, keep, _⟩
    · exact ((out_changed m).mpr (thr_label ht) same).elim
    · exact (no_pub hp rfl).elim
    · rw [keep] at pool
      have bad := congrArg (fun s => s.pool.dom) pool
      change (∅ : Finset 𝔸) = insert t ∅ at bad
      exact (Finset.notMem_empty t (bad.symm ▸ Finset.mem_insert_self t ∅)).elim

/-- Recover the very label used by the gate, the matching continuation and
pool move, and the fits and freshness needed at a stage boundary. -/
theorem take {acc : Bool} (start : AtStart u)
    (h : (sys M sem ((Env.lazyOf M sem E G R F).gate ok)).move u acc v)
    (ne : v.2.1.out.dom ≠ u.2.1.out.dom) :
    let x := lzOf u.2.2.1
    let y := lzOf v.2.2.1
    ∃ t z p tk B whole,
      v.2.2.1 = .inl y ∧ v.1 = u.1 ∪ B ∪ supp (𝔸 := 𝔸) whole.1 ∧
      FitsAt sem u.2.1 x.prod whole ∧
      LzThr M sem (SSA.SC.Pool.Env.liberal M sem E F) G R
        (LzSt.start S Y x.prod x.env x.seen) B B (.cont t z p tk) y ∧
      Move sem u.2.1 x.prod (.cont t z p tk) v.2.1 (LzSt.shown y) ∧
      Fits sem v.2.1 (LzSt.shown y) ∧ Disjoint B (u.1 ∪ supp (𝔸 := 𝔸) whole.1) ∧
      (acc = true → F x.env.env) ∧ (∀ a, z = Sum.inr a → u.2.2.2 = true ∨ ok u.2.2.1) := by
  rcases u with ⟨D, σ, x, flag⟩
  rcases v with ⟨D', ρ, y, flag'⟩
  obtain ⟨g, o, sn, rfl⟩ : ∃ g o sn, x = .inl (LzSt.start S Y g o sn) :=
    ⟨_, _, _, start⟩
  have raw := drop_move h
  obtain ⟨q, rfl⟩ : ∃ q, y = .inl q := by
    rcases lazy_pre_move (fun _ => ⊥) raw with ⟨_, _, _, eq, _⟩ | ⟨_, _, _, _, _, _, _, eq, _⟩
    · exact ⟨_, eq⟩
    · exact ⟨_, eq⟩
  cases h with
  | mk fit act m fits fresh =>
    obtain ⟨t, z, p, tk, rfl⟩ := (out_changed m).mp ne
    obtain ⟨rest, _, gate⟩ := act
    rcases rest.1 with ⟨cont, marked, _⟩ | ⟨pub, _⟩ | ⟨_, rel, _⟩
    · have nb := (LzThr.cont_start cont).1
      have part : ((Env.lazyOf M sem E G R F).gate ok).part (.inl (LzSt.start S Y g o sn), flag) = g :=
        LzSt.shown_start _ _ _
      erw [part] at fit m
      rw [nb] at cont
      refine ⟨t, z, p, tk, _, _, rfl, ?_, fit, cont, m, fits, fresh, marked, ?_⟩
      · rw [nb]
      · rintro a rfl
        exact gate t a p tk rfl
    · exact (no_pub pub rfl).elim
    · exact (LRel.not_cont rel).elim

end Proofs

end SSA.Pool.StagePrefix
