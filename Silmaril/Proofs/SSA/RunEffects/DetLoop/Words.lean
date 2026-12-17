module

public import Silmaril.SSA.RunEffects.DetLoop.Exit
public import Silmaril.SSA.PoolTraces.History.Thms
public import Silmaril.SSA.ClosedPoolSafety.Segments.Thms

/-!
In Neel Krishnaswami's SC pools a nonreturning lifted base program
leaves the table to the observer. Hence an exact finite history determines
the table, independently of base steps, and is compatible with empty
base ownership and the original thread tokens.
-/

public section

namespace SSA.RunEffects.DetLoop.Proofs

universe u

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {A F W X Y : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {p : Part A W F} {E : Pool.Env A W F Y}
  {T : Tbl A W F} {t : A} {o : Option F} {q : E.Q}
  {c : X → Tree (thrSigF A F S).R (Y ⊕ X)} {x : X}

open Pool.PoolTraces.History

private def update (T : Tbl A W F) : Lbl A W F → Tbl A W F
  | .fork i Q => T.thIns i (Q, .running)
  | .stop i r => (T.th.val i).elim T (fun e => T.thIns i (e.1, .stopped r))
  | .join i _ => T.thDel i
  | .detach i => T.thDel i
  | .newlock i Q r => T.lkIns i (Q, .free r)
  | .acquire i _ => (T.lk.val i).elim T (fun e => T.lkIns i (e.1, .held))
  | .release i r => (T.lk.val i).elim T (fun e => T.lkIns i (e.1, .free r))
  | .destroy i _ => T.lkDel i

private theorem update_thread {U : Tbl A W F} {r r' : Part A W F} {l : Lbl A W F}
    (h : TAct sem T r l U r') : update T l = U := by
  cases h <;> simp [update, *]

private theorem update_env {U : Tbl A W F} {r r' : Part A W F} {l : Lbl A W F}
    (h : EAct sem T r l U r') : update T l = U := by
  cases h with
  | fork _ _ a _ => exact update_thread a
  | stop _ _ _ _ _ a => exact update_thread a
  | gone _ _ _ _ eq _ => simp [update, eq]
  | node _ a => exact update_thread a

def after (T : Tbl A W F) : MvLbl A W F Y → Tbl A W F
  | .node l => update T l
  | _ => T

@[expose] def table (T : Tbl A W F) (w : List (Event E)) : Tbl A W F :=
  w.foldl (fun U e => after U e.label) T

omit [Infinite A] [NomSepAlg A W] [Nominal A F] in
theorem table_snoc (w : List (Event E)) (e : Event E) :
    table T (w ++ [e]) = after (table T w) e.label := by
  simp [table, List.foldl_append]

abbrev hole (S : ActSig.{u}) (Y : Type u) (T : Tbl A W F) (t : A) (p : Part A W F) (o : Option F) :
    Cfg A S W F Y := Cfg.one T t ⊥ (emp, p.2) o

omit [∀ k, Nominal A (S.Ret k)] in
private theorem move_hole {d : Tree (thrSigF A F S).R Y} {σ : Cfg A S W F Y}
    {g g' : Part A W F} {l : MvLbl A W F Y}
    (h : Move sem (Cfg.one T t d p o) g l σ g') :
    σ = Cfg.one (after T l) t d p o ∧
      Move sem (hole S Y T t p o) g l (hole S Y (after T l) t p o) g' := by
  cases h with
  | quiet eq => exact ⟨rfl, .quiet eq⟩
  | node act fresh =>
    rw [after, update_env (T := T) act]
    exact ⟨rfl, .node act fresh⟩
  | cont hit _ _ => cases hit

omit [∀ k, Nominal A (S.Ret k)] in
private theorem fits_hole {d : Tree (thrSigF A F S).R Y} {g : Part A W F}
    (fit : Fits sem (Cfg.one T t d p o) g) : Fits sem (hole S Y T t p o) g := by
  obtain ⟨z, fit⟩ := fit
  obtain ⟨z', fit', _⟩ := fit.hole (FMap.val_single_self ..)
  rw [Cfg.hole, Cfg.one_setThr'] at fit'
  exact ⟨z', fit'⟩

variable [∀ k, Nominal A (S.Arg k)] [Nominal A Y] [MulAction (FinPerm A) E.Q]
  {b : Tree S.R Y} {v : Finset A × Cfg A S W F Y × E.Q}

private theorem step_no_exit (hw : NomSepAlg.W1 A W) (hp : Machine.Acts M.PersAct b)
    (known : Known E D (Cfg.one T t b.thrF p o) q) (nf : ¬ M.Faults b p.1)
    (ne : ∀ B y h, ¬ M.Exits b p.1 B y h)
    (st : (sys M sem E).step (D, Cfg.one T t b.thrF p o, q) v) :
    ∃ B d h, M.Step b p.1 B d h ∧ v.2.1 = Cfg.one T t (Tree.thrF d) (h, p.2) o := by
  have sup := Refinement.DeterministicPools.supports_base
    (Cfg.supports_thr known.pool (FMap.val_single_self ..)).2.1
  cases st with
  | @mk _ _ _ _ i B _ _ _ step fresh =>
    obtain rfl : i = t := Finset.mem_singleton.mp step.mem_pool
    rcases Tree.cases b with rfl | ⟨y, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [Tree.thrF_bot] at step
      exact (step.not_bot (FMap.val_single_self ..)).elim
    · exact (ne _ _ _ (.ret ..)).elim
    · rw [Tree.thrF_node] at step
      obtain ⟨g, z, y, w, h, _, join, ⟨O, act, mem, sub, dis⟩, join', _, rfl⟩ :=
        step.base_inv (FMap.val_single_self ..)
      have whole : M.Step (Tree.node a κ) z.1 B (κ y) w :=
        ⟨a, κ, O, y, rfl, act, mem, sub, ⟨D, sup, fresh.mono_right Finset.subset_union_left⟩, dis, rfl⟩
      have inv := Machine.persInv_acts (X := Y) hw (𝒜 := M.PersAct) (fun _ h => h)
      exact ⟨B, κ y, h, inv.step_alone ⟨hp, nf⟩ join.1 whole join', by rw [Cfg.one_setThr']⟩

@[expose] def LastMove (S : ActSig.{u}) (sem : F → Set (Part A W F)) (T : Tbl A W F)
    (t : A) (p : Part A W F) (o : Option F) (w : List (Event E)) : Prop :=
  ∀ w' e, w = w' ++ [e] →
    Move sem (hole S Y (table T w') t p o) (E.part e.src) e.label
      (hole S Y (table T w) t p o) (E.part e.dst) ∧
    Fits sem (hole S Y (table T w) t p o) (E.part e.dst)

theorem base_word (hw : NomSepAlg.W1 A W) (hp : Machine.Acts M.PersAct b)
    (known : Known E D (Cfg.one T t b.thrF p o) q) (nf : ¬ M.Faults b p.1)
    (ne : ∀ B y h, ¬ M.Exits b p.1 B y h) {w : List (Event E)}
    (path : Along M sem E w (D, Cfg.one T t b.thrF p o, q) v) :
    v.2.1.pool.dom ≠ ∅ ∧ LastMove S sem T t p o w := by
  have aux : ∀ w s v, Along M sem E w s v → s = (D, Cfg.one T t b.thrF p o, q) →
      (∃ (d : Tree S.R Y) (h : W), v.2.1 = Cfg.one (table T w) t d.thrF (h, p.2) o ∧
        Machine.Acts M.PersAct d ∧ ¬ M.Faults d h ∧ ∀ B y r, ¬ M.Exits d h B y r) ∧
      LastMove S sem T t p o w := by
    intro w s v path
    induction path with
    | refl => rintro rfl; exact ⟨⟨b, p.1, rfl, hp, nf, ne⟩, by simp [LastMove]⟩
    | @step w s u v pre st ih =>
      rintro rfl
      obtain ⟨K, σ, r⟩ := u
      obtain ⟨⟨d, h, rfl, pers, safe, no⟩, last⟩ := ih rfl
      have kn := Known.reach hw (reach_iff.mpr ⟨w, pre⟩) known
      obtain ⟨B, e, h', step, eq⟩ := step_no_exit hw pers kn safe no st
      exact ⟨⟨e, h', eq, ClosedPoolSafety.acts_of_reaches pers (.step step (.refl ..)),
        fun f => safe (Machine.Halts.step step f), fun _ _ _ ex => no _ _ _ (.step step ex)⟩, last⟩
    | @move w s u v e pre mv ih =>
      rintro rfl
      obtain ⟨K, σ, r⟩ := u
      obtain ⟨⟨d, h, rfl, pers, safe, no⟩, _⟩ := ih rfl
      cases mv with
      | mk _ ev act fit _ =>
        obtain ⟨_, eq⟩ := ev
        obtain ⟨rfl, act'⟩ := move_hole act
        refine ⟨⟨d, h, ?_, pers, safe, no⟩, ?_⟩
        · rw [table_snoc, eq]
        · intro w' e' same
          obtain ⟨rfl, rfl⟩ := List.concat_inj.mp (by simpa only [List.concat_eq_append] using same)
          rw [table_snoc, eq]
          exact ⟨act', fits_hole (p := (h, p.2)) fit⟩
  obtain ⟨⟨d, h, eq, _⟩, last⟩ := aux _ _ _ path rfl
  exact ⟨by rw [eq]; exact Finset.singleton_ne_empty t, last⟩

end SSA.RunEffects.DetLoop.Proofs
