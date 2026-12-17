module

public import Silmaril.Proofs.SSA.OfferNI.Letters
import Silmaril.SSA.Krishnaswami.Thread.PoolFrameRun.Thms

/-! Adapt a real outside move. The common frame can be restored on
either side by quiet moves because only heap values change. -/

namespace SSA.Pool.OfferNI.Proofs
open _root_.SSA Nom SepAlg Pool RoundNames RoundNames.Receipt RoundNames.PayloadSwap
open PoolTraces.History
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {X : Type} [Nominal A X]
  {S : ActSig} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S (Heap A)} {E : Env A (Heap A) (Std.Fml A) X}

variable {w v : A} {T U T' : Table A} {K : Set (Slot A)} {g g' : Payload A}
  {l : Lbl A (Heap A) (Std.Fml A)}

private theorem outside (h : Edit w v K T U) (good : T.Good Std.Fml.sem)
    (act : EAct Std.Fml.sem T g l T' g') (fresh : v ∉ l.names) :
    ∃ V f m f', EAct Std.Fml.sem U f m V f' ∧ Edit w v (writers false K T) T' V ∧
      m.new = l.new ∧ Adapt (X := X) w v K T g (.node l) g' f (.node m) f' := by
  cases act with
  | fork a Q act tok =>
    cases act with
    | fork _ _ absent j =>
      exact ⟨_, _, _, _, .fork a Q (.fork a Q (by simp [h.th, absent]) j) tok,
        (h.stay false).thIns a (Q, .running), rfl, .same trivial (fun hit => (Finset.notMem_empty _ hit.1).elim)⟩
  | stop a Q r j run act =>
    obtain ⟨_, same, sat, k, rfl⟩ := act.stop_inv
    rw [run] at same; cases same
    obtain ⟨ch, ok, no⟩ := cleaned (w := w) sat (fun hit => fresh (Finset.mem_union_right _ hit))
    obtain ⟨_, k', next⟩ := ch.join .self k
    obtain ⟨_, j', shape⟩ := next.join .self j
    have run' : U.th.val a = some (Q, .running) := by simp [h.th, run, thread]
    refine ⟨_, _, _, _, .stop a Q _ j' run' (.stop a Q _ run' ok k'), h.stop false run, rfl,
      shape, .self, rfl, names_union ch.bound, Finset.empty_subset _, ?_, fun hit => (Finset.notMem_empty _ hit.1).elim⟩
    intro R here
    rw [runTok_sub (Sub.of_join_right j')] at here
    cases here; exact no
  | gone a Q r j absent sat =>
    obtain ⟨ch, ok, no⟩ := cleaned (w := w) sat (fun hit => fresh (Finset.mem_union_right _ hit))
    refine ⟨_, _, _, _, .gone a Q _ j (by simp [h.th, absent]) ok, h.stay false, rfl,
      .self, .self, rfl, names_union ch.bound, Finset.empty_subset _, ?_, fun hit => (Finset.notMem_empty _ hit.1).elim⟩
    intro R here
    rw [runTok_sub (Sub.of_join_right j)] at here
    cases here; exact no
  | node plain act =>
    cases act with
    | fork | stop => cases plain
    | detach a Q e j empty hit emp =>
      have here : U.th.val a = some (Q, e) := by
        rw [h.th, hit]
        cases e with
        | running => rfl
        | stopped r =>
          change r = SepAlg.emp at emp
          simp [thread, mark, clean, replace, emp, NomSepAlg.supp_emp]
      exact ⟨_, _, _, _, .node (by trivial) (.detach a Q e j empty here emp), (h.stay false).thDel a,
        rfl, .same trivial (fun hit => (Finset.notMem_empty _ hit.1).elim)⟩
    | newlock a Q r prec absent sat j k =>
      have fr : v ∉ supp r := fun hw => fresh (Finset.mem_union_right _ (Finset.mem_union_right _ hw))
      obtain ⟨ch, ok, no⟩ := cleaned (w := w) sat fr
      obtain ⟨_, j', shape⟩ := ch.join .self j
      exact ⟨_, _, _, _, .node (by trivial) (.newlock a Q _ prec (by simp [h.lk, absent]) ok j' k),
        h.deposit false (by dsimp only [Holds]; simp [absent]), rfl, shape, .self, rfl, names_union (names_union ch.bound),
        Finset.empty_subset _, no, fun hit => (Finset.notMem_empty _ hit.1).elim⟩
    | release a cl r held j here sat k add =>
      obtain ⟨ch, ok, no⟩ := cleaned (w := w) sat (fun hit => fresh (Finset.mem_union_right _ hit))
      obtain ⟨_, k', next⟩ := ch.join .self k
      obtain ⟨_, j', shape⟩ := next.join .self j
      refine ⟨_, _, _, _, .node (by trivial) (.release a cl _ held j' (by simp [h.lk, here, lock]) ok k' add),
        h.deposit false (by dsimp only [Holds]; simp [here]), rfl, shape, .self, rfl, names_union ch.bound,
        Finset.empty_subset _, ?_, fun hit => (Finset.notMem_empty _ hit.1).elim⟩
      intro c hit
      rw [(cell_sub_fml (Sub.of_join_right j') hit).1]
      exact no
    | acquire a cl r openCell j here k add =>
      obtain ⟨ch, back⟩ := marked (w := w) (K := K) (i := .lock a) (good.free _ _ _ here)
        (fun hit => fresh (Finset.mem_union_right _ hit))
      obtain ⟨_, add', shape⟩ := Change.self.join ch add
      refine ⟨_, _, _, _, .node (by trivial) (.acquire a cl _ openCell j (by simp [h.lk, here, lock]) k add'),
        (h.stay false).lkIns a (cl.fml, .held), rfl, .self, shape, rfl, names_union ch.bound, back, trivial, ?_⟩
      intro out
      obtain ⟨eq, off⟩ := signal (v := v) (i := .lock a) here rfl out
      rw [eq]
      exact deny_lock j off out.1
    | destroy a Q r j here add =>
      obtain ⟨ch, back⟩ := marked (w := w) (K := K) (i := .lock a) (good.free _ _ _ here)
        (fun hit => fresh (Finset.mem_union_right _ hit))
      obtain ⟨_, add', shape⟩ := Change.self.join ch add
      refine ⟨_, _, _, _, .node (by trivial) (.destroy a Q _ j (by simp [h.lk, here, lock]) add'),
        (h.stay false).lkDel a, rfl, .self, shape, rfl, names_union ch.bound, back, trivial, ?_⟩
      intro out
      obtain ⟨eq, off⟩ := signal (v := v) (i := .lock a) here rfl out
      rw [eq]
      exact deny_lock j off out.1
    | join a Q r j here add =>
      obtain ⟨ch, back⟩ := marked (w := w) (K := K) (i := .ent a) (good.stopped _ _ _ here)
        (fun hit => fresh (Finset.mem_union_right _ hit))
      obtain ⟨_, add', shape⟩ := Change.self.join ch add
      refine ⟨_, _, _, _, .node (by trivial) (.join a Q _ j (by simp [h.th, here, thread]) add'),
        (h.stay false).thDel a, rfl, .self, shape, rfl, names_union ch.bound, back, trivial, ?_⟩
      intro out
      obtain ⟨eq, off⟩ := signal (v := v) (i := .ent a) here rfl out
      rw [eq]
      exact fun h => h Q (hdl_sub (Sub.of_join_right j)) off out.1

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] in
public theorem adapt {σ τ : Cfg A S (Heap A) (Std.Fml A) X} {l}
    (h : Edit w v K σ.toTbl U) (good : σ.toTbl.Good Std.Fml.sem)
    (mv : Move Std.Fml.sem σ g l τ g') (fresh : v ∉ l.names) :
    ∃ V f m f', Move Std.Fml.sem (σ.withTbl U) f m (τ.withTbl V) f' ∧
      Edit w v (writers false K σ.toTbl) τ.toTbl V ∧ Adapt w v K σ.toTbl g l g' f m f' := by
  cases mv with
  | quiet eq => exact ⟨_, _, _, _, .quiet eq, h.stay false, .same trivial (fun hit => hit.2.elim)⟩
  | cont hit j k =>
    exact ⟨_, _, _, _, .cont hit j k, h.stay false, .same trivial (fun has no => no has.1)⟩
  | node act dis =>
    obtain ⟨V, f, m, f', next, edit, eq, spec⟩ := outside (X := X) h good act fresh
    rw [← eq] at dis
    exact ⟨V, f, .node m, f', .node next dis, edit, spec⟩

end SSA.Pool.OfferNI.Proofs
