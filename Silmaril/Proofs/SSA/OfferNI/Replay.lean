module

public import Silmaril.Proofs.SSA.OfferNI.Bridge
import Silmaril.Proofs.SSA.OfferNI.Private
import Silmaril.Proofs.SSA.OfferNI.Target

/-! Replay one finite interleaving with a stand-in reserved for the test. -/

namespace SSA.Pool.OfferNI.Proofs
open _root_.SSA Nom SepAlg Pool RoundNames RoundNames.Receipt RoundNames.PayloadSwap
open PoolTraces.History
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {X : Type} [Nominal A X]
  {S : ActSig} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S (Heap A)} {E : Env A (Heap A) (Std.Fml A) X}

variable {w v : A} {K : Set (Slot A)} {U : Table A}
  {x y : PoolScripts.Whole S E} {es : List (Event E)} {vs : List (Visit A S X)}

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
public theorem forget (path : Trail M E es vs x y K) :
    Logged M Std.Fml.sem E es (vs.map Visit.turn) x y := by
  induction path with
  | refl => exact .refl _
  | step _ h act dis ih => simpa using Logged.step ih h act dis
  | move e _ mv ih => exact .move e ih mv

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
public theorem record {ts} (path : Logged M Std.Fml.sem E es ts x y) :
    ∃ vs K, Trail M E es vs x y K ∧ vs.map Visit.turn = ts := by
  induction path with
  | refl => exact ⟨[], ∅, .refl _, rfl⟩
  | step _ h act dis ih =>
    obtain ⟨vs, K, prior, eq⟩ := ih
    exact ⟨_, _, .step prior h act dis, by simp [eq]⟩
  | move e _ mv ih =>
    obtain ⟨vs, K, prior, eq⟩ := ih
    exact ⟨vs, _, .move e prior mv, eq⟩

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
private theorem fit_last (path : Trail M E es vs x y K) (fit : Fits Std.Fml.sem x.2.1 (E.part x.2.2)) :
    Fits Std.Fml.sem y.2.1 (E.part y.2.2) := by
  cases path with
  | refl => exact fit
  | step _ h act _ => exact act.fits ⟨_, h⟩
  | move _ _ mv => cases mv with | mk _ _ _ after _ => exact after

variable [MulAction (FinPerm A) E.Q] {a : PoolScripts.Whole S (test A X)}

private theorem replay (pers : ∀ a, M.PersAct a) (path : Trail M E es vs x y K)
    (known : Known E x.1 x.2.1 x.2.2) (mem : w ∈ x.1) (fr : v ∉ y.1)
    (safe : ∀ u, (sys M Std.Fml.sem E).Reach x u → ¬ LFault M Std.Fml.sem u.1 u.2.1)
    (chk : Checked M w a) (init : Edit w v ∅ x.2.1.toTbl U)
    (run : Path M w a (insert v x.1) (x.2.1.withTbl U) (insert v x.1) (E.part x.2.2))
    (miss : ∀ s ∈ vs, ¬ s.input w) :
    ∃ V s, insert v x.1 ⊆ s ∧ Supports (↑s : Set A) y.2.2 ∧ Edit w v K y.2.1.toTbl V ∧
      Path M w a (insert v y.1) (y.2.1.withTbl V) s (E.part y.2.2) := by
  induction path with
  | refl =>
    exact ⟨U, _, Finset.Subset.refl _, known.state.mono (by simp), init, run⟩
  | @step es vs x D σ q t B N τ z K pre fit act dis ih =>
    have fr' : v ∉ D := fun h => fr (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    obtain ⟨V, s, sub, qbound, edit, word, path, sends⟩ := ih known mem fr' safe init run
      (fun e h => miss e (List.mem_append_left _ h))
    have r := reach_iff.mpr ⟨_, (forget pre).along⟩
    have k := Known.reach Heap.w1 r known
    have k' := Known.reach Heap.w1 (reach_iff.mpr ⟨_, path⟩) chk.known
    have patch := edit.patch fit.good (Cfg.supports_iff.mp k.pool).1 fr'
    obtain ⟨z', fit', shape⟩ := patch.fits ⟨rfl, rfl⟩ fit
    have old : supp z.1 ⊆ D := heap_known k fit
    have now : supp z'.1 ⊆ insert v D := heap_known k' fit'
    have inc : D ⊆ insert v D := Finset.subset_insert _ _
    have dis' : Disjoint B (insert v D) := Finset.disjoint_insert_right.mpr
      ⟨fun hv => fr (Finset.mem_union_left _ (Finset.mem_union_right _ (act.made_subset hv))),
        dis.mono_right Finset.subset_union_left⟩
    obtain ⟨V', N', next, eq, edit'⟩ := turn pers edit fit fit' shape
      (k.pool.mono (Finset.coe_subset.mpr inc)) (old.trans inc) now (fun h => safe _ r (h.mono inc))
      act dis' (miss _ (by simp))
    have free : Disjoint B (insert v D ∪ supp z'.1) := by rwa [Finset.union_eq_left.mpr now]
    have edge := Along.step path (.mk fit' next free)
    have total : insert v D ∪ N' ∪ supp z'.1 = insert v (D ∪ N ∪ supp z.1) := by
      rw [Finset.union_eq_left.mpr (now.trans Finset.subset_union_left), eq,
        Finset.union_eq_left.mpr (old.trans Finset.subset_union_left), Finset.insert_union]
    erw [total] at edge
    exact ⟨V', s, sub, qbound, edit', _, edge, sends⟩
  | move e pre mv ih =>
    have r := reach_iff.mpr ⟨_, (forget pre).along⟩
    have k := Known.reach Heap.w1 r known
    have k' := Known.reach Heap.w1 (reach_iff.mpr ⟨_, (forget (.move e pre mv)).along⟩) known
    cases mv with
    | @mk D σ τ q q' B N l z fit info act next dis =>
      have drop : D ∪ N ∪ supp z.1 = D ∪ N :=
        Finset.union_eq_left.mpr ((heap_known k fit).trans Finset.subset_union_left)
      rw [drop] at k' fr ⊢
      have fr' : v ∉ D := fun hv => fr (Finset.mem_union_left _ hv)
      obtain ⟨V, s, sub, qbound, edit, path⟩ := ih known mem fr' safe init run miss
      have made := known.env.known _ _ _ _ _ _ info.1
      have fresh := known.env.fresh _ _ _ _ _ _ info.1
      have vis := (Finset.subset_insert _ _).trans sub
      obtain ⟨qbound', label⟩ := known.env.made _ _ _ _ _ _ _ vis qbound info.1
      have larger : s ⊆ s ∪ B ∪ l.given := Finset.subset_union_left.trans Finset.subset_union_left
      have avoid : v ∉ l.names := by
        have names := (k.env.made _ _ _ _ _ _ _ (Finset.Subset.refl _) k.state info.1).2
        intro hv
        rcases Finset.mem_union.mp (MvLbl.supports_iff.mp names hv) with h | h
        · exact fr (Finset.union_subset_union_right made h)
        · exact fr' (act.given_subset k.pool h)
      obtain ⟨_, V', edit', path'⟩ := bridge chk path edit (vis mem) (sub (by simp))
        (known.env.supp_part vis qbound) ⟨_, fit⟩ next k.pool k'.pool act
        (dis.mono_right Finset.subset_union_left) fr made fresh avoid (MvLbl.supports_iff.mp label)
        (known.env.supp_part (vis.trans larger) qbound')
      exact ⟨V', _, sub.trans larger, qbound', edit', path'⟩

/-- At this cut the pool can be tested with a fresh name and a cleared
external table. The actual frame has been restored. -/
@[expose] public def Front (M : Machine A S (Heap A)) (w : A) (K : Set (Slot A))
    (σ : Cfg A S (Heap A) (Std.Fml A) X) (g : Payload A) : Prop :=
  ∃ (D s : Finset A) (v : A) (U : Table A) (a : PoolScripts.Whole S (test A X)),
    v ∉ D ∧ w ∈ s ∧ v ∈ s ∧ supp g ⊆ s ∧ supp g ⊆ D ∧ Supports (↑D : Set A) σ ∧
    Fits Std.Fml.sem σ g ∧ Checked M w a ∧ Edit w v K σ.toTbl U ∧
    Path M w a (insert v D) (σ.withTbl U) s g

variable {D d : Finset A} {t : A} {T : Table A} {p : Payload A} {o : Option (Std.Fml A)} {q : E.Q}
  {Sp : Finset A → Set (Payload A)} {c b : Tree (thrSigF A (Std.Fml A) S).R X}

public theorem front (pers : ∀ a, M.PersAct a) (invent : M.NoInvent)
    (ord : LeR M Std.Fml.sem Sp d c b p) (more : d ⊆ D) (mem : w ∈ D)
    (start : Start E D T t p o q) (fit : Fits Std.Fml.sem (Cfg.one T t c p o) (E.part q))
    (stop : StopOk Std.Fml.sem Sp o) (apart : Apart w (Cfg.one T t b p o))
    (path : Trail M E es vs (D, Cfg.one T t c p o, q) y K) (miss : ∀ s ∈ vs, ¬ s.input w) :
    Front M w K y.2.1 (E.part y.2.2) := by
  have known := start.known (ord.valid.sup.mono (Finset.coe_subset.mpr more))
  have sound := ord.valid.runs E D q t T o more start stop fit
  have r := reach_iff.mpr ⟨_, (forget path).along⟩
  have k := Known.reach Heap.w1 r known
  obtain ⟨v, fr⟩ := Finset.exists_notMem y.1
  have fr' : v ∉ D := fun h => fr (reach_names r h)
  obtain ⟨z, whole⟩ := fit
  obtain ⟨U, edit, clear, tbl⟩ := initial (w := w) whole.good start.tbl fr'
  obtain ⟨_, second, _⟩ := (edit.patch whole.good start.tbl fr').fits ⟨rfl, rfl⟩ whole
  let L := insert v D
  let H := test A X
  let u := cursor (X := X) L (E.part q)
  have inc : D ⊆ L := Finset.subset_insert _ _
  have large := more.trans inc
  have hstart : Start H L U t p o u := ⟨named L, inc start.id, tbl, start.part.trans inc,
    fun Q h => (start.tok Q h).trans inc, supported_cursor ((start.env.supp_part (by rfl) start.state).trans inc)⟩
  have hfit : Fits Std.Fml.sem (Cfg.one U t c p o) (H.part u) := ⟨_, second⟩
  let a : PoolScripts.Whole S H := (L, Cfg.one U t c p o, u)
  have check : Checked M w a := by
    refine ⟨hstart.known (ord.valid.sup.mono (Finset.coe_subset.mpr large)), ?_⟩
    intro word y pre sends
    have obs := (shows_iff.mp ord.shows H L u t U o large hstart stop hfit).1
    obtain ⟨_, _, matchRun⟩ := obs.covers word y.1 y.2.1 y.2.2 pre
    have k' := hstart.known (ord.valid'.sup.mono (Finset.coe_subset.mpr large))
    have safe := ord.valid'.runs H L u t U o large hstart stop (fits_one_iff.mp hfit)
    exact (target pers invent matchRun k' (inc mem) (fun z h => (safe z.1 z.2.1 z.2.2 h).nofault)
      apart clear sends).2.2
  obtain ⟨V, s, sub, qbound, rel, run⟩ := replay pers path known mem fr
    (fun z h => (sound z.1 z.2.1 z.2.2 h).nofault) check edit ⟨[], .refl _, by simp⟩ miss
  exact ⟨y.1, s, v, V, a, fr, sub (inc mem), sub (by simp), start.env.supp_part (inc.trans sub) qbound,
    k.env.supp_part (by rfl) k.state, k.pool, fit_last path ⟨_, whole⟩, check, rel, run⟩

end SSA.Pool.OfferNI.Proofs
