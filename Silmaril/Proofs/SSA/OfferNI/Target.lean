module

public import Silmaril.Proofs.SSA.OfferNI.Boundary
import Silmaril.SSA.RoundNames.Observation.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolFrameRun.Thms

namespace SSA.Pool.OfferNI.Proofs
open _root_.SSA Nom SepAlg Pool RoundNames RoundNames.Receipt RoundNames.PayloadSwap
open PoolTraces.History
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {X : Type} [Nominal A X]
  {S : ActSig} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S (Heap A)} {E : Env A (Heap A) (Std.Fml A) X}

variable {w : A} {T U : Table A} {g g' : Payload A} {m : Lbl A (Heap A) (Std.Fml A)}
  {l : MvLbl A (Heap A) (Std.Fml A) X} {σ τ : Cfg A S (Heap A) (Std.Fml A) X}

private theorem updated (old : Clear w T) (act : TAct Std.Fml.sem T g m U g')
    (lock : ∀ a r cl, m = .release a r → g.2.2.1.val a = some cl → Safe w cl.fml r)
    (stop : ∀ a r Q, m = .stop a r → T.th.val a = some (Q, .running) → Safe w Q r)
    (fresh : ∀ a Q r, m = .newlock a Q r → Safe w Q r) : Clear w U := by
  intro i R v h
  by_cases prev : Holds T i R v
  · exact old i R v prev
  cases act with
  | release a cl r _ j _ _ _ _ =>
    obtain ⟨c, hit, _⟩ := cell_sub (Sub.of_join_right j)
    have good := lock a r c rfl hit
    rw [(cell_sub_fml (Sub.of_join_right j) hit).1] at good
    cases i <;> dsimp only [Holds] at h prev <;> simp_all [Tbl.lkIns, FMap.insert]; grind
  | stop a Q r run _ _ =>
    have good := stop a r Q rfl run
    cases i <;> dsimp only [Holds] at h prev <;> simp_all [Tbl.thIns, FMap.insert]; grind
  | newlock a Q r _ _ _ _ _ =>
    have good := fresh a Q r rfl
    cases i <;> dsimp only [Holds] at h prev <;> simp_all [Tbl.lkIns, FMap.insert]; grind
  | _ =>
    cases i <;>
      dsimp only [Holds] at h prev <;>
      simp only [Tbl.thIns, Tbl.lkIns, Tbl.thDel, Tbl.lkDel, FMap.insert, FMap.erase] at h prev <;> grind

private theorem take_clean (old : Clear w T) (act : TAct Std.Fml.sem T g m U g')
    (off : w ∉ supp g) : w ∉ m.given := by
  cases act with
  | join a Q r j hit _ =>
    rw [part_W1 Heap.w1 _ _ _ j, supp_hdl] at off
    exact old (.ent a) Q r hit (by simp_all)
  | acquire a cl r _ j hit _ _ | destroy a _ r j hit _ =>
    rw [part_W1 Heap.w1 _ _ _ j, supp_cell] at off
    exact old (.lock a) _ r hit (by simp_all [LCell.full])
  | _ => exact Finset.notMem_empty _

private theorem bound_step (hm : ∀ a, M.PersAct a) (hi : M.NoInvent)
    {D B N : Finset A} {t} (known : Supports (↑D : Set A) σ)
    (safe : ¬ LFault M Std.Fml.sem D σ) (fresh : Disjoint B D)
    (act : Step M Std.Fml.sem σ g t B N τ) (mem : w ∈ D)
    (apart : Apart w σ) (clear : Clear w σ.toTbl) : Apart w τ ∧ Clear w τ.toTbl := by
  obtain ⟨s, avoid, bound⟩ := apart
  have receive {c p} (hit : σ.pool.val t = some (c, p)) : w ∉ supp p :=
    fun h => avoid ((Cfg.supports_thr bound hit).2.2 h)
  have step : ∃ l, BStep M Std.Fml.sem (own σ) t B N l (own τ) ∧
      Exchange Std.Fml.sem σ.toTbl l τ.toTbl ∧ w ∉ l.given := by
    cases act with
    | @base k v κ p e z _ b u r hit _ j run split =>
      have nf := not_thrFault_step (fun hf => safe ⟨_, _, _, hit, hf⟩)
      have arg := Tree.supports_node_arg (S := thrSigF A (Std.Fml A) S) (k := .inl k)
        (Cfg.supports_thr known hit).2.1
      have learnt : supp (𝔸 := A) b ∪ supp r ⊆ supp z.1 ∪ supp (b, u) := by
        rw [supp_prod, Heap.w1 _ _ _ split]
        exact (Finset.union_subset_union (Finset.Subset.refl _) Finset.subset_union_left).trans
          Finset.subset_union_right
      exact ⟨.quiet, .base hit nf j.1 run split (fresh.mono_right (supports_iff_supp.mp arg)) learnt,
        .quiet, Finset.notMem_empty _⟩
    | fork hit prec ok j ids outs h _ _ =>
      exact ⟨_, .fork hit prec ok j ids outs h, .node h, Finset.notMem_empty _⟩
    | stop hit tok th ok =>
      exact ⟨_, .stop hit tok ok, .node (.stop _ _ _ th ok (join_emp _)), Finset.notMem_empty _⟩
    | stopRest hit tok ok th sep => exact ⟨_, .stopRest hit tok ok sep, .gone th, Finset.notMem_empty _⟩
    | ret hit => exact ⟨_, .ret hit, .quiet, Finset.notMem_empty _⟩
    | join hit h => exact ⟨_, .node hit .join h, .node h, take_clean clear h (receive hit)⟩
    | acquire hit h => exact ⟨_, .node hit .acquire h, .node h, take_clean clear h (receive hit)⟩
    | destroy hit h => exact ⟨_, .node hit .destroy h, .node h, take_clean clear h (receive hit)⟩
    | detach hit h => exact ⟨_, .node hit .detach h, .node h, Finset.notMem_empty _⟩
    | release hit h => exact ⟨_, .node hit .release h, .node h, Finset.notMem_empty _⟩
    | newlock hit h => exact ⟨_, .node hit .newlock h, .node h, Finset.notMem_empty _⟩
  obtain ⟨l, localStep, ex, take⟩ := step
  have off : w ∉ s ∪ B ∪ l.given := by
    simp only [Finset.mem_union, not_or]
    exact ⟨⟨avoid, fun made => Finset.disjoint_left.mp fresh made mem⟩, take⟩
  obtain ⟨state, label⟩ := BStep.supports Heap.w1 hm hi localStep bound
  refine ⟨⟨_, off, state⟩, ?_⟩
  have put : w ∉ deposited l := fun h => off (MvLbl.supports_iff.mp label (deposited_subset l h))
  generalize σ.toTbl = T at ex clear
  generalize τ.toTbl = U at ex ⊢
  cases ex with
  | quiet | gone => exact clear
  | node act =>
    apply updated clear act
    · rintro _ _ _ rfl _ _; exact put
    · rintro _ _ _ rfl _ _; exact put
    · rintro _ _ _ rfl _; exact put

private theorem reads_node (old : Clear w T) (act : TAct Std.Fml.sem T g m U g') :
    Reads (X := X) w g (.node m) := by
  cases act with
  | join a Q r j hit _ =>
    intro R here
    rw [hdl_sub (Sub.of_join_right j)] at here
    cases here
    exact old (.ent a) Q r hit
  | acquire a cl r _ j hit _ _ | destroy a _ r j hit _ =>
    intro c here
    rw [(cell_sub_fml (Sub.of_join_right j) here).1]
    exact old (.lock a) _ r hit
  | _ => trivial

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] in
private theorem public_move (old : Clear w T) (act : EAct Std.Fml.sem T g m U g')
    (send : Sends (X := X) w g (.node m)) : Clear w U ∧ Reads (X := X) w g (.node m) := by
  cases act with
  | fork a Q act _ => exact ⟨updated old act (by simp) (by simp) (by simp), trivial⟩
  | stop a Q r j run act =>
    refine ⟨updated old act (by simp) ?_ (by simp), trivial⟩
    intro b u R eq here
    cases eq
    rw [run] at here
    cases here
    exact send Q (runTok_sub (Sub.of_join_right j))
  | gone => exact ⟨old, trivial⟩
  | node plain act =>
    refine ⟨updated old act ?_ ?_ ?_, reads_node old act⟩
    · rintro _ _ cl rfl; exact send cl
    · rintro _ _ _ rfl; cases plain
    · rintro _ _ _ rfl; exact send

public theorem target [MulAction (FinPerm A) E.Q] (hm : ∀ a, M.PersAct a) (hi : M.NoInvent)
    {x y : PoolScripts.Whole S E} {es : List (Event E)} (path : Along M Std.Fml.sem E es x y)
    (known : Known E x.1 x.2.1 x.2.2) (mem : w ∈ x.1)
    (safe : ∀ y, (sys M Std.Fml.sem E).Reach x y → ¬ LFault M Std.Fml.sem y.1 y.2.1)
    (apart : Apart w x.2.1) (clear : Clear w x.2.1.toTbl)
    (sends : ∀ e ∈ es, Sends w (E.part e.src) e.label) :
    Apart w y.2.1 ∧ Clear w y.2.1.toTbl ∧ ∀ e ∈ es, Reads w (E.part e.src) e.label := by
  induction path with
  | refl => exact ⟨apart, clear, by simp⟩
  | step pre edge ih =>
    obtain ⟨side, tbl, reads⟩ := ih known mem safe apart clear sends
    have r := reach_iff.mpr ⟨_, pre⟩
    cases edge with
    | mk _ act dis =>
      obtain ⟨a, b⟩ := bound_step hm hi (Known.reach Heap.w1 r known).pool (safe _ r)
        (dis.mono_right Finset.subset_union_left) act (reach_names r mem) side tbl
      exact ⟨a, b, reads⟩
  | move e pre mv ih =>
    obtain ⟨side, tbl, reads⟩ := ih known mem safe apart clear (fun e h => sends e (List.mem_append_left _ h))
    have put := sends e (by simp)
    cases mv with
    | @mk D σ τ q q' B N l z _ info mv _ _ =>
      rw [info.2] at put
      obtain ⟨s, avoid, bound⟩ := side
      have ht : Clear w τ.toTbl ∧ Reads w (E.part q) l := by
        generalize E.part q = g at put mv ⊢
        generalize E.part q' = g' at mv
        cases mv with
        | quiet => exact ⟨tbl, trivial⟩
        | cont hit _ _ => exact ⟨tbl, apart_out ⟨s, avoid, bound⟩ hit⟩
        | node act _ => exact public_move tbl act put
      refine ⟨⟨_, avoid, own_move bound mv⟩, ht.1, fun a ha => ?_⟩
      rcases List.mem_append.mp ha with early | last
      · exact reads a early
      · rw [List.mem_singleton.mp last, info.2]; exact ht.2

end SSA.Pool.OfferNI.Proofs
