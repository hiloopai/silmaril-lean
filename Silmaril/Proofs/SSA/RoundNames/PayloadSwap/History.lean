module

public import Silmaril.SSA.RoundNames.PayloadSwap.Defs
import Silmaril.Proofs.SSA.RoundNames.PayloadSwap.Table

namespace SSA.Pool.RoundNames.PayloadSwap.Proofs
open _root_.SSA Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {w v : A} {Q : Std.Fml A} {p r : Payload A}
  {T U : Table A} {i : Slot A} {g g' : Payload A}

omit [Infinite A] in
private theorem thIns {a : A} {entry} (hold : Holds T i Q r) (other : T.th.val a ≠ some (Q, .stopped r)) :
    Holds (T.thIns a entry) i Q r := by
  cases i with
  | ent b =>
    have ne : b ≠ a := by rintro rfl; exact other hold
    simpa [Holds, Tbl.thIns, ne] using hold
  | _ => exact hold

private theorem action {l} (act : TAct Std.Fml.sem T g l U g') (off : w ∉ l.given)
    (hold : Holds T i Q r) (mem : w ∈ supp r) : Holds U i Q r := by
  have delTh (a : A) (other : T.th.val a ≠ some (Q, .stopped r)) : Holds (T.thDel a) i Q r := by
    cases i with
    | ent b =>
      have ne : b ≠ a := by rintro rfl; exact other hold
      simpa [Holds, Tbl.thDel, ne] using hold
    | _ => exact hold
  have lock (a : A) (other : T.lk.val a ≠ some (Q, .free r)) :
      (∀ e, Holds (T.lkIns a e) i Q r) ∧ Holds (T.lkDel a) i Q r := by
    cases i with
    | lock b =>
      have ne : b ≠ a := by rintro rfl; exact other hold
      exact ⟨fun _ => by simpa [Holds, Tbl.lkIns, ne] using hold, by simpa [Holds, Tbl.lkDel, ne] using hold⟩
    | _ => exact ⟨fun _ => hold, hold⟩
  cases act with
  | fork a _ absent _ => exact thIns hold (by simp [absent])
  | stop a _ _ run _ _ => exact thIns hold (by simp [run])
  | join a _ _ _ hit _ =>
    apply delTh
    intro eq
    cases hit.symm.trans eq
    exact off mem
  | detach a _ _ _ _ hit empty =>
    apply delTh
    intro eq
    cases hit.symm.trans eq
    change r = emp at empty
    simp [empty, NomSepAlg.supp_emp] at mem
  | newlock a _ _ _ absent _ _ _ => exact (lock a (by simp [absent])).1 _
  | release a _ _ _ _ held _ _ _ => exact (lock a (by simp [held])).1 _
  | acquire a cl s _ _ hit _ _ =>
    apply (lock a ?_).1
    intro eq
    have payload : s = r := congrArg (fun e => e.2.part) (Option.some.inj (hit.symm.trans eq))
    exact off (show w ∈ supp _ from payload.symm ▸ mem)
  | destroy a _ _ _ hit _ =>
    apply (lock a ?_).2
    intro eq
    cases hit.symm.trans eq
    exact off mem

open Receipt PoolTraces.History
variable {X : Type} {S : ActSig} {σ τ : Cfg A S (Heap A) (Std.Fml A) X}
  {B N : Finset A} {t : A}

private theorem move [Nominal A X] {l} (mv : Move Std.Fml.sem σ g l τ g') (off : w ∉ l.given)
    (hold : Holds σ.toTbl i Q r) (mem : w ∈ supp r) : Holds τ.toTbl i Q r := by
  cases mv with
  | node act _ =>
    cases act with
    | gone => exact hold
    | node _ act | fork _ _ act _ | stop _ _ _ _ _ act => exact action act off hold mem
  | _ => exact hold

private theorem plain {c c' l}
    (hit : σ.pool.val t = some (c, g)) (node : NodeOf c l B N c')
    (act : TAct Std.Fml.sem σ.toTbl g l U g')
    (miss : ¬ (Turn.mk σ t B N ((σ.withTbl U).setThr t c' g')).took Std.Fml.sem w)
    (hold : Holds σ.toTbl i Q r) (mem : w ∈ supp r) : Holds U i Q r :=
  action act (fun hw => miss ⟨_, _, _, _, _, _, hit, node, act, rfl, hw⟩) hold mem

variable [∀ k, Nominal A (S.Ret k)] {M : Machine A S (Heap A)}

private theorem step (st : Step M Std.Fml.sem σ g t B N τ)
    (miss : ¬ (Turn.mk σ t B N τ).took Std.Fml.sem w)
    (hold : Holds σ.toTbl i Q r) (mem : w ∈ supp r) : Holds τ.toTbl i Q r := by
  cases st with
  | base | ret | stopRest => exact hold
  | fork _ _ _ _ _ _ act _ _ => exact action act (by simp [Lbl.given]) hold mem
  | stop _ _ run _ => exact thIns hold (by simp [run])
  | join hit act => exact plain hit .join act miss hold mem
  | detach hit act => exact plain hit .detach act miss hold mem
  | newlock hit act => exact plain hit .newlock act miss hold mem
  | acquire hit act => exact plain hit .acquire act miss hold mem
  | release hit act => exact plain hit .release act miss hold mem
  | destroy hit act => exact plain hit .destroy act miss hold mem

variable {E : Env A (Heap A) (Std.Fml A) X} {x y : PoolScripts.Whole S E}
  {es : List (Event E)} {ts : List (Turn A S (Std.Fml A) X)}

public theorem persists [Nominal A X] (path : Logged M Std.Fml.sem E es ts x y)
    (outside : ∀ e ∈ es, w ∉ e.label.given) (none : ∀ t ∈ ts, ¬ t.took Std.Fml.sem w)
    (hold : Holds x.2.1.toTbl i Q r) (mem : w ∈ supp r) : Holds y.2.1.toTbl i Q r := by
  induction path with
  | refl => exact hold
  | step _ _ st _ ih =>
    exact step st (none _ (by simp)) (ih outside (fun t ht => none t (List.mem_append_left _ ht)) hold) mem
  | move e _ mv ih =>
    have prev := ih (fun e he => outside e (List.mem_append_left _ he)) none hold
    have off := outside e (by simp)
    cases mv with
    | mk _ info mv _ _ =>
      rw [info.2] at off
      exact move mv off prev mem

public theorem sources_mono [Nominal A X] (path : Logged M Std.Fml.sem E es ts x y)
    (outside : ∀ e ∈ es, w ∉ e.label.given) (none : ∀ t ∈ ts, ¬ t.took Std.Fml.sem w) :
    sources w x.2.1.toTbl ⊆ sources w y.2.1.toTbl := by
  intro i hi
  obtain ⟨Q, r, hold, mem⟩ := mem_sources.mp hi
  exact mem_sources.mpr ⟨Q, r, persists path outside none hold mem, mem⟩

public theorem reserve (path : Logged M Std.Fml.sem E es ts x y)
    (outer : ∀ e ∈ es, v ∉ e.made) (inner : ∀ t ∈ ts, v ∉ t.made) :
    Logged M Std.Fml.sem E es ts (insert v x.1, x.2) (insert v y.1, y.2) := by
  induction path with
  | refl => exact .refl _
  | @step es ts x D σ q t B N τ z _ fit act dis ih =>
    have before := ih outer (fun t ht => inner t (List.mem_append_left _ ht))
    have fresh : v ∉ B := inner ⟨σ, t, B, N, τ⟩ (by simp)
    have fr : Disjoint B (insert v D ∪ supp z.1) := by
      rw [Finset.insert_union, Finset.disjoint_insert_right]; exact ⟨fresh, dis⟩
    simpa only [Finset.insert_union] using Logged.step before fit act fr
  | move e _ mv ih =>
    have before := ih (fun e he => outer e (List.mem_append_left _ he)) inner
    have fresh := outer e (by simp)
    cases mv with
    | @mk D σ τ q q' B N l z fit info step after dis =>
      rw [info.2] at fresh
      have fr : Disjoint B (insert v D ∪ supp z.1) := by
        rw [Finset.insert_union, Finset.disjoint_insert_right]; exact ⟨fresh, dis⟩
      simpa only [Finset.insert_union] using Logged.move e before (.mk fit info step after fr)

public theorem fresh_reserve (path : Logged M Std.Fml.sem E es ts x y) (avoid : Finset A) :
    ∃ v ∉ avoid, v ∉ x.1 ∧ Logged M Std.Fml.sem E es ts (insert v x.1, x.2) (insert v y.1, y.2) := by
  classical
  let made := (es.toFinset.biUnion Event.made) ∪ (ts.toFinset.biUnion Turn.made)
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset (avoid ∪ x.1 ∪ made)
  simp only [Finset.mem_union, not_or, made] at hv
  refine ⟨v, hv.1.1, hv.1.2, reserve path ?_ ?_⟩
  · exact fun e he h => hv.2.1 (Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr he, h⟩)
  · exact fun t ht h => hv.2.2 (Finset.mem_biUnion.mpr ⟨t, List.mem_toFinset.mpr ht, h⟩)

end SSA.Pool.RoundNames.PayloadSwap.Proofs
