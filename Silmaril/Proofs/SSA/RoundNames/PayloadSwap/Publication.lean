module

public import Silmaril.SSA.RoundNames.PayloadSwap.Defs
import Silmaril.SSA.RoundNames.Guard.Thms
import Silmaril.SSA.RoundNames.Receipt.Thms
import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeRSeq.Thms
import Silmaril.Proofs.SSA.RoundNames.PayloadSwap.History
import Silmaril.Proofs.SSA.RoundNames.PayloadSwap.Table
import Silmaril.Proofs.SSA.RoundNames.PayloadSwap.Routes

namespace SSA.Pool.RoundNames.PayloadSwap.Proofs
open _root_.SSA Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {w v : A} {Q : Std.Fml A} {p r : Payload A}
  {K : Finset (Slot A)} {T U : Table A} {i : Slot A} {g g' : Payload A}
  {X : Type} {S : ActSig} {σ : Cfg A S (Heap A) (Std.Fml A) X}

open Receipt PoolTraces.History

public theorem access {keys : Set (Slot A)} (fit : Fits Std.Fml.sem σ g)
    (edit : Patch Std.Fml.sem w keys σ.toTbl U) (same : SameLayout g g')
    (hold : Holds σ.toTbl i Q r) (off : i ∉ keys) (read : Readable σ.toTbl g i) (mem : w ∈ supp r) :
    Access Std.Fml.sem w U g' := by
  obtain ⟨_, done, _⟩ := edit.fits same fit.choose_spec
  cases i with
  | lock a =>
    rcases edit.locks a with eq | ⟨_, _, _, _, _, hi, _⟩
    · have route := (path_iff (a := a) edit fit same).mpr read
      exact path_access route ⟨_, done⟩ rfl (eq.trans hold) mem
    · exact (off hi).elim
  | ent a =>
    have direct : Exposed keys w σ.toTbl g := Or.inr ⟨a, Q, r, hold, off, read, mem⟩
    exact Exposed.access (σ := σ.withTbl U) edit same direct ⟨_, done⟩
  | _ => exact hold.elim

variable [∀ k, Nominal A (S.Ret k)] [Nominal A X] {M : Machine A S (Heap A)}
  {E H : Env A (Heap A) (Std.Fml A) X} {x y z : PoolScripts.Whole S E}
  {es fs : List (Event E)} {ts us : List (Turn A S (Std.Fml A) X)}

omit [DecidableEq A] [Infinite A] in
private theorem unique {P : Std.Fml A} (h : Holds T i Q r) (k : Holds T i P p) : Q = P ∧ r = p := by
  cases i with
  | lock _ | ent _ => cases h.symm.trans k; exact ⟨rfl, rfl⟩
  | _ => exact h.elim

public theorem changed_took (path : Logged M Std.Fml.sem E es ts x y)
    (outside : ∀ e ∈ es, w ∉ e.label.given) (hold : Holds x.2.1.toTbl i Q r)
    (mem : w ∈ supp r) (changed : ¬ Holds y.2.1.toTbl i Q r) :
    ∃ t ∈ ts, t.took Std.Fml.sem w := by
  by_contra! none
  exact changed (persists path outside none hold mem)

variable [MulAction (FinPerm A) E.Q] {D d : Finset A} {q : E.Q} {tid : A}
  {c c' : Tree (thrSigF A (Std.Fml A) S).R X} {o : Option (Std.Fml A)} {Sp : Finset A → Set (Payload A)}

public theorem alternative (start : Start E D T tid p o q) (fit : Fits Std.Fml.sem (Cfg.one T tid c p o) (E.part q))
    (path : Logged M Std.Fml.sem E es ts (D, Cfg.one T tid c p o, q) y)
    (all : sources w T ⊆ K) (flex : Flexible w T) (avoid : Finset A) :
    ∃ v ∉ avoid, v ∉ D ∧
      let U := table w v K T
      Logged M Std.Fml.sem E es ts (insert v D, Cfg.one T tid c p o, q) (insert v y.1, y.2) ∧
      Start E (insert v D) U tid p o q ∧ Fits Std.Fml.sem (Cfg.one U tid c p o) (E.part q) ∧
      Patch Std.Fml.sem w K T U ∧ ¬ Stored w U := by
  obtain ⟨v, ha, hd, path'⟩ := fresh_reserve path avoid
  have ok := eligible_fresh (K := K) flex start.tbl hd
  have larger := start.mono (Finset.subset_insert v D)
  have other : Start E (insert v D) (table w v K T) tid p o q :=
    { larger with tbl := supported larger.tbl (Finset.mem_insert_self _ _) }
  obtain ⟨_, whole⟩ := fit
  have edit := patch whole.good ok
  obtain ⟨_, next, _⟩ := edit.fits (g' := E.part q) ⟨rfl, rfl⟩ whole
  exact ⟨v, ha, hd, path', other, ⟨_, next⟩, edit, (clear_iff whole.good ok).mpr all⟩

variable [∀ k, Nominal A (S.Arg k)] [MulAction (FinPerm A) H.Q] {f : E.Q → H.Q}

public theorem alternate_took {keys : Set (Slot A)} (pers : ∀ a, M.PersAct a) (invent : M.NoInvent)
    (ord : LeR M Std.Fml.sem Sp d c c' p) (more : d ⊆ D) (mem : w ∈ D)
    (start : Start E D T tid p o q) (fit : Fits Std.Fml.sem (Cfg.one T tid c p o) (E.part q))
    (stop : StopOk Std.Fml.sem Sp o) (apart : Apart w (Cfg.one T tid c' p o))
    (path : Logged M Std.Fml.sem E es ts (D, Cfg.one T tid c p o, q) y)
    (hold : Holds y.2.1.toTbl i Q r) (off : i ∉ keys) (read : Readable y.2.1.toTbl (E.part y.2.2) i)
    (hit : w ∈ supp r) (edit : Patch Std.Fml.sem w keys T U) (clear : ¬ Stored w U)
    (second : Start H D U tid p o (f q)) (frame : SameLayout (E.part q) (H.part (f q)))
    (outside : ∀ e ∈ es, Outside Std.Fml.sem w keys S H f e) :
    ∃ t ∈ ts, t.took Std.Fml.sem w := by
  by_contra! none
  have tree := ord.valid.sup.mono (Finset.coe_subset.mpr more)
  have safe := ord.valid.runs E D q tid T o more start stop fit
  obtain ⟨V, word, run, rel, shape, _, clean⟩ :=
    Logged.replay pers path edit frame (start.known tree) (second.known tree) fit
      (fun u hu => (safe u.1 u.2.1 u.2.2 hu).nofault) outside none
  have endFit := fits_reach (reach_iff.mpr ⟨_, path.along⟩) fit
  have take := access endFit rel shape hold off read hit
  obtain ⟨_, init, _⟩ := edit.fits frame fit.choose_spec
  rcases leR_access Heap.w1 pers invent ord more second stop ⟨_, init⟩ apart mem run take with
    stored | ⟨e, used, sent⟩
  · exact clear stored
  · exact clean e used sent

public theorem publication_took (pers : ∀ a, M.PersAct a) (invent : M.NoInvent)
    (ord : LeR M Std.Fml.sem Sp d c c' p) (more : d ⊆ D) (mem : w ∈ D)
    (start : Start E D T tid p o q) (fit : Fits Std.Fml.sem (Cfg.one T tid c p o) (E.part q))
    (stop : StopOk Std.Fml.sem Sp o) (apart : Apart w (Cfg.one T tid c' p o)) (flex : Flexible w T)
    (first : Logged M Std.Fml.sem E es ts (D, Cfg.one T tid c p o, q) y)
    (last : Logged M Std.Fml.sem E fs us y z)
    (outside : ∀ e ∈ es ++ fs, w ∉ e.label.given ∧ w ∉ deposited e.label)
    (gap : ¬ Holds y.2.1.toTbl i Q r) (hold : Holds z.2.1.toTbl i Q r)
    (read : Readable z.2.1.toTbl (E.part z.2.2) i) (hit : w ∈ supp r) :
    ∃ t ∈ ts ++ us, t.took Std.Fml.sem w := by
  have path := first.trans last
  by_cases cached : i ∈ sources w T
  · by_contra! none
    obtain ⟨P, s, initial, hw⟩ := mem_sources.mp cached
    have final := persists path (fun e he => (outside e he).1) none initial hw
    obtain ⟨rfl, rfl⟩ := unique final hold
    exact gap (persists first (fun e he => (outside e (List.mem_append_left _ he)).1)
      (fun t ht => none t (List.mem_append_left _ ht)) initial hw)
  · obtain ⟨v, _, _, lifted, second, _, edit, clear⟩ :=
      alternative start fit path (Finset.Subset.refl _) flex ∅
    have sub := Finset.subset_insert v D
    exact alternate_took (f := id) pers invent ord (more.trans sub) (sub mem) (start.mono sub) fit
      stop apart lifted hold cached read hit edit clear second ⟨rfl, rfl⟩
      (fun e he => Outside.keep (outside e he).1 (outside e he).2)

end SSA.Pool.RoundNames.PayloadSwap.Proofs
