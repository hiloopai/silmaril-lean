module

public import Silmaril.SSA.RoundSides.Observer.Defs

/-! Observer moves in Neel Krishnaswami's SC pool. -/

public section

namespace SSA.Pool.RoundSides.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

universe u

variable {A W F : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} {X : Type u}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {D₀ D B C : Finset A} {m n : Sides A} {sym i : Bool} {sem : F → Set (Part A W F)}
  {σ τ : Cfg A S W F X} {g g' : Part A W F} {M : Machine A S W}
  {E : Env A W F X} [MulAction (FinPerm A) E.Q] {q : E.Q}

variable {N : Finset A} {l : MvLbl A W F X} {q' : E.Q} {acc : Bool}

omit [Infinite A] [Nominal A F] in
private theorem run {a : A} {Q : F} :
    m.holds sym false (runTok W a Q) ↔ m.permits sym false a := by simp [Sides.holds]

omit [Nominal A X] in
private theorem external (named : NamedKeys sem) (fixed : sym = false → FixedKeys sem)
    {T U : Tbl A W F} {l : Lbl A W F} (sep : m.Separate D₀) (tbl : Table sem D₀ m sym T)
    (src : m.holds sym false g) (act : EAct sem T g l U g') (alloc : m.assigned false l)
    (guard : sym = false → SafeStop m T (.node l : MvLbl A W F X)) :
    Table sem D₀ m sym U ∧ m.holds sym false g' := by
  cases act with
  | fork a _ act j =>
    obtain ⟨tab, dst⟩ := action named fixed sep tbl act src alloc trivial
    have born := alloc (Finset.mem_singleton_self a)
    exact ⟨tab, (holds_join j).mpr ⟨dst, run.mpr (fun _ => Finset.disjoint_right.mp sep.entries born)⟩⟩
  | stop a Q p j e act =>
    obtain ⟨hp, hk⟩ := (holds_join j).mp src
    have key := run.mp hk
    refine action named fixed sep tbl act hp alloc ⟨key, ?_⟩
    intro _ inside
    cases sym
    · exact guard rfl a Q p rfl inside e
    · exact (key rfl inside).elim
  | gone _ _ _ j _ _ => exact ⟨tbl, ((holds_join j).mp src).1⟩
  | node plain act =>
    apply action named fixed sep tbl act src alloc
    cases l <;> first | exact trivial | exact plain.elim

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
private theorem receive (h : Separated sem D₀ m sym σ g) {t : A} {x : X} {p p' : Part A W F}
    (e : σ.out.val t = some (x, p)) (j : Join p (σ.tokPart t) p') (k : Join g p' g') :
    Separated sem D₀ m sym ((σ.dropOut t).dropTok t) g' := by
  obtain ⟨ok, hp⟩ := h.threads.result _ _ _ e
  have tok : m.holds sym false (σ.tokPart t) := by
    unfold Cfg.tokPart optTok
    cases σ.tok.val t
    · simp [Sides.holds]
    · exact run.mpr ok
  refine ⟨h.disjoint, h.table, ⟨h.threads.live, ?_⟩,
    (holds_join k).mpr ⟨h.observer, (holds_join j).mpr ⟨hp, tok⟩⟩⟩
  intro a y r eq
  by_cases ha : a = t
  · simp [Cfg.dropOut, Cfg.dropTok, ha] at eq
  · exact h.threads.result _ _ _ (by simpa [Cfg.dropOut, Cfg.dropTok, ha] using eq)

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
private theorem outside (named : NamedKeys sem) (fixed : sym = false → FixedKeys sem)
    (h : Separated sem D₀ m sym σ g) (mv : Move sem σ g l τ g')
    (alloc : l.made ⊆ m.outside) (guard : sym = false → SafeStop m σ.toTbl l) :
    Separated sem D₀ m sym τ g' := by
  cases mv with
  | quiet eq =>
    refine ⟨h.disjoint, h.table, h.threads, ?_⟩
    unfold Sides.holds keys
    rw [eq]
    exact h.observer
  | node act _ =>
    obtain ⟨tab, dst⟩ := external named fixed h.disjoint h.table h.observer act alloc guard
    exact ⟨h.disjoint, tab, ⟨h.threads.live, h.threads.result⟩, dst⟩
  | cont e j k => exact receive h e j k

theorem move (M : Machine A S W) (named : NamedKeys sem) (fixed : sym = false → FixedKeys sem)
    (h : Invariant sem E D₀ sym m (D, σ, q)) {z : Part A W F} (fit : FitsAt sem σ (E.part q) z)
    (act : E.move q B N l acc q') (mv : Move sem σ (E.part q) l τ (E.part q'))
    (dst : Fits sem τ (E.part q')) (fresh : Disjoint B (D ∪ supp z.1))
    (guard : sym = false → SafeStop m σ.toTbl l) :
    Invariant sem E D₀ sym (m.add false l.made ∅) (D ∪ N ∪ supp z.1, τ, q') := by
  have sub := h.known.env.fresh _ _ _ _ _ _ act
  have learn := h.known.env.known _ _ _ _ _ _ act
  have dis : Disjoint l.made D := (fresh.mono_left sub).mono_right Finset.subset_union_left
  refine ⟨Known.move (M := M) h.known (.mk fit act mv dst fresh),
    reserve h.reserved (Finset.subset_union_left.trans Finset.subset_union_left)
      (sub.trans (learn.trans (Finset.subset_union_right.trans Finset.subset_union_left))) (Finset.empty_subset _), ?_⟩
  refine outside named fixed (refresh named h dis (Finset.disjoint_empty_left _)) mv Finset.subset_union_right ?_
  intro mode a Q p eq own hrun
  subst l
  -- Unfold the shared operation so simp does not generate local copies of its equations.
  unfold MvLbl.made
  simpa [Sides.add, Lbl.made] using guard mode _ _ _ rfl own hrun

end SSA.Pool.RoundSides.Proofs
