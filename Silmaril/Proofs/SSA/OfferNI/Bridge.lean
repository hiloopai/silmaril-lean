module

public import Silmaril.Proofs.SSA.OfferNI.Test
public import Silmaril.Proofs.SSA.OfferNI.Edit
import Silmaril.Proofs.SSA.OfferNI.Outside

/-! A named test reads the edited move between two changes of heap values.
The observer can still support everything the original move taught it. -/

@[expose] public section

namespace SSA.Pool.OfferNI.Proofs
open _root_.SSA Nom SepAlg Pool RoundNames RoundNames.Receipt RoundNames.PayloadSwap
open PoolTraces.History
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {X : Type} [Nominal A X]
  {S : ActSig} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S (Heap A)} {E : Env A (Heap A) (Std.Fml A) X}

variable {w v : A} {K : Set (Slot A)} {g g' : Payload A} {U : Table A}
  {σ τ : Cfg A S (Heap A) (Std.Fml A) X} {D B N s u : Finset A}
  {l : MvLbl A (Heap A) (Std.Fml A) X} {a : PoolScripts.Whole S (test A X)}

def Path (M : Machine A S (Heap A)) (w : A) (a : PoolScripts.Whole S (test A X))
    (D : Finset A) (σ : Cfg A S (Heap A) (Std.Fml A) X) (s : Finset A) (g : Payload A) : Prop :=
  ∃ es, Along M Std.Fml.sem (test A X) es a (D, σ, cursor s g) ∧
    ∀ e ∈ es, Sends w ((test A X).part e.src) e.label

structure Checked (M : Machine A S (Heap A)) (w : A) (a : PoolScripts.Whole S (test A X)) : Prop where
  known : Known (test A X) a.1 a.2.1 a.2.2
  reads : ∀ {es y}, Along M Std.Fml.sem (test A X) es a y →
    (∀ e ∈ es, Sends w ((test A X).part e.src) e.label) →
    ∀ e ∈ es, Reads w ((test A X).part e.src) e.label

private theorem extend (chk : Checked M w a) (path : Path M w a D σ s g)
    (fit : Fits Std.Fml.sem σ g) (next : Fits Std.Fml.sem τ g')
    (rd : (test A X).move (cursor s g) B N l false (cursor u g'))
    (act : Move Std.Fml.sem σ g l τ g') (send : Sends w g l) (fresh : Disjoint B D) :
    Path M w a (D ∪ N) τ u g' ∧ Reads w g l := by
  obtain ⟨es, pre, ok⟩ := path
  obtain ⟨z, fit⟩ := fit
  have bound : supp z.1 ⊆ D := heap_known (Known.reach Heap.w1 (reach_iff.mpr ⟨_, pre⟩) chk.known) fit
  have dis : Disjoint B (D ∪ supp z.1) := by rwa [Finset.union_eq_left.mpr bound]
  let e : Event (test A X) := ⟨cursor s g, B, l, false, cursor u g'⟩
  have edge := Along.move e pre (.mk fit ⟨rd, rfl⟩ act next dis)
  rw [Finset.union_eq_left.mpr (bound.trans (Finset.subset_union_left (s₂ := N)))] at edge
  have good : ∀ i ∈ es ++ [e], Sends w ((test A X).part i.src) i.label := by
    intro i hi
    rcases List.mem_append.mp hi with h | h
    · exact ok i h
    · rw [List.mem_singleton.mp h]; exact send
  exact ⟨⟨_, edge, good⟩, chk.reads edge good e (by simp)⟩

private theorem quiet (chk : Checked M w a) (path : Path M w a D σ s g)
    (fit : Fits Std.Fml.sem σ g) (next : Fits Std.Fml.sem σ g')
    (tokens : g'.2 = g.2) (bound : supp g' ⊆ s) : Path M w a D σ s g' := by
  have rd := read (X := X) (l := .quiet) (g := g) (B := ∅) (N := ∅) (s := s)
    (by simp) (Finset.empty_subset _) (by simp) bound (Finset.empty_subset _)
  simpa using (extend chk path fit next rd (.quiet tokens) trivial (Finset.disjoint_empty_left _)).1

theorem bridge (chk : Checked M w a) (path : Path M w a (insert v D) (σ.withTbl U) s g)
    (edit : Edit w v K σ.toTbl U) (sw : w ∈ s) (sv : v ∈ s) (gs : supp g ⊆ s)
    (fit : Fits Std.Fml.sem σ g) (next : Fits Std.Fml.sem τ g')
    (old : Supports (↑D : Set A) σ) (new : Supports (↑(D ∪ N) : Set A) τ)
    (act : Move Std.Fml.sem σ g l τ g') (dis : Disjoint B D) (fr : v ∉ D ∪ N)
    (made : B ⊆ N) (fresh : l.made ⊆ B) (avoid : v ∉ l.names)
    (label : l.names ⊆ s ∪ B ∪ l.given) (frame : supp g' ⊆ s ∪ B ∪ l.given) :
    ¬ Output w K σ.toTbl l ∧ ∃ V, Edit w v (writers false K σ.toTbl) τ.toTbl V ∧
      Path M w a (insert v (D ∪ N)) (τ.withTbl V) (s ∪ B ∪ l.given) g' := by
  obtain ⟨z, h⟩ := fit
  obtain ⟨z', h'⟩ := next
  obtain ⟨V, f, m, f', mv, edit', adapt⟩ := adapt edit h.good act avoid
  have patch := edit.patch h.good (Cfg.supports_iff.mp old).1 (fun hv => fr (Finset.mem_union_left _ hv))
  have patch' := edit'.patch h'.good (Cfg.supports_iff.mp new).1 fr
  obtain ⟨_, hf, _⟩ := patch.fits adapt.before.shape h
  obtain ⟨_, hf', _⟩ := patch'.fits adapt.after.shape h'
  have before := (fits_env_iff adapt.before.shape).mpr ⟨_, hf⟩
  have after := (fits_env_iff adapt.after.shape).mpr ⟨_, hf'⟩
  have first := quiet chk path before ⟨_, hf⟩ adapt.before.shape.2
    (adapt.before.bound.trans (Finset.insert_subset sv gs))
  have keep : s ∪ B ∪ l.given ⊆ s ∪ B ∪ m.given := by
    apply Finset.union_subset Finset.subset_union_left
    exact adapt.given.trans (Finset.insert_subset (by simp [sw]) Finset.subset_union_right)
  have rd := read (g := f) made (adapt.made ▸ fresh) keep
    (adapt.after.bound.trans (Finset.insert_subset (by simp [sv]) frame))
    (adapt.names.trans (Finset.insert_subset (by simp [sv]) label))
  have dis' : Disjoint B (insert v D) := Finset.disjoint_insert_right.mpr
    ⟨fun hv => fr (Finset.mem_union_right _ (made hv)), dis⟩
  obtain ⟨middle, no⟩ := extend chk first ⟨_, hf⟩ ⟨_, hf'⟩ rd mv adapt.send dis'
  rw [Finset.insert_union] at middle
  exact ⟨fun hit => adapt.detect hit no, V, edit',
    quiet chk middle ⟨_, hf'⟩ after adapt.after.shape.2.symm frame⟩

end SSA.Pool.OfferNI.Proofs
