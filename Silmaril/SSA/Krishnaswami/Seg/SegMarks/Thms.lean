module

public import Silmaril.SSA.Krishnaswami.Seg.SegMarks.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Seg.SegMarks

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/SegMarks.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Seg

variable {A : Type*} [Nominal 𝔸 A]

/-- Names bound that the element does not have can be left out. -/
theorem mk_union_of_disjoint {B : Finset 𝔸} (C : Finset 𝔸) {x : A} (h : Disjoint B (supp x)) :
    Res.mk (B ∪ C) x = Res.mk C x :=
  proof_mk_union_of_disjoint C h

/-- Names bound that the element does not have can be left out. -/
theorem mk_union_of_disjoint' {B : Finset 𝔸} (C : Finset 𝔸) {x : A} (h : Disjoint B (supp x)) :
    Res.mk (C ∪ B) x = Res.mk C x := by
  rw [Finset.union_comm]
  exact mk_union_of_disjoint C h

end Seg

namespace Machine

variable {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X]

section Marks

variable {E : Env 𝔸 W}

/-- A run beside `E` with the marks is a run beside `E`. -/
theorem AExits.of_marks {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {s s' : E.marks.Q}
    {B N : Finset 𝔸} {x : X} (e : M.AExits E.marks D c h s B N x h' s') :
    M.AExits E D c h (s : E.Q × Seg.Mark).1 B N x h' (s' : E.Q × Seg.Mark).1 :=
  AExits.proof_of_marks e

/-- A run to a configuration beside `E` with the marks is a run beside `E`. -/
theorem ARuns.of_marks {D : Finset 𝔸} {c c' : Tree S.R X} {h h' : W} {s s' : E.marks.Q}
    {B N : Finset 𝔸} (r : M.ARuns E.marks D c h s B N c' h' s') :
    M.ARuns E D c h (s : E.Q × Seg.Mark).1 B N c' h' (s' : E.Q × Seg.Mark).1 :=
  ARuns.proof_of_marks r

/-- The mark at the end of a run beside `E.marks` is the mark at its start times the mark of the
run.  The run can be taken from any mark; and if its mark has no move, it made no name and the
environment is where it was. -/
theorem AExits.marks_shift {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {s s' : E.marks.Q}
    {B N : Finset 𝔸} {x : X} (e : M.AExits E.marks D c h s B N x h' s') :
    ∃ m : Seg.Mark, (s' : E.Q × Seg.Mark).2 = (s : E.Q × Seg.Mark).2 * m ∧
      (m.moved = false → N = ∅ ∧ (s' : E.Q × Seg.Mark).1 = (s : E.Q × Seg.Mark).1) ∧
      ∀ m₁ : Seg.Mark, M.AExits E.marks D c h (E.withMarks (s : E.Q × Seg.Mark).1 m₁) B N x h'
        (E.withMarks (s' : E.Q × Seg.Mark).1 (m₁ * m)) :=
  AExits.proof_marks_shift e

/-- A run beside `E` is a run beside `E` with the marks, from any mark. -/
theorem AExits.to_marks {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} {x : X} (e : M.AExits E D c h q B N x h' q') :
    ∃ m : Seg.Mark, ∀ m₁ : Seg.Mark,
      M.AExits E.marks D c h (E.withMarks q m₁) B N x h' (E.withMarks q' (m₁ * m)) :=
  AExits.proof_to_marks e

/-- A run beside `E.marks` from the mark `1`, taken from another mark. -/
theorem AExits.marks_from {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} {x : X} {m : Seg.Mark}
    (e : M.AExits E.marks D c h (E.withMarks q 1) B N x h' (E.withMarks q' m)) (m₁ : Seg.Mark) :
    M.AExits E.marks D c h (E.withMarks q m₁) B N x h' (E.withMarks q' (m₁ * m)) := by
  obtain ⟨m', h1, -, h3⟩ := e.marks_shift
  obtain rfl : m = m' := h1.trans (one_mul m')
  exact h3 m₁

/-- A run beside `E.marks` from a mark, as a run from the mark `1`. -/
theorem AExits.marks_one {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} {x : X} {m₁ m' : Seg.Mark}
    (e : M.AExits E.marks D c h (E.withMarks q m₁) B N x h' (E.withMarks q' m')) :
    ∃ m : Seg.Mark, m' = m₁ * m ∧
      M.AExits E.marks D c h (E.withMarks q 1) B N x h' (E.withMarks q' m) :=
  AExits.proof_marks_one e

/-- A run beside `E.marks` from the mark `1` whose mark has no move made no name, and the
environment is where it was. -/
theorem AExits.marks_not_moved {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} {x : X} {m : Seg.Mark}
    (e : M.AExits E.marks D c h (E.withMarks q 1) B N x h' (E.withMarks q' m))
    (hm : m.moved = false) : N = ∅ ∧ q' = q := by
  obtain ⟨m', h1, h2, -⟩ := e.marks_shift
  obtain rfl : m = m' := h1.trans (one_mul m')
  exact h2 hm

/-- A run beside `E` standing still is a run beside `E.marks` that keeps the mark. -/
theorem AExits.still_marks {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {q q' : E.still.Q}
    {B N : Finset 𝔸} {x : X} (e : M.AExits E.still D c h q B N x h' q') (m : Seg.Mark) :
    M.AExits E.marks D c h (E.withMarks q m) B N x h' (E.withMarks q' m) :=
  AExits.proof_still_marks e m

/-- A run beside `E.marks` from the mark `1` whose mark has no move is a run beside `E`
standing still. -/
theorem AExits.marks_still {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {s s' : E.marks.Q}
    {B N : Finset 𝔸} {x : X} (e : M.AExits E.marks D c h s B N x h' s') :
    (s : E.Q × Seg.Mark).2.moved = false → (s' : E.Q × Seg.Mark).2.moved = false →
      M.AExits E.still D c h (s : E.Q × Seg.Mark).1 B N x h' (s' : E.Q × Seg.Mark).1 :=
  AExits.proof_marks_still e

end Marks

section Named

variable {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

/-- The state of the environment after a run has the names of its first state and those its
moves made. -/
theorem ARuns.state_supports {D : Finset 𝔸} {c c' : Tree S.R X} {h h' : W} {q q'' : E.Q}
    {B N : Finset 𝔸} (r : M.ARuns E D c h q B N c' h' q'') :
    ∀ {G : Finset 𝔸}, E.Named G → Supports (↑G : Set 𝔸) q →
      Supports (↑(G ∪ N) : Set 𝔸) q'' :=
  @ARuns.proof_state_supports 𝔸 _ _ S W _ _ _ M X _ E _ D c c' h h' q q'' B N r

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] in
@[simp] theorem _root_.SSA.Env.FsQ.of_val (q : E.Q) {t : Finset 𝔸}
    (h : Supports (↑t : Set 𝔸) q) : (Env.FsQ.of q h).1 = q :=
  _root_.SSA.Env.FsQ.proof_of_val q h

omit [NomSepAlg 𝔸 W] in
theorem _root_.SSA.Env.FsQ.supp_of_subset (q : E.Q) {t : Finset 𝔸}
    (h : Supports (↑t : Set 𝔸) q) : supp (Env.FsQ.of q h) ⊆ t :=
  _root_.SSA.Env.FsQ.proof_supp_of_subset q h

omit [NomSepAlg 𝔸 W] in
/-- The names of a state with a finite support, among the names known. -/
theorem supports_of_segKnown (p : W × E.FsQ) :
    Supports (↑(G ∪ supp p.2) : Set 𝔸) p.2.1 :=
  proof_supports_of_segKnown p

/-- The names of the first configuration of a run from a position are known, beside `E`. -/
theorem aKnown_plain (hN : E.Named G) (c : FsTree 𝔸 S X) (p : W × E.FsQ) {D : Finset 𝔸}
    (hD : segKnown G c p ⊆ D) : AKnown E D c.1 p.1 p.2.1 :=
  proof_aKnown_plain hN c p hD

/-- A run to an exit from the names known, as an end of `segFam`. -/
theorem segFam_ex_of (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hN : E.Named G) (c : FsTree 𝔸 S X) (p : W × E.FsQ) {D : Finset 𝔸}
    (hD : segKnown G c p ⊆ D) {B N : Finset 𝔸} {x : X} {h' : W} {q' : E.Q} {m : Seg.Mark}
    (e : M.AExits E.marks D c.1 p.1 (E.withMarks p.2.1 1) B N x h' (E.withMarks q' m)) :
    ∃ q₀ : E.FsQ, q₀.1 = q' ∧ (m, Res.mk (B ∪ N) (x, (h', q₀))) ∈ (M.segFam E G c p).ex ∧
      Disjoint (B ∪ N) D ∧ supp x ⊆ D ∪ B ∪ N ∧ supp h' ⊆ D ∪ B ∪ N ∧
      supp q₀ ⊆ G ∪ supp p.2 ∪ N :=
  proof_segFam_ex_of hE hI hW hN c p hD e

/-- An end of `segFam` is a run to an exit from any set of names known. -/
theorem segFam_ex_run (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hN : E.Named G) (c : FsTree 𝔸 S X) (p : W × E.FsQ) {D : Finset 𝔸}
    (hD : segKnown G c p ⊆ D) {m : Seg.Mark} {o : Res 𝔸 (X × (W × E.FsQ))}
    (ho : (m, o) ∈ (M.segFam E G c p).ex) :
    ∃ (B N : Finset 𝔸) (x : X) (h' : W) (q' : E.FsQ),
      M.AExits E.marks D c.1 p.1 (E.withMarks p.2.1 1) B N x h' (E.withMarks q'.1 m) ∧
      o = Res.mk (B ∪ N) (x, (h', q')) ∧ Disjoint (B ∪ N) D ∧
      supp x ⊆ D ∪ B ∪ N ∧ supp h' ⊆ D ∪ B ∪ N ∧ supp q' ⊆ G ∪ supp p.2 ∪ N :=
  proof_segFam_ex_run hE hI hW hN c p hD ho

/-- A run to a configuration from a set of names known, taken from another: the same class of
the state, and the divergence there is kept. -/
theorem segFam_dead_change (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hN : E.Named G) (c : FsTree 𝔸 S X) (p : W × E.FsQ) {D : Finset 𝔸} (D' : Finset 𝔸)
    (hD : segKnown G c p ⊆ D) (hD' : segKnown G c p ⊆ D') {B N : Finset 𝔸} {c' : Tree S.R X}
    {h' : W} {q' : E.FsQ} (r : M.ARuns E D c.1 p.1 p.2.1 B N c' h' q'.1) :
    ∃ (B' N' : Finset 𝔸) (c'' : Tree S.R X) (h'' : W) (q'' : E.FsQ),
      M.ARuns E D' c.1 p.1 p.2.1 B' N' c'' h'' q''.1 ∧
      Res.mk N' (Sum.inl q'' : E.FsQ ⊕ E.FsQ) = Res.mk N (Sum.inl q') ∧
      Res.mk N' (Sum.inr q'' : E.FsQ ⊕ E.FsQ) = Res.mk N (Sum.inr q') ∧
      (M.ADiv E (D ∪ B ∪ N) c' h' q'.1 → M.ADiv E (D' ∪ B' ∪ N') c'' h'' q''.1) :=
  proof_segFam_dead_change hE hI hW hN c p D' hD hD' r

/-- The dead ends that the runs show do not depend on the names known from which the runs are
taken. -/
theorem segFam_dead_iff (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hN : E.Named G) (c : FsTree 𝔸 S X) (p : W × E.FsQ) {D : Finset 𝔸}
    (hD : segKnown G c p ⊆ D) (d : Res 𝔸 (E.FsQ ⊕ E.FsQ)) :
    d ∈ (M.segFam E G c p).dead ↔ ∃ (B N : Finset 𝔸) (c' : Tree S.R X) (h' : W) (q' : E.FsQ),
      M.ARuns E D c.1 p.1 p.2.1 B N c' h' q'.1 ∧
      (d = Res.mk N (Sum.inl q') ∨
        (M.ADiv E (D ∪ B ∪ N) c' h' q'.1 ∧ d = Res.mk N (Sum.inr q'))) :=
  proof_segFam_dead_iff hE hI hW hN c p hD d

/-- "Infinite" does not depend on the names known from which the runs are taken. -/
theorem segFam_inf_iff (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hN : E.Named G) (c : FsTree 𝔸 S X) (p : W × E.FsQ) {D : Finset 𝔸}
    (hD : segKnown G c p ⊆ D) :
    (M.segFam E G c p).inf ↔ M.AInfs E D c.1 p.1 p.2.1 :=
  ⟨fun hi => AInfs.change hE hI hW (aKnown_plain hN c p subset_rfl) subset_rfl hD hi,
    fun hi => AInfs.change hE hI hW (aKnown_plain hN c p subset_rfl) hD subset_rfl hi⟩

end Named

end Machine

end SSA
