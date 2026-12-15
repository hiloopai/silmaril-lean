module

public import Silmaril.SSA.Krishnaswami.Seg.SegLoop.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Seg.SegLoop

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/SegLoop.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Machine

variable {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

section Flag

variable {E : Env 𝔸 W}

/-- A run beside `E` with the flag is a run beside `E` with the marks: the flag is the second
mark. -/
theorem AExits.flag_marks {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {s s' : E.flag.Q}
    {B N : Finset 𝔸} {x : X} (e : M.AExits E.flag D c h s B N x h' s') :
    ∀ m₁ : Seg.Mark, m₁.marked = (s : E.Q × Bool).2 → ∃ m : Seg.Mark,
      M.AExits E.marks D c h (E.withMarks (s : E.Q × Bool).1 m₁) B N x h'
        (E.withMarks (s' : E.Q × Bool).1 m) ∧ m.marked = (s' : E.Q × Bool).2 :=
  AExits.proof_flag_marks e

/-- A run beside `E` with the marks is a run beside `E` with the flag. -/
theorem AExits.marks_flag {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {s s' : E.marks.Q}
    {B N : Finset 𝔸} {x : X} (e : M.AExits E.marks D c h s B N x h' s') :
    M.AExits E.flag D c h
      (E.withFlag (s : E.Q × Seg.Mark).1 (s : E.Q × Seg.Mark).2.marked) B N x h'
      (E.withFlag (s' : E.Q × Seg.Mark).1 (s' : E.Q × Seg.Mark).2.marked) :=
  AExits.proof_marks_flag e

end Flag

variable {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

omit [NomSepAlg 𝔸 W] in
/-- A state of the environment that a run comes to has none of the names that the thread
made. -/
theorem disjoint_state {D B N : Finset 𝔸} {q q' : E.FsQ} (hG : G ∪ supp q ⊆ D)
    (hB : Disjoint B (D ∪ N)) (hq : supp q' ⊆ G ∪ supp q ∪ N) (z : E.FsQ ⊕ E.FsQ)
    (hz : supp (𝔸 := 𝔸) z = supp q') : Disjoint B (supp z) :=
  proof_disjoint_state hG hB hq z hz

variable {sc : Finset 𝔸} {f : X → FsTree 𝔸 S (Y ⊕ X)}

local notation "𝓕" => (fun (x : X) (p : W × E.FsQ) => M.segFam E G (f x) p)

namespace LRep

variable {D C : Finset 𝔸} {x : X} {p : W × E.FsQ}

theorem sub_sc (hr : LRep (E := E) G sc D C x p) : sc ⊆ D :=
  proof_sub_sc hr

theorem sub_G (hr : LRep (E := E) G sc D C x p) : G ⊆ D :=
  proof_sub_G hr

theorem sub_state (hr : LRep (E := E) G sc D C x p) : G ∪ supp p.2 ⊆ D :=
  proof_sub_state hr

/-- The names of the first configuration of a round are known. -/
theorem known (hf : FunSupports (↑sc : Set 𝔸) fun x => (f x).1)
    (hr : LRep (E := E) G sc D C x p) : segKnown G (f x) p ⊆ D :=
  proof_known hf hr

/-- After a round. -/
theorem next (hr : LRep (E := E) G sc D C x p) {B N : Finset 𝔸} {x' : X} {h' : W} {q' : E.FsQ}
    (hdis : Disjoint (B ∪ N) D) (hx : supp x' ⊆ D ∪ B ∪ N) (hh : supp h' ⊆ D ∪ B ∪ N)
    (hq : supp q' ⊆ G ∪ supp p.2 ∪ N) :
    LRep (E := E) G sc (D ∪ B ∪ N) (C ∪ (B ∪ N)) x' (h', q') :=
  proof_next hr hdis hx hh hq

theorem aknown (hN : E.Named G) (hf : FunSupports (↑sc : Set 𝔸) fun x => (f x).1)
    (hr : LRep (E := E) G sc D C x p) : AKnown E D (f x).1 p.1 p.2.1 :=
  proof_aknown hN hf hr

theorem aknown_marks (hN : E.Named G) (hf : FunSupports (↑sc : Set 𝔸) fun x => (f x).1)
    (hr : LRep (E := E) G sc D C x p) : AKnown E.marks D (f x).1 p.1 (E.withMarks p.2.1 1) :=
  aKnown_marks hN (f x) p (hr.known hf)

theorem supports_state (hr : LRep (E := E) G sc D C x p) : Supports (↑D : Set 𝔸) p.2.1 :=
  proof_supports_state hr

/-- A divergence of `c† x` at a state is rounds that do not end. -/
theorem loopDiv (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) (hN : E.Named G)
    (hf : FunSupports (↑sc : Set 𝔸) fun x => (f x).1) (hr : LRep (E := E) G sc D C x p)
    (hd : M.ADiv E D (Tree.dagger (fun x => (f x).1) x) p.1 p.2.1) :
    M.ALoopDiv (fun x => (f x).1) E.still D x p.1 p.2.1 :=
  proof_loopDiv hI hW hN hf hr hd

end LRep

section Body

variable (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) (hN : E.Named G)
  (hf : FunSupports (↑sc : Set 𝔸) fun x => (f x).1) {D C : Finset 𝔸} {x : X} {p : W × E.FsQ}

include hE hI hW hN hf

/-- The body of the loop at the class of a state of the loop: the runs of the body, under the
names of the class. -/
theorem body_segFam (hr : LRep (E := E) G sc D C x p) :
    Seg.body 𝓕 (Res.mk C (x, p)) =
      Seg.Obs.map Seg.split (Seg.nuO C (M.segFam E G (f x) p)) :=
  proof_body_segFam hE hI hW hN hf hr

/-- A run of the body to an exit is a round at the classes. -/
theorem body_ex_of (hr : LRep (E := E) G sc D C x p) {B N : Finset 𝔸} {z : Y ⊕ X} {h' : W}
    {q' : E.Q} {m : Seg.Mark}
    (e : M.AExits E.marks D (f x).1 p.1 (E.withMarks p.2.1 1) B N z h' (E.withMarks q' m)) :
    ∃ q₀ : E.FsQ, q₀.1 = q' ∧
      (m, Seg.split (Res.mk (C ∪ (B ∪ N)) (z, (h', q₀)))) ∈
        (Seg.body 𝓕 (Res.mk C (x, p))).ex ∧
      Disjoint (B ∪ N) D ∧ supp z ⊆ D ∪ B ∪ N ∧ supp h' ⊆ D ∪ B ∪ N ∧
      supp q₀ ⊆ G ∪ supp p.2 ∪ N :=
  proof_body_ex_of hE hI hW hN hf hr e

/-- A round at the classes is a run of the body to an exit. -/
theorem body_ex_run (hr : LRep (E := E) G sc D C x p) {m : Seg.Mark}
    {e' : Res 𝔸 (Y × (W × E.FsQ)) ⊕ Res 𝔸 (X × (W × E.FsQ))}
    (he : (m, e') ∈ (Seg.body 𝓕 (Res.mk C (x, p))).ex) :
    ∃ (B N : Finset 𝔸) (z : Y ⊕ X) (h' : W) (q' : E.FsQ),
      M.AExits E.marks D (f x).1 p.1 (E.withMarks p.2.1 1) B N z h' (E.withMarks q'.1 m) ∧
      e' = Seg.split (Res.mk (C ∪ (B ∪ N)) (z, (h', q'))) ∧
      Disjoint (B ∪ N) D ∧ supp z ⊆ D ∪ B ∪ N ∧ supp h' ⊆ D ∪ B ∪ N ∧
      supp q' ⊆ G ∪ supp p.2 ∪ N :=
  proof_body_ex_run hE hI hW hN hf hr he

/-- A run of the body that exits to the next round is a round at the classes, to the class of
the next state of the loop. -/
theorem body_inr_of (hr : LRep (E := E) G sc D C x p) {B N : Finset 𝔸} {x' : X} {h' : W}
    {q' : E.Q} {m : Seg.Mark}
    (e : M.AExits E.marks D (f x).1 p.1 (E.withMarks p.2.1 1) B N (Sum.inr x') h'
      (E.withMarks q' m)) :
    ∃ q₀ : E.FsQ, q₀.1 = q' ∧
      (m, Sum.inr (Res.mk (C ∪ (B ∪ N)) (x', (h', q₀)))) ∈ (Seg.body 𝓕 (Res.mk C (x, p))).ex ∧
      Disjoint (B ∪ N) D ∧ LRep (E := E) G sc (D ∪ B ∪ N) (C ∪ (B ∪ N)) x' (h', q₀) ∧
      supp q₀ ⊆ G ∪ supp p.2 ∪ N :=
  proof_body_inr_of hE hI hW hN hf hr e

/-- A round at the classes to a class of the loop is a run of the body that exits to the next
round. -/
theorem body_inr_run (hr : LRep (E := E) G sc D C x p) {m : Seg.Mark}
    {k' : Res 𝔸 (X × (W × E.FsQ))}
    (he : (m, Sum.inr k') ∈ (Seg.body 𝓕 (Res.mk C (x, p))).ex) :
    ∃ (B N : Finset 𝔸) (x' : X) (h' : W) (q' : E.FsQ),
      M.AExits E.marks D (f x).1 p.1 (E.withMarks p.2.1 1) B N (Sum.inr x') h'
        (E.withMarks q'.1 m) ∧
      k' = Res.mk (C ∪ (B ∪ N)) (x', (h', q')) ∧ Disjoint (B ∪ N) D ∧
      LRep (E := E) G sc (D ∪ B ∪ N) (C ∪ (B ∪ N)) x' (h', q') :=
  proof_body_inr_run hE hI hW hN hf hr he

/-- A round at the classes that leaves the loop is a run of the body that exits the loop. -/
theorem body_inl_run (hr : LRep (E := E) G sc D C x p) {m : Seg.Mark}
    {o : Res 𝔸 (Y × (W × E.FsQ))}
    (he : (m, Sum.inl o) ∈ (Seg.body 𝓕 (Res.mk C (x, p))).ex) :
    ∃ (B N : Finset 𝔸) (y : Y) (h' : W) (q' : E.FsQ),
      M.AExits E.marks D (f x).1 p.1 (E.withMarks p.2.1 1) B N (Sum.inl y) h'
        (E.withMarks q'.1 m) ∧
      o = Res.mk (C ∪ (B ∪ N)) (y, (h', q')) :=
  proof_body_inl_run hE hI hW hN hf hr he

/-- The dead ends of a round at the classes are those of the runs of the body, under the names
of the class. -/
theorem body_dead_iff (hr : LRep (E := E) G sc D C x p) (d : Res 𝔸 (E.FsQ ⊕ E.FsQ)) :
    d ∈ (Seg.body 𝓕 (Res.mk C (x, p))).dead ↔
      ∃ d₀, d₀ ∈ (M.segFam E G (f x) p).dead ∧ Res.nu C d₀ = d :=
  proof_body_dead_iff hE hI hW hN hf hr d

/-- A round at the classes is infinite if the runs of the body are. -/
theorem body_inf_iff (hr : LRep (E := E) G sc D C x p) :
    (Seg.body 𝓕 (Res.mk C (x, p))).inf ↔ (M.segFam E G (f x) p).inf := by
  rw [body_segFam hE hI hW hN hf hr]
  exact Iff.rfl

/-! ## The ends -/

/-- A run of rounds that exits the loop is an end of the loop at the classes. -/
theorem dagger_ex_of {D : Finset 𝔸} {e : Tree S.R (Y ⊕ X)} {h h' : W} {s s' : E.marks.Q}
    {B N : Finset 𝔸} {y : Y} (r : M.ARExits (fun x => (f x).1) E.marks D e h s B N y h' s') :
    ∀ (C : Finset 𝔸) (x : X) (q : E.FsQ), e = (f x).1 → (s : E.Q × Seg.Mark).1 = q.1 →
      LRep (E := E) G sc D C x (h, q) →
      ∃ (q₀ : E.FsQ) (m : Seg.Mark), q₀.1 = (s' : E.Q × Seg.Mark).1 ∧
        (s' : E.Q × Seg.Mark).2 = (s : E.Q × Seg.Mark).2 * m ∧
        (m, Res.mk (C ∪ (B ∪ N)) (y, (h', q₀))) ∈
          (Seg.Obs.dagger (Seg.labK (E.nenv hN).div) (Seg.body 𝓕) (Res.mk C (x, (h, q)))).ex :=
  proof_dagger_ex_of hE hI hW hN hf r

/-- An end of the loop at the classes is a run of `c† x` that exits. -/
theorem dagger_ex_run {m₁ : Seg.Mark} {k k₁ : Res 𝔸 (X × (W × E.FsQ))}
    (hr : Seg.Obs.Reach (Seg.body 𝓕) m₁ k k₁) :
    ∀ {m₂ : Seg.Mark} {o : Res 𝔸 (Y × (W × E.FsQ))},
      (m₂, Sum.inl o) ∈ (Seg.body 𝓕 k₁).ex →
      ∀ (D C : Finset 𝔸) (x : X) (p : W × E.FsQ), k = Res.mk C (x, p) →
        LRep (E := E) G sc D C x p →
        ∃ (B N : Finset 𝔸) (y : Y) (h' : W) (q' : E.FsQ),
          M.AExits E.marks D (Tree.dagger (fun x => (f x).1) x) p.1 (E.withMarks p.2.1 1) B N y
            h' (E.withMarks q'.1 (m₁ * m₂)) ∧
          o = Res.mk (C ∪ (B ∪ N)) (y, (h', q')) :=
  @proof_dagger_ex_run 𝔸 _ _ S W _ _ _ M X Y _ _ E _ G sc f hE hI hW hN hf m₁ k k₁ hr

/-! ## The dead ends -/

/-- A divergence of `c† x` at a state is a dead end of the loop at the classes: rounds for ever
with no move, or finitely many of them and a divergence of the body. -/
theorem dagger_div_of (hrep : LRep (E := E) G sc D C x p)
    (hd : M.ADiv E D (Tree.dagger (fun x => (f x).1) x) p.1 p.2.1) :
    Res.mk C (Sum.inr p.2 : E.FsQ ⊕ E.FsQ) ∈
      (Seg.Obs.dagger (Seg.labK (E.nenv hN).div) (Seg.body 𝓕) (Res.mk C (x, p))).dead :=
  proof_dagger_div_of hE hI hW hN hf hrep hd

/-- Rounds for ever with no move, at the classes, are rounds of `c` that do not end, with the
environment at one state. -/
theorem silAt_loopDiv {d : Res 𝔸 (E.FsQ ⊕ E.FsQ)} (hrep : LRep (E := E) G sc D C x p)
    (hs : Seg.Obs.SilAt (Seg.labK (E.nenv hN).div) (Seg.body 𝓕) d (Res.mk C (x, p))) :
    M.ALoopDiv (fun x => (f x).1) E.still D x p.1 p.2.1 :=
  proof_silAt_loopDiv hE hI hW hN hf hrep hs

/-- A run of rounds to a configuration of the loop is a dead end of the loop at the classes:
the state of the environment is covered, and if the configuration diverges there, the loop
diverges at the state. -/
theorem dagger_dead_of {D : Finset 𝔸} {e : Tree S.R (Y ⊕ X)} {t' : Tree S.R Y} {h h' : W}
    {q q' : E.Q} {B N : Finset 𝔸} (r : M.ARRuns (fun x => (f x).1) E D e h q B N t' h' q') :
    ∀ (C : Finset 𝔸) (x : X) (qf : E.FsQ), e = (f x).1 → q = qf.1 →
      LRep (E := E) G sc D C x (h, qf) →
      ∃ q₀ : E.FsQ, q₀.1 = q' ∧ supp q₀ ⊆ G ∪ supp qf ∪ N ∧
        Res.mk (C ∪ (B ∪ N)) (Sum.inl q₀) ∈
          (Seg.Obs.dagger (Seg.labK (E.nenv hN).div) (Seg.body 𝓕)
            (Res.mk C (x, (h, qf)))).dead ∧
        (M.ADiv E (D ∪ B ∪ N) t' h' q' → Res.mk (C ∪ (B ∪ N)) (Sum.inr q₀) ∈
          (Seg.Obs.dagger (Seg.labK (E.nenv hN).div) (Seg.body 𝓕)
            (Res.mk C (x, (h, qf)))).dead) :=
  proof_dagger_dead_of hE hI hW hN hf r

/-- A dead end of the loop at the classes is a run of `c† x` to a configuration: the state of
the environment is covered, or the loop diverges there. -/
theorem dagger_dead_run {m₁ : Seg.Mark} {k k₁ : Res 𝔸 (X × (W × E.FsQ))}
    (hr : Seg.Obs.Reach (Seg.body 𝓕) m₁ k k₁) :
    ∀ {d : Res 𝔸 (E.FsQ ⊕ E.FsQ)}, (d ∈ (Seg.body 𝓕 k₁).dead ∨
        Seg.Obs.SilAt (Seg.labK (E.nenv hN).div) (Seg.body 𝓕) d k₁) →
      ∀ (D C : Finset 𝔸) (x : X) (p : W × E.FsQ), k = Res.mk C (x, p) →
        LRep (E := E) G sc D C x p →
        ∃ (B N : Finset 𝔸) (t' : Tree S.R Y) (h' : W) (q' : E.FsQ),
          M.ARuns E D (Tree.dagger (fun x => (f x).1) x) p.1 p.2.1 B N t' h' q'.1 ∧
          Disjoint B (supp q') ∧
          (d = Res.mk (C ∪ (B ∪ N)) (Sum.inl q') ∨
            (M.ADiv E (D ∪ B ∪ N) t' h' q'.1 ∧ d = Res.mk (C ∪ (B ∪ N)) (Sum.inr q'))) :=
  @proof_dagger_dead_run 𝔸 _ _ S W _ _ _ M X Y _ _ E _ G sc f hE hI hW hN hf m₁ k k₁ hr

end Body

end Machine

end SSA
