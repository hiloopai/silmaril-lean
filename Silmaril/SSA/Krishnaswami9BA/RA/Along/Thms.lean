module

public import Silmaril.SSA.Krishnaswami9BA.RA.Along.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.RA.Along

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Along.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

namespace Over

variable {S : ActSig.{0}} {W : Type} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {Mem : Type} [NomSepAlg 𝔸 Mem] (R : Over M Mem)
  {X : Type} [Nominal 𝔸 X]

theorem eraseEnv_liftEnv (E₀ : Env 𝔸 W) : R.eraseEnv (R.liftEnv E₀) = E₀ :=
  proof_eraseEnv_liftEnv R E₀

/-- The erasure of an environment with names is one. -/
theorem eraseEnv_named {E : Env 𝔸 Mem} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
    (hN : E.Named G) : (R.eraseEnv E).Named G :=
  proof_eraseEnv_named R hN

/-- The part fits the erased frame if it fits the frame. -/
theorem eraseEnv_fits {E : Env 𝔸 Mem} {p : Mem} {q : E.Q} (h : E.Fits p q) :
    (R.eraseEnv E).Fits (R.erase p) q := by
  obtain ⟨m, hj⟩ := h
  exact ⟨R.erase m, R.erase_join hj⟩

theorem NamesIn.mono {E : Env 𝔸 Mem} [MulAction (FinPerm 𝔸) E.Q] {G G' : Finset 𝔸}
    (h : NamesIn E G) (hG : G ⊆ G') : NamesIn E G' :=
  NamesIn.proof_mono h hG

theorem namesIn_of_named {E : Env 𝔸 Mem} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
    (hN : E.Named G) : NamesIn E G :=
  ⟨fun _ _ hs hq => (hN.mono hs).supp_frame hq, hN.made⟩

/-- An SC environment with names, with the frames `lift (g)`. -/
theorem liftEnv_namesIn {E₀ : Env 𝔸 W} [MulAction (FinPerm 𝔸) E₀.Q] {G : Finset 𝔸}
    (hN : E₀.Named G) : NamesIn (R.liftEnv E₀) G :=
  proof_liftEnv_namesIn R hN

variable {R}

/-! ## A step -/

/-- A tree that does not fault from the erasure of its part does not fault at a view that is
current for the part, beside any frame. -/
theorem safe_node {V : RA.View 𝔸} {p g m : Mem} {a : S.Act} {κ : S.R a → Tree S.R X}
    (hc : R.Cur V p) (hnf : ¬ M.Faults (Tree.node a κ) (R.erase p)) (hj : Join p g m) :
    R.MR.step (⟨a.kind, (a.arg, V)⟩ : (S.withView 𝔸).Act) m ≠ none :=
  proof_safe_node hc hnf hj

/-- A tree that is safe with the erasure of the part, for some postcondition, sharing a set that
has `emp`, does not fault from the erasure of the part. -/
theorem not_faults_of_safe {I : Set W} {Q : Finset 𝔸 → Set (X × W)} {D : Finset 𝔸}
    {c : Tree S.R X} {p : Mem} (hs : M.Safe I D c (R.erase p) Q) (hI : emp ∈ I) :
    ¬ M.Faults c (R.erase p) :=
  hs.not_faults R.sc_equivariant hI (join_emp _) (join_emp _)

/-- **The step of (RA-G).**  At a view that is current for the part, a step of a tree that does not
fault from the erasure of the part, beside a frame, erases to a step of the SC machine with the
same names; the view does not go back; and the step leaves the frame, with a part for which the
new view is current and from whose erasure the tree after does not fault. -/
theorem tstep_erase {V V' : RA.View 𝔸} {c c' : Tree S.R X} {p g m m' : Mem} {B : Finset 𝔸}
    (hc : R.Cur V p) (hnf : ¬ M.Faults c (R.erase p)) (hj : Join p g m)
    (hs : R.TStep V c m B V' c' m') :
    M.Step c (R.erase m) B c' (R.erase m') ∧ V ≤ V' ∧
      ∃ p', Join p' g m' ∧ R.Cur V' p' ∧ ¬ M.Faults c' (R.erase p') :=
  proof_tstep_erase hc hnf hj hs

/-- A step of the SC machine from the erased state, whose names are new to the view and to the
memory, is the erasure of a step at the view. -/
theorem tstep_lift {V : RA.View 𝔸} {c c' : Tree S.R X} {p g m : Mem} {w' : W} {B : Finset 𝔸}
    (hc : R.Cur V p) (hnf : ¬ M.Faults c (R.erase p)) (hj : Join p g m)
    (hs : M.Step c (R.erase m) B c' w') (hdV : Disjoint B (supp V)) (hdm : Disjoint B (supp m)) :
    ∃ V' m', R.TStep V c m B V' c' m' ∧ R.erase m' = w' :=
  proof_tstep_lift hc hnf hj hs hdV hdm

/-- The names after a step: those before, and those the step makes. -/
theorem tstep_names {V V' : RA.View 𝔸} {c c' : Tree S.R X} {m m' : Mem} {B G : Finset 𝔸}
    (hs : R.TStep V c m B V' c' m') (hc : Supports (↑G : Set 𝔸) c) (hV : supp V ⊆ G)
    (hm : supp m ⊆ G) :
    Supports (↑(G ∪ B) : Set 𝔸) c' ∧ supp V' ⊆ G ∪ B ∧ supp m' ⊆ G ∪ B :=
  proof_tstep_names hs hc hV hm

section Erase

variable {E : Env 𝔸 Mem}

/-- **(RA-G) (a), (b).**  A run at a view that is current for the part, of a tree that does not
fault from the erasure of the part, erases to a run of the SC machine: the same trees and names,
the erased parts, beside the erased environment.  The view at the end is not before the view at
the start and is current for the part at the end, and the tree at the end does not fault from the
erasure of its part. -/
theorem ARuns.erase {D : Finset 𝔸} {V V' : RA.View 𝔸} {c c' : Tree S.R X} {p p' : Mem}
    {q q' : E.Q} {B N : Finset 𝔸} (r : R.ARuns E D V c p q B N V' c' p' q') :
    R.Cur V p → ¬ M.Faults c (R.erase p) →
      M.ARuns (R.eraseEnv E) D c (R.erase p) q B N c' (R.erase p') q' ∧ V ≤ V' ∧ R.Cur V' p' ∧
        ¬ M.Faults c' (R.erase p') :=
  ARuns.proof_erase r

/-- **(RA-G) (a)**: no step of such a run faults, beside any frame. -/
theorem ARuns.safe {D : Finset 𝔸} {V V' : RA.View 𝔸} {c : Tree S.R X} {p p' : Mem}
    {q q' : E.Q} {B N : Finset 𝔸} {a : S.Act} {κ : S.R a → Tree S.R X}
    (r : R.ARuns E D V c p q B N V' (Tree.node a κ) p' q') (hc : R.Cur V p)
    (hnf : ¬ M.Faults c (R.erase p)) {g m : Mem} (hj : Join p' g m) :
    R.MR.step (⟨a.kind, (a.arg, V')⟩ : (S.withView 𝔸).Act) m ≠ none := by
  obtain ⟨-, -, hc', hnf'⟩ := r.erase hc hnf
  exact safe_node hc' hnf' hj

/-- A run to a configuration is a finite run of the system. -/
theorem ARuns.reach {D : Finset 𝔸} {V V' : RA.View 𝔸} {c c' : Tree S.R X} {p p' : Mem}
    {q q' : E.Q} {B N : Finset 𝔸} (r : R.ARuns E D V c p q B N V' c' p' q') :
    (R.asys E).Reach (D, V, c, p, q) (D ∪ B ∪ N, V', c', p', q') :=
  ARuns.proof_reach r

/-- **(RA-G) (a), (b)**, for the systems: the RA system is simulated by the SC system beside the
erased environment. -/
theorem sim_erase : Sys.Sim (R.asys (X := X) E) (M.asys (R.eraseEnv E)) (ERel R E) :=
  proof_sim_erase

end Erase

section Lift

variable {E : Env 𝔸 Mem} [MulAction (FinPerm 𝔸) E.Q]

/-- A step of the SC machine beside the erased environment is the erasure of a step at the view
beside the environment, when the names of the configuration are known. -/
theorem step_lift {D : Finset 𝔸} {V : RA.View 𝔸} {c c' : Tree S.R X} {p : Mem} {q : E.Q}
    {w w' h' : W} {B : Finset 𝔸} (hc : R.Cur V p) (hnf : ¬ M.Faults c (R.erase p))
    (k : RKnown E D V c p q) (hj : Join (R.erase p) (R.erase (E.frame q)) w)
    (hs : M.Step c w B c' w') (hj' : Join h' (R.erase (E.frame q)) w') (hd : Disjoint B D) :
    ∃ m V' m' p', Join p (E.frame q) m ∧ R.TStep V c m B V' c' m' ∧ Join p' (E.frame q) m' ∧
      R.erase p' = h' ∧ R.Cur V' p' ∧ ¬ M.Faults c' (R.erase p') ∧ RKnown E (D ∪ B) V' c' p' q :=
  proof_step_lift hc hnf k hj hs hj' hd

/-- A move of the environment keeps the names known, with those it makes. -/
theorem RKnown.move {D N : Finset 𝔸} {V : RA.View 𝔸} {c : Tree S.R X} {p : Mem} {q q' : E.Q}
    {acc : Bool} (k : RKnown E D V c p q) (hm : E.move q N acc q') :
    RKnown E (D ∪ N) V c p q' :=
  RKnown.proof_move k hm

/-- **(RA-G) (c).**  When the names of the configuration are known, a run of the SC machine from
the erased part beside the erased environment is the erasure of a run at the view, with the same
trees and the same names. -/
theorem ARuns.lift {D : Finset 𝔸} {c c' : Tree S.R X} {h h' : W} {q q' : (R.eraseEnv E).Q}
    {B N : Finset 𝔸} (r : M.ARuns (R.eraseEnv E) D c h q B N c' h' q') :
    ∀ {V : RA.View 𝔸} {p : Mem}, h = R.erase p → R.Cur V p → ¬ M.Faults c (R.erase p) →
      RKnown E D V c p q →
      ∃ V' p', R.ARuns E D V c p q B N V' c' p' q' ∧ R.erase p' = h' :=
  @ARuns.proof_lift 𝔸 _ _ S W _ _ _ M Mem _ R X _ E _ D c c' h h' q q' B N r

/-- **(RA-G) (c)**, for the systems: the SC system beside the erased environment is simulated by
the RA system. -/
theorem sim_lift : Sys.Sim (M.asys (R.eraseEnv E)) (R.asys (X := X) E) (LRel R E) :=
  proof_sim_lift

end Lift

/-- **(RA-G) (c), from the frames `lift (g)`.**  A run of the SC machine from the erased part beside
an SC environment with names is the erasure of a run at the view beside the environment with the
frames `lift (g)`. -/
theorem ARuns.lift_frames {E₀ : Env 𝔸 W} [MulAction (FinPerm 𝔸) E₀.Q] {D : Finset 𝔸}
    {V : RA.View 𝔸} {c c' : Tree S.R X} {p : Mem} {h' : W} {q q' : E₀.Q} {B N : Finset 𝔸}
    (r : M.ARuns E₀ D c (R.erase p) q B N c' h' q') (hc : R.Cur V p)
    (hnf : ¬ M.Faults c (R.erase p)) (hN : E₀.Named D) (hct : Supports (↑D : Set 𝔸) c)
    (hV : supp V ⊆ D) (hp : supp p ⊆ D) (hq : Supports (↑D : Set 𝔸) q) :
    ∃ V' p', R.ARuns (R.liftEnv E₀) D V c p q B N V' c' p' q' ∧ R.erase p' = h' :=
  ARuns.proof_lift_frames r hc hnf hN hct hV hp hq

/-! ## What a tree shows at a view, erased -/

section Shows

variable {E : Env 𝔸 Mem} {D : Finset 𝔸} {V : RA.View 𝔸} {c : Tree S.R X} {p : Mem} {q : E.Q}

theorem erel_refl (hc : R.Cur V p) (hnf : ¬ M.Faults c (R.erase p)) :
    ERel R E (D, V, c, p, q) (D, c, R.erase p, q) :=
  proof_erel_refl hc hnf

/-- An erased end of a run at a current view is an end of the SC machine from the erased part. -/
theorem AExitsTo.erase {N : Finset 𝔸} {q'' : E.Q} {o : Res 𝔸 (X × W)}
    (h : R.AExitsTo E D V c p q N q'' o) (hc : R.Cur V p) (hnf : ¬ M.Faults c (R.erase p)) :
    M.AExitsTo (R.eraseEnv E) D c (R.erase p) q N q'' o :=
  AExitsTo.proof_erase h hc hnf

theorem ACovers.erase {q' : E.Q} (h : R.ACovers E D V c p q q') (hc : R.Cur V p)
    (hnf : ¬ M.Faults c (R.erase p)) : M.ACovers (R.eraseEnv E) D c (R.erase p) q q' :=
  ACovers.proof_erase h hc hnf

theorem ADivAt.erase {q' : E.Q} (h : R.ADivAt E D V c p q q') (hc : R.Cur V p)
    (hnf : ¬ M.Faults c (R.erase p)) : M.ADivAt (R.eraseEnv E) D c (R.erase p) q q' :=
  ADivAt.proof_erase h hc hnf

theorem AInfs.erase (h : R.AInfs E D V c p q) (hc : R.Cur V p)
    (hnf : ¬ M.Faults c (R.erase p)) : M.AInfs (R.eraseEnv E) D c (R.erase p) q :=
  sim_erase.inf (erel_refl hc hnf) h

variable [MulAction (FinPerm 𝔸) E.Q]

/-- **(RA-G), the ends.**  The erased ends of the runs of a tree at a current view beside `E` are
the ends of the tree in the SC machine from the erased part beside the erased environment. -/
theorem aExitsTo_iff (hc : R.Cur V p) (hnf : ¬ M.Faults c (R.erase p)) (k : RKnown E D V c p q)
    {N : Finset 𝔸} {q'' : E.Q} {o : Res 𝔸 (X × W)} :
    R.AExitsTo E D V c p q N q'' o ↔ M.AExitsTo (R.eraseEnv E) D c (R.erase p) q N q'' o :=
  proof_aExitsTo_iff hc hnf k

/-- **(RA-G), the states covered.** -/
theorem aCovers_iff (hc : R.Cur V p) (hnf : ¬ M.Faults c (R.erase p)) (k : RKnown E D V c p q)
    {q' : E.Q} :
    R.ACovers E D V c p q q' ↔ M.ACovers (R.eraseEnv E) D c (R.erase p) q q' :=
  proof_aCovers_iff hc hnf k

/-- **(RA-G), the divergences.** -/
theorem aDivAt_iff (hc : R.Cur V p) (hnf : ¬ M.Faults c (R.erase p)) (k : RKnown E D V c p q)
    {q' : E.Q} :
    R.ADivAt E D V c p q q' ↔ M.ADivAt (R.eraseEnv E) D c (R.erase p) q q' :=
  proof_aDivAt_iff hc hnf k

/-- **(RA-G), the infinite runs.** -/
theorem aInfs_iff (hc : R.Cur V p) (hnf : ¬ M.Faults c (R.erase p)) (k : RKnown E D V c p q) :
    R.AInfs E D V c p q ↔ M.AInfs (R.eraseEnv E) D c (R.erase p) q :=
  ⟨fun h => h.erase hc hnf, fun h =>
    sim_lift.inf (R := LRel R E) (v := (D, V, c, p, q)) ⟨erel_refl hc hnf, k⟩ h⟩

end Shows

end Over

end RAV

end SSA
