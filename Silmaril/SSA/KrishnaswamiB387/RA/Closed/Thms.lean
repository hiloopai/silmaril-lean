module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Closed.Thms
public import Silmaril.SSA.KrishnaswamiB387.RA.Forward.Thms
public import Silmaril.SSA.KrishnaswamiB387.RA.SchedNom.Thms
public import Silmaril.SSA.KrishnaswamiB387.RA.Mem.Thms
import Silmaril.Proofs.SSA.KrishnaswamiB387.RA.Closed

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Closed.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped ProdAlg

namespace RAV

open Pool Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {Fml : Type} [Nominal 𝔸 Fml] {X : Type}
  [Nominal 𝔸 X] {R : Over M Mem} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}

/-- A run of the RA pool of `n` steps that exits from a related configuration keeps the frame as
a memory, and it has the outcome of a run whose names avoid `F` and that keeps the frame. -/
theorem RInv.exitsN_avoid (F : Finset 𝔸) :
    ∀ (n : ℕ) (D : Finset 𝔸) (c : St 𝔸 S X × Views 𝔸) (m : Mem) (σ : Cfg 𝔸 S W Fml X)
      (B : Finset 𝔸) (x : X) (m' : Mem),
      RInv R sem t₀ g D c m σ → RPoolExitsN R.MR n c m B x m' →
      ∃ B₁ x₁ m₁, Res.mk B (x, m') = Res.mk B₁ (x₁, m₁) ∧ RPoolExits R.MR c m B₁ x₁ m₁ ∧
        Disjoint B₁ F ∧ ∀ q, Sub q m → Sub (R.erase q) g.1 → Sub q m₁ ∧ Sub q m' :=
  RInv.proof_exitsN_avoid F

/-- **A run of the RA pool that exits keeps the frame as a memory.**  From a related
configuration, each part of the memory over a part of the part `g` of the environment is a
part of the last memory of a run that exits. -/
theorem RInv.exits_sub {c : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸} {x : X}
    (hI : RInv R sem t₀ g D c m σ) (h : RPoolExits R.MR c m B x m') {q : Mem} (hq : Sub q m)
    (hg : Sub (R.erase q) g.1) : Sub q m' := by
  obtain ⟨n, hn⟩ := h.exitsN
  obtain ⟨_, _, _, -, -, -, hsub⟩ := RInv.exitsN_avoid ∅ n D c m σ B x m' hI hn
  exact (hsub q hq hg).2

/-- From a related configuration, a run of the RA pool that exits has the outcome of a run whose
names avoid `F` and that keeps the frame as a memory.  The run is the one given, with the names
of each step moved away from the names known. -/
theorem RInv.exits_avoid {c : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸} {x : X}
    (hI : RInv R sem t₀ g D c m σ) (h : RPoolExits R.MR c m B x m') (F : Finset 𝔸) :
    ∃ B₁ x₁ m₁, Res.mk B (x, m') = Res.mk B₁ (x₁, m₁) ∧ RPoolExits R.MR c m B₁ x₁ m₁ ∧
      Disjoint B₁ F ∧ ∀ q, Sub q m → Sub (R.erase q) g.1 → Sub q m₁ :=
  RInv.proof_exits_avoid hI h F

variable [Nonempty Fml] {c : Tree (thrSigF 𝔸 Fml S).R X} {h : W} {m : Mem} {V : RA.View 𝔸}

omit [Nonempty Fml] in
/-- The invariant of a safe closed program, from `p · g` at a view that is current for `p`: the
part of the environment is the erasure of `g`. -/
theorem safeRet_rinv {p g : Mem} (hs : SafeRetRev M sem D c ((R.erase p, emp) : Part 𝔸 W Fml))
    (hj : Join p g m) (hcur : R.Cur V p) (t₀ : 𝔸) :
    RInv R sem t₀ ((R.erase g, emp) : Part 𝔸 W Fml) (insert t₀ D)
      (St.init (Tree.forget c), Views.init V) m
      (Cfg.closed t₀ c ((R.erase p, emp) : Part 𝔸 W Fml)) :=
  proof_safeRet_rinv hs hj hcur t₀

omit [Nonempty Fml] in
/-- **A run of a safe closed program that exits keeps the frame as a memory.**  From `p · g` at a
view that is current for `p`, with the tree safe with the erasure of `p`: a run of the RA pool
that exits ends in a memory `p' · g`, with the same `g`. -/
theorem safeRet_exits_sub {p g : Mem}
    (hs : SafeRetRev M sem D c ((R.erase p, emp) : Part 𝔸 W Fml)) (hj : Join p g m)
    (hcur : R.Cur V p) {B : Finset 𝔸} {x : X} {m' : Mem}
    (hex : RPoolExits R.MR (St.init (Tree.forget c), Views.init V) m B x m') :
    ∃ p', Join p' g m' := by
  obtain ⟨t₀⟩ : Nonempty 𝔸 := inferInstance
  exact (safeRet_rinv hs hj hcur t₀).exits_sub hex ⟨p, hj⟩ ⟨emp, join_comm (join_emp _)⟩

omit [Nonempty Fml] in
/-- The same up to the names of the run: the run has the outcome of a run whose names avoid `F`
and that ends in a memory `p' · g`. -/
theorem safeRet_exits_frame {p g : Mem}
    (hs : SafeRetRev M sem D c ((R.erase p, emp) : Part 𝔸 W Fml)) (hj : Join p g m)
    (hcur : R.Cur V p) {B : Finset 𝔸} {x : X} {m' : Mem}
    (hex : RPoolExits R.MR (St.init (Tree.forget c), Views.init V) m B x m') (F : Finset 𝔸) :
    ∃ B₁ x₁ p' m₁, Res.mk B (x, m') = Res.mk B₁ (x₁, m₁) ∧
      RPoolExits R.MR (St.init (Tree.forget c), Views.init V) m B₁ x₁ m₁ ∧ Disjoint B₁ F ∧
      Join p' g m₁ :=
  proof_safeRet_exits_frame hs hj hcur hex F

end RAV

end SSA
