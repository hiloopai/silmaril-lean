module

public import Silmaril.SSA.KrishnaswamiB387.RA.Closed.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.Forward.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.SchedNom.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.Sched.Thms
import Silmaril.Proofs.SSA.Krishnaswami9BA.RA.Closed

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Closed.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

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

/-- **The end of a run, in a related configuration whose pool is good for `Qr` and has the main
thread.**  The memory is `pm · f`, where `pm` is the part of the main thread: its view is current
for `pm`, the result with the erasure of `pm` is in the postcondition of the main thread, and
each part of the memory over a part of the part `g` of the environment is a part of `f`. -/
theorem RInv.done {Qr : 𝔸 → Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {c : St 𝔸 S X × Views 𝔸}
    {m : Mem} (hI : RInv R sem t₀ g D c m σ) (hG : GoodQRev M sem Qr D σ g)
    (hmain : t₀ ∈ σ.pool.dom) {x : X} (hx : c.1.Done x) :
    ∃ (pm f : Mem) (τ : Tok 𝔸 Fml), Join pm f m ∧ R.Cur (c.2.view Thr.main) pm ∧
      (x, ((R.erase pm, τ) : Part 𝔸 W Fml)) ∈ Qr t₀ D ∧
      ∀ q, Sub q m → Sub (R.erase q) g.1 → Sub q f :=
  RInv.proof_done hI hG hmain hx

/-- A run of the RA pool of `n` steps that exits from a related configuration keeps the frame as
a memory, and it has the outcome of a run whose names avoid `F` and that keeps the frame.  If the
pool is good for `Qr` and has the main thread, that run ends as `RInv.done` says. -/
theorem RInv.exitsN_avoid9BA (F : Finset 𝔸) :
    ∀ (n : ℕ) (D : Finset 𝔸) (c : St 𝔸 S X × Views 𝔸) (m : Mem) (σ : Cfg 𝔸 S W Fml X)
      (B : Finset 𝔸) (x : X) (V : RA.View 𝔸) (m' : Mem),
      RInv R sem t₀ g D c m σ → RPoolExitsN9BA R.MR n c m B x V m' →
      ∃ B₁ x₁ V₁ m₁, Res.mk B (x, V, m') = Res.mk B₁ (x₁, V₁, m₁) ∧
        RPoolExitsV R.MR c m B₁ x₁ V₁ m₁ ∧ Disjoint B₁ F ∧
        (∀ q, Sub q m → Sub (R.erase q) g.1 → Sub q m₁ ∧ Sub q m') ∧
        ∀ Qr : 𝔸 → Finset 𝔸 → Set (X × Part 𝔸 W Fml),
          (∀ t D₁ D₂, D₁ ⊆ D₂ → Qr t D₁ ⊆ Qr t D₂) → GoodQRev M sem Qr D σ g →
          t₀ ∈ σ.pool.dom →
          ∃ (D₁ : Finset 𝔸) (pm f : Mem) (τ : Tok 𝔸 Fml), Join pm f m₁ ∧ R.Cur V₁ pm ∧
            (x₁, ((R.erase pm, τ) : Part 𝔸 W Fml)) ∈ Qr t₀ D₁ ∧
            ∀ q, Sub q m₁ → Sub (R.erase q) g.1 → Sub q f :=
  RInv.proof_exitsN_avoid9BA F

/-- **A run of the RA pool that exits, up to its names.**  From a related configuration, a run
that exits with the view `V` of the main thread has the outcome of a run whose names avoid `F`,
that keeps the frame as a memory, and that ends as `RInv.done` says if the pool is good for `Qr`
and has the main thread.  The run is the one given, with the names of each step moved away from
the names known. -/
theorem RInv.exits_avoid9BA {c : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸} {x : X}
    {V : RA.View 𝔸} (hI : RInv R sem t₀ g D c m σ) (h : RPoolExitsV R.MR c m B x V m')
    (F : Finset 𝔸) :
    ∃ B₁ x₁ V₁ m₁, Res.mk B (x, V, m') = Res.mk B₁ (x₁, V₁, m₁) ∧
      RPoolExitsV R.MR c m B₁ x₁ V₁ m₁ ∧ Disjoint B₁ F ∧
      (∀ q, Sub q m → Sub (R.erase q) g.1 → Sub q m₁) ∧
      ∀ Qr : 𝔸 → Finset 𝔸 → Set (X × Part 𝔸 W Fml),
        (∀ t D₁ D₂, D₁ ⊆ D₂ → Qr t D₁ ⊆ Qr t D₂) → GoodQRev M sem Qr D σ g → t₀ ∈ σ.pool.dom →
        ∃ (D₁ : Finset 𝔸) (pm f : Mem) (τ : Tok 𝔸 Fml), Join pm f m₁ ∧ R.Cur V₁ pm ∧
          (x₁, ((R.erase pm, τ) : Part 𝔸 W Fml)) ∈ Qr t₀ D₁ ∧
          ∀ q, Sub q m₁ → Sub (R.erase q) g.1 → Sub q f :=
  RInv.proof_exits_avoid9BA hI h F

variable [Nonempty Fml] {c : Tree (thrSigF 𝔸 Fml S).R X} {h : W} {m : Mem} {V : RA.View 𝔸}

omit [Nonempty Fml] in
/-- **A run of a safe closed program that exits, with the view and the part of the main thread.**
From `p · g` at a view `V` that is current for `p`, with the tree safe with the erasure of `p`
for the postcondition `𝒬`: a run of the RA pool that exits has the outcome `νB₁. (x₁, V₁, m₁)` of
a run whose names avoid `F`, where `m₁` is `(pm · r) · g` with the same `g`, the view `V₁` of the
main thread is above `V` and current for the part `pm` of the main thread, and the result with
the erasure of `pm` is in `𝒬`. -/
theorem safeD_exits_main {𝒬 : Set (X × Part 𝔸 W Fml)} {p g : Mem}
    (hs : M.SafeDRev sem (fun _ => 𝒬) (fun _ => ∅) D c ((R.erase p, emp) : Part 𝔸 W Fml))
    (hj : Join p g m) (hcur : R.Cur V p) {B : Finset 𝔸} {x : X} {V' : RA.View 𝔸} {m' : Mem}
    (hex : RPoolExitsV R.MR (St.init (Tree.forget c), Views.init V) m B x V' m')
    (F : Finset 𝔸) :
    ∃ (B₁ : Finset 𝔸) (x₁ : X) (V₁ : RA.View 𝔸) (pm r p' m₁ : Mem) (τ : Tok 𝔸 Fml),
      Res.mk B (x, V', m') = Res.mk B₁ (x₁, V₁, m₁) ∧ Disjoint B₁ F ∧ Join p' g m₁ ∧
      Join pm r p' ∧ V ≤ V₁ ∧ R.Cur V₁ pm ∧ (x₁, ((R.erase pm, τ) : Part 𝔸 W Fml)) ∈ 𝒬 :=
  proof_safeD_exits_main hs hj hcur hex F

end RAV

end SSA
