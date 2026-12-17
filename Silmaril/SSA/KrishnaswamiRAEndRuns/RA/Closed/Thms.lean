module

public import Silmaril.SSA.KrishnaswamiRAEndRuns.RA.Closed.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRAEndRuns.RA.Closed

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Closed.lean
   Revision ccc6d3b1faa9648dbc227b94780c371d2d76cc27. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace RAV

open _root_.SSA.Pool _root_.SSA.SC.Pool

open Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {Fml : Type} [Nominal 𝔸 Fml] {X : Type}
  [Nominal 𝔸 X] {R : Over M Mem} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}

/-- Exclude a scheduler fault at every finite depth. -/
theorem RInvRuns.not_faultsIn :
    ∀ (n : ℕ) (D : Finset 𝔸) (c : St 𝔸 S X × Views 𝔸) (m : Mem) (σ : Cfg 𝔸 S W Fml X),
      RInvRuns R sem t₀ g D c m σ → ¬ RPoolFaultsIn R.MR n c m :=
  RInvRuns.proof_not_faultsIn

/-- The invariant on runs excludes every reachable RA scheduler fault. -/
theorem RInvRuns.not_faults {c : St 𝔸 S X × Views 𝔸} {m : Mem}
    (hI : RInvRuns R sem t₀ g D c m σ) : ¬ RPoolFaults R.MR c m :=
  RInvRuns.proof_not_faults hI

/-- Erasing the RA scheduler outcomes gives exactly the SC scheduler outcomes. -/
theorem RInvRuns.outR_erase {c : St 𝔸 S X × Views 𝔸} {m : Mem}
    (hI : RInvRuns R sem t₀ g D c m σ) :
    (outR R.MR c m).map (fun O => Option.map R.eraseRun '' O) =
      M.withSched.out (run c.1) (R.erase m) :=
  RInvRuns.proof_outR_erase hI

/-- The per-thread version of `RInvRuns.not_faultsIn`. -/
theorem _root_.SSA.Vccc6d3b1.RAV.RInv.not_faultsIn :
    ∀ (n : ℕ) (D : Finset 𝔸) (c : St 𝔸 S X × Views 𝔸) (m : Mem) (σ : Cfg 𝔸 S W Fml X),
      RInv R sem t₀ g D c m σ → ¬ M.PoolFaults c.1 (R.erase m) → ¬ RPoolFaultsIn R.MR n c m :=
  fun n D c m σ hI _ => RInvRuns.not_faultsIn n D c m σ hI.toRuns

/-- The per-thread version of `RInvRuns.not_faults`. -/
theorem _root_.SSA.Vccc6d3b1.RAV.RInv.not_faults
    {c : St 𝔸 S X × Views 𝔸} {m : Mem} (hI : RInv R sem t₀ g D c m σ)
    (hsc : ¬ M.PoolFaults c.1 (R.erase m)) : ¬ RPoolFaults R.MR c m := by
  have _ := hsc
  exact hI.toRuns.not_faults

/-- The per-thread version of `RInvRuns.outR_erase`. -/
theorem _root_.SSA.Vccc6d3b1.RAV.RInv.outR_erase
    {c : St 𝔸 S X × Views 𝔸} {m : Mem} (hI : RInv R sem t₀ g D c m σ)
    (hsc : ¬ M.PoolFaults c.1 (R.erase m)) :
    (outR R.MR c m).map (fun O => Option.map R.eraseRun '' O) =
      M.withSched.out (run c.1) (R.erase m) :=
  outR_erase_of_not_faults R (hI.not_faults hsc)

/-- Read the main postcondition at a return from thread safety. -/
theorem RDone.good {Qr : 𝔸 → Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {x : X} {V : RA.View 𝔸}
    {m : Mem} (h : RDone R sem g t₀ σ x V m) (hG : GoodQRev M sem Qr D σ g) :
    ∃ (pm f : Mem) (τ : Tok 𝔸 Fml), Join pm f m ∧ R.Cur V pm ∧
      (x, ((R.erase pm, τ) : Part 𝔸 W Fml)) ∈ Qr t₀ D ∧
      ∀ q, Sub q m → Sub (R.erase q) g.1 → Sub q f :=
  RDone.proof_good h hG

/-- Read the main postcondition at a return from validity beside the fixed frame. -/
theorem RDone.valid {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {x : X} {V : RA.View 𝔸} {m : Mem}
    (h : RDone R sem g t₀ σ x V m)
    (hv : Valid M sem (Pool.Env.still X g) Post Sp t₀ (D, σ, PUnit.unit)) :
    ∃ (pm f : Mem) (τ : Tok 𝔸 Fml), Join pm f m ∧ R.Cur V pm ∧
      (x, ((R.erase pm, τ) : Part 𝔸 W Fml)) ∈ Post (D ∪ ∅ ∪ supp (R.erase m)) ∧
      ∀ q, Sub q m → Sub (R.erase q) g.1 → Sub q f :=
  RDone.proof_valid h hv

/-- At a scheduler return, the main thread in the logical pool supplies a current part. -/
theorem RInvRuns.done {c : St 𝔸 S X × Views 𝔸} {m : Mem} (hI : RInvRuns R sem t₀ g D c m σ)
    (hmain : t₀ ∈ σ.pool.dom) {x : X} (hx : c.1.Done x) :
    RDone R sem g t₀ σ x (c.2.view Thr.main) m :=
  RInvRuns.proof_done hI hmain hx

/-- The per-thread version of `RInvRuns.done`. -/
theorem _root_.SSA.Vccc6d3b1.RAV.RInv.done
    {Qr : 𝔸 → Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {c : St 𝔸 S X × Views 𝔸}
    {m : Mem} (hI : RInv R sem t₀ g D c m σ) (hG : GoodQRev M sem Qr D σ g)
    (hmain : t₀ ∈ σ.pool.dom) {x : X} (hx : c.1.Done x) :
    ∃ (pm f : Mem) (τ : Tok 𝔸 Fml), Join pm f m ∧ R.Cur (c.2.view Thr.main) pm ∧
      (x, ((R.erase pm, τ) : Part 𝔸 W Fml)) ∈ Qr t₀ D ∧
      ∀ q, Sub q m → Sub (R.erase q) g.1 → Sub q f :=
  (hI.toRuns.done hmain hx).good hG

/-- Move bound names away from a finite set while tracking the logical run and the frame. -/
theorem RInvRuns.exitsN_avoid (F : Finset 𝔸) :
    ∀ (n : ℕ) (D : Finset 𝔸) (c : St 𝔸 S X × Views 𝔸) (m : Mem) (σ : Cfg 𝔸 S W Fml X)
      (B : Finset 𝔸) (x : X) (V : RA.View 𝔸) (m' : Mem),
      RInvRuns R sem t₀ g D c m σ → RPoolExitsN9BA R.MR n c m B x V m' →
      ∃ B₁ x₁ V₁ m₁, Res.mk B (x, V, m') = Res.mk B₁ (x₁, V₁, m₁) ∧
        RPoolExitsV R.MR c m B₁ x₁ V₁ m₁ ∧ Disjoint B₁ F ∧
        (∀ q, Sub q m → Sub (R.erase q) g.1 → Sub q m₁ ∧ Sub q m') ∧
        (t₀ ∈ σ.pool.dom → ∃ (D₁ : Finset 𝔸) (σ₁ : Cfg 𝔸 S W Fml X),
          PoolFollows M sem g t₀ D σ D₁ σ₁ ∧ RDone R sem g t₀ σ₁ x₁ V₁ m₁) :=
  RInvRuns.proof_exitsN_avoid F

/-- The per-thread version of `RInvRuns.exitsN_avoid`. -/
theorem _root_.SSA.Vccc6d3b1.RAV.RInv.exitsN_avoid
    (F : Finset 𝔸) :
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
  _root_.SSA.Vccc6d3b1.RAV.RInv.proof_exitsN_avoid F

/-- The framed submemory persists in the given exit without any renaming. -/
theorem RInvRuns.exits_sub {c : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸} {x : X}
    (hI : RInvRuns R sem t₀ g D c m σ) (h : RPoolExits R.MR c m B x m') {q : Mem} (hq : Sub q m)
    (hg : Sub (R.erase q) g.1) : Sub q m' :=
  RInvRuns.proof_exits_sub hI h hq hg

/-- The per-thread version of `RInvRuns.exits_sub`. -/
theorem _root_.SSA.Vccc6d3b1.RAV.RInv.exits_sub
    {c : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸} {x : X}
    (hI : RInv R sem t₀ g D c m σ) (h : RPoolExits R.MR c m B x m') {q : Mem} (hq : Sub q m)
    (hg : Sub (R.erase q) g.1) : Sub q m' :=
  hI.toRuns.exits_sub h hq hg

/-- Choose an equivalent fresh exit and follow the main thread through the logical run. -/
theorem RInvRuns.exits_avoid {c : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸} {x : X}
    {V : RA.View 𝔸} (hI : RInvRuns R sem t₀ g D c m σ) (h : RPoolExitsV R.MR c m B x V m')
    (F : Finset 𝔸) :
    ∃ B₁ x₁ V₁ m₁, Res.mk B (x, V, m') = Res.mk B₁ (x₁, V₁, m₁) ∧
      RPoolExitsV R.MR c m B₁ x₁ V₁ m₁ ∧ Disjoint B₁ F ∧
      (∀ q, Sub q m → Sub (R.erase q) g.1 → Sub q m₁) ∧
      (t₀ ∈ σ.pool.dom → ∃ (D₁ : Finset 𝔸) (σ₁ : Cfg 𝔸 S W Fml X),
        PoolFollows M sem g t₀ D σ D₁ σ₁ ∧ RDone R sem g t₀ σ₁ x₁ V₁ m₁) :=
  RInvRuns.proof_exits_avoid hI h F

/-- The per-thread version of `RInvRuns.exits_avoid`. -/
theorem _root_.SSA.Vccc6d3b1.RAV.RInv.exits_avoid
    {c : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸} {x : X}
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
  _root_.SSA.Vccc6d3b1.RAV.RInv.proof_exits_avoid hI h F

variable {c : Tree (thrSigF 𝔸 Fml S).R X} {h : W} {m : Mem} {V : RA.View 𝔸}

/-- Frame a closed SC run and initialize the RA invariant. -/
theorem validRuns_rinv {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {p g : Mem}
    (hs : ValidRuns M sem Q (fun _ => ∅) D c ((R.erase p, emp) : Part 𝔸 W Fml))
    (hD : supp (R.erase p) ⊆ D) (hj : Join p g m) (hcur : R.Cur V p) (t₀ : 𝔸) :
    Valid M sem (Pool.Env.still X ((R.erase g, emp) : Part 𝔸 W Fml)) Q (fun _ => ∅) t₀
        (insert t₀ (D ∪ supp (R.erase g)),
          Cfg.closed t₀ c ((R.erase p, emp) : Part 𝔸 W Fml), PUnit.unit) ∧
      RInvRuns R sem t₀ ((R.erase g, emp) : Part 𝔸 W Fml) (insert t₀ (D ∪ supp (R.erase g)))
        (St.init (Tree.forget c), Views.init V) m
        (Cfg.closed t₀ c ((R.erase p, emp) : Part 𝔸 W Fml)) :=
  proof_validRuns_rinv hs hD hj hcur t₀

/-- SC validity and currency exclude all faults of the closed RA scheduler. -/
theorem validRuns_not_rfaults {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    (hs : ValidRuns M sem Q (fun _ => ∅) D c ((h, emp) : Part 𝔸 W Fml))
    (hh : supp h ⊆ D) (hcur : R.CurAt V h m) :
    ¬ RPoolFaults R.MR (St.init (Tree.forget c), Views.init V) m :=
  proof_validRuns_not_rfaults hs hh hcur

/-- With a current input, the closed outcomes agree after erasing RA memories. -/
theorem validRuns_outR_erase {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    (hs : ValidRuns M sem Q (fun _ => ∅) D c ((h, emp) : Part 𝔸 W Fml))
    (hh : supp h ⊆ D) (hcur : R.CurAt V h m) :
    (outR R.MR (St.init (Tree.forget c), Views.init V) m).map
        (fun O => Option.map R.eraseRun '' O) =
      M.withSched.out (run (St.init (Tree.forget c))) (R.erase m) :=
  proof_validRuns_outR_erase hs hh hcur

/-- The exact incoming frame splits off from each original exit memory. -/
theorem validRuns_exits_sub {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {p g : Mem}
    (hs : ValidRuns M sem Q (fun _ => ∅) D c ((R.erase p, emp) : Part 𝔸 W Fml))
    (hD : supp (R.erase p) ⊆ D) (hj : Join p g m) (hcur : R.Cur V p) {B : Finset 𝔸} {x : X}
    {m' : Mem} (hex : RPoolExits R.MR (St.init (Tree.forget c), Views.init V) m B x m') :
    ∃ p', Join p' g m' :=
  proof_validRuns_exits_sub hs hD hj hcur hex

/-- A fresh representative satisfies the main postcondition at a current, increased view. -/
theorem validRuns_exits_main {𝒬 : Set (X × Part 𝔸 W Fml)} {p g : Mem}
    (hs : ValidRuns M sem (fun _ => 𝒬) (fun _ => ∅) D c ((R.erase p, emp) : Part 𝔸 W Fml))
    (hD : supp (R.erase p) ⊆ D) (hj : Join p g m) (hcur : R.Cur V p) {B : Finset 𝔸} {x : X}
    {V' : RA.View 𝔸} {m' : Mem}
    (hex : RPoolExitsV R.MR (St.init (Tree.forget c), Views.init V) m B x V' m')
    (F : Finset 𝔸) :
    ∃ (B₁ : Finset 𝔸) (x₁ : X) (V₁ : RA.View 𝔸) (pm r p' m₁ : Mem) (τ : Tok 𝔸 Fml),
      Res.mk B (x, V', m') = Res.mk B₁ (x₁, V₁, m₁) ∧ Disjoint B₁ F ∧ Join p' g m₁ ∧
      Join pm r p' ∧ V ≤ V₁ ∧ R.Cur V₁ pm ∧ (x₁, ((R.erase pm, τ) : Part 𝔸 W Fml)) ∈ 𝒬 :=
  proof_validRuns_exits_main hs hD hj hcur hex F

end RAV

end SSA
