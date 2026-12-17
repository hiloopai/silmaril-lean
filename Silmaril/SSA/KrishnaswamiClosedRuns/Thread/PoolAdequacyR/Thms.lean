module

public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolAdequacyR.Defs
public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolHolesRuns.Thms
public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolAdequacy.Thms
public import Silmaril.SSA.KrishnaswamiPoolContexts.Thread.PoolAdequacyR.Thms
import Silmaril.Proofs.SSA.KrishnaswamiClosedRuns.Thread.PoolAdequacyR

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolAdequacyR.lean
   Revision 990f4482dfe327f5a27021e26ae4f34469b577f9. See NOTICES/KrishnaswamiSSA/README.md. -/

public section

universe u

namespace SSA.V4b3f8f5b

open Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

/-- Recover the original outcomes by dropping the possible deadlock and preserving fault. -/
theorem Machine.out_eq_map_outPlus {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    (M : Machine 𝔸 S W) {X : Type u} [Nominal 𝔸 X] (c : Tree S.R X) (w : W) :
    M.out c w = (M.outPlus c w).map fun O => {r | some r ∈ O} :=
  Machine.proof_out_eq_map_outPlus M c w

namespace SC.Pool

open SSA.SC.Pool (validRuns_not_faults diverges_closed_iff_divAt_runs
  blocked_of_stuckAt_closed_runs stuckAt_of_blocked_closed_runs)

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D : Finset 𝔸} {w : W} {c c' : Tree (thrSigF 𝔸 Fml S).R X}

/-- At a fitting named start, every nominal exit of the lower tree occurs for the upper tree. -/
theorem LeR.exitsTo_closed_runs (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml} (hle : LeRet M sem D c c' k)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (ht₀ : t₀ ∈ D) (hg : supp g ⊆ D) (hk : supp k ⊆ D) {o : Res 𝔸 (X × W)}
    (ho : M.withSched.ExitsTo (run (St.init (Tree.forget c))) w o) :
    M.withSched.ExitsTo (run (St.init (Tree.forget c'))) w o :=
  LeR.proof_exitsTo_closed_runs hW hE hI hle hF ht₀ hg hk ho

/-- Possible divergence transfers at a fitting named start. No name-invention law is needed. -/
theorem LeR.diverges_closed_runs (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml} (hle : LeRet M sem D c c' k)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (ht₀ : t₀ ∈ D) (hg : supp g ⊆ D) (hk : supp k ⊆ D)
    (hd : M.withSched.Diverges (run (St.init (Tree.forget c))) w) :
    M.withSched.Diverges (run (St.init (Tree.forget c'))) w :=
  LeR.proof_diverges_closed_runs hW hE hle hF ht₀ hg hk hd

/-- Possible scheduler deadlock transfers if no base action returns an empty success set. -/
theorem LeR.blocked_closed_runs (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hnb : ∀ a w, M.step a w ≠ some ∅)
    {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml} (hle : LeRet M sem D c c' k)
    (hF : FitsAt sem (Cfg.one ⟨FMap.empty, FMap.empty⟩ t₀ c k none) g (w, τ))
    (ht₀ : t₀ ∈ D) (hg : supp g ⊆ D) (hk : supp k ⊆ D)
    (hb : M.withSched.Blocked (run (St.init (Tree.forget c))) w) :
    M.withSched.Blocked (run (St.init (Tree.forget c'))) w :=
  LeR.proof_blocked_closed_runs hW hE hnb hle hF ht₀ hg hk hb

/-- Both ordinary observations are fault-free. The lower one is included in the upper one. -/
theorem LeRet.out_closed_runs (hE : M.Equivariant) (hI : M.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    {h g₀ : W} (hle : LeRet M sem D c c' ((h, emp) : Part 𝔸 W Fml)) (hh : supp h ⊆ D)
    (hg : supp g₀ ⊆ D) (hj : Join h g₀ w) :
    ∃ O O', M.withSched.out (run (St.init (Tree.forget c))) w = some O ∧
      M.withSched.out (run (St.init (Tree.forget c'))) w = some O' ∧ O ⊆ O' :=
  LeRet.proof_out_closed_runs hE hI hW1 hle hh hg hj

/-- Under I0 the fault-free inclusion also covers possible joint deadlock. -/
theorem LeRet.outPlus_closed_runs (hE : M.Equivariant) (hI : M.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hnb : ∀ a w, M.step a w ≠ some ∅) {h g₀ : W}
    (hle : LeRet M sem D c c' ((h, emp) : Part 𝔸 W Fml)) (hh : supp h ⊆ D) (hg : supp g₀ ⊆ D)
    (hj : Join h g₀ w) :
    OutLe (M.withSched.outPlus (run (St.init (Tree.forget c))) w)
      (M.withSched.outPlus (run (St.init (Tree.forget c'))) w) :=
  LeRet.proof_outPlus_closed_runs hE hI hW1 hnb hle hh hg hj

/-- Mutual refinement gives equal extended outcomes and excludes a scheduler fault. -/
theorem EquivRet.outPlus_closed_runs (hE : M.Equivariant) (hI : M.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hnb : ∀ a w, M.step a w ≠ some ∅) {h g₀ : W}
    (heq : EquivRet M sem D c c' ((h, emp) : Part 𝔸 W Fml)) (hh : supp h ⊆ D) (hg : supp g₀ ⊆ D)
    (hj : Join h g₀ w) :
    M.withSched.outPlus (run (St.init (Tree.forget c))) w =
        M.withSched.outPlus (run (St.init (Tree.forget c'))) w ∧
      ¬ M.withSched.Faults (run (St.init (Tree.forget c))) w :=
  EquivRet.proof_outPlus_closed_runs hE hI hW1 hnb heq hh hg hj

/-- Recover the stage 1 inclusion. The two threadwise safety premises are unused. -/
theorem LeRet.outPlus_closed [Nonempty Fml] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hnb : ∀ a w, M.step a w ≠ some ∅) {h g₀ : W}
    (hle : LeRet M sem D c c' ((h, emp) : Part 𝔸 W Fml))
    (hs : SafeRetRev M sem D c ((h, emp) : Part 𝔸 W Fml))
    (hs' : SafeRetRev M sem D c' ((h, emp) : Part 𝔸 W Fml)) (hh : supp h ⊆ D) (hg : supp g₀ ⊆ D)
    (hj : Join h g₀ w) :
    OutLe (M.withSched.outPlus (run (St.init (Tree.forget c))) w)
      (M.withSched.outPlus (run (St.init (Tree.forget c'))) w) := by
  have _ := hs
  have _ := hs'
  exact LeRet.outPlus_closed_runs hE hI hW1 hnb hle hh hg hj

/-- Recover the stage 1 equality. The two threadwise safety premises are unused. -/
theorem EquivRet.outPlus_closed [Nonempty Fml] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hnb : ∀ a w, M.step a w ≠ some ∅) {h g₀ : W}
    (heq : EquivRet M sem D c c' ((h, emp) : Part 𝔸 W Fml))
    (hs : SafeRetRev M sem D c ((h, emp) : Part 𝔸 W Fml))
    (hs' : SafeRetRev M sem D c' ((h, emp) : Part 𝔸 W Fml)) (hh : supp h ⊆ D) (hg : supp g₀ ⊆ D)
    (hj : Join h g₀ w) :
    M.withSched.outPlus (run (St.init (Tree.forget c))) w =
        M.withSched.outPlus (run (St.init (Tree.forget c'))) w ∧
      ¬ M.withSched.Faults (run (St.init (Tree.forget c))) w := by
  have _ := hs
  have _ := hs'
  exact EquivRet.outPlus_closed_runs hE hI hW1 hnb heq hh hg hj

/-! ## Programs with holes -/

section Holes

variable {H : ActSig.{u}} [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)]

variable {ty : HoleTy 𝔸 W Fml H} {sr : Finset 𝔸} {r r' : Fill 𝔸 S Fml H}

/-- (P6) Pointwise run refinement of typed fillings gives contextual inclusion. -/
theorem Fill.ctxLeR_runs (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent) (hnb : ∀ a w, M.step a w ≠ some ∅)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hr : Fill.HasRuns M sem ty sr r) (hr' : Fill.HasRuns M sem ty sr r')
    (hle : Fill.LeR M sem ty sr r r') : Fill.CtxLeRuns M sem ty sr r r' :=
  ⟨hr, hr', fun _ _ _ _ _ _ _ _ hΦ hs hh hg hj =>
    LeRet.outPlus_closed_runs hE hI hW hnb (HoledRuns.leR hW hM hE hI hsem hr hr' hle hΦ hs)
      hh hg hj⟩

/-- (P6) Mutually refining typed fillings agree in every closing test on runs. -/
theorem Fill.ctxEqR_runs (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent) (hnb : ∀ a w, M.step a w ≠ some ∅)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hr : Fill.HasRuns M sem ty sr r) (hr' : Fill.HasRuns M sem ty sr r')
    (heq : Fill.EquivR M sem ty sr r r') : Fill.CtxEqRuns M sem ty sr r r' :=
  ⟨hr, hr', fun _ _ _ _ _ _ _ _ hΦ hs hh hg hj =>
    (EquivRet.outPlus_closed_runs hE hI hW hnb
      (HoledRuns.equivR hW hM hE hI hsem hr hr' heq hΦ hs) hh hg hj).1⟩

/-- Test the run equality in a program typed threadwise. Neither filling needs that typing. -/
theorem Fill.CtxEqRuns.holed (h : Fill.CtxEqRuns M sem ty sr r r') {X : Type u} [Nominal 𝔸 X]
    {Φ : Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X} {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {D : Finset 𝔸} {h₀ g w : W}
    (hΦ : HoledRev M sem ty Φ Q (fun _ => ∅) D ((h₀, emp) : Part 𝔸 W Fml)) (hs : sr ⊆ D)
    (hh : supp h₀ ⊆ D) (hg : supp g ⊆ D) (hj : Join h₀ g w) :
    M.withSched.outPlus (run (St.init (Tree.forget (Φ r)))) w =
      M.withSched.outPlus (run (St.init (Tree.forget (Φ r')))) w :=
  h.2.2 X Φ (fun _ => Set.univ) D h₀ g w
    (Holed.holedRuns hΦ _ _ (fun _ _ _ => trivial) (fun _ _ _ => subset_rfl) (fun _ => subset_rfl)
      fun _ _ _ => subset_rfl) hs hh hg hj

/-- Forget possible blocking in a closing test, keeping ordinary outcomes. -/
theorem Fill.CtxEqRuns.out_eq (h : Fill.CtxEqRuns M sem ty sr r r') {X : Type u} [Nominal 𝔸 X]
    {Φ : Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X} {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {D : Finset 𝔸} {h₀ g w : W}
    (hΦ : HoledRuns M sem ty Φ Q (fun _ => ∅) D ((h₀, emp) : Part 𝔸 W Fml)) (hs : sr ⊆ D)
    (hh : supp h₀ ⊆ D) (hg : supp g ⊆ D) (hj : Join h₀ g w) :
    M.withSched.out (run (St.init (Tree.forget (Φ r)))) w =
      M.withSched.out (run (St.init (Tree.forget (Φ r')))) w := by
  rw [Machine.out_eq_map_outPlus, Machine.out_eq_map_outPlus, h.2.2 X Φ Q D h₀ g w hΦ hs hh hg hj]

/-- Recover stage 1 contextual inclusion given both threadwise filling typings. -/
theorem Fill.CtxLeRuns.ctxLeR (hr : Fill.HasRev M sem ty sr r) (hr' : Fill.HasRev M sem ty sr r')
    (h : Fill.CtxLeRuns M sem ty sr r r') : Fill.CtxLeR M sem ty sr r r' :=
  Fill.CtxLeRuns.proof_ctxLeR hr hr' h

/-- Recover stage 1 contextual equality given both threadwise filling typings. -/
theorem Fill.CtxEqRuns.ctxEqR (hr : Fill.HasRev M sem ty sr r) (hr' : Fill.HasRev M sem ty sr r')
    (h : Fill.CtxEqRuns M sem ty sr r r') : Fill.CtxEqR M sem ty sr r r' :=
  ⟨hr, hr', fun X _ Φ _ D h₀ g w hΦ hs hh hg hj =>
    h.2.2 X Φ (fun _ => Set.univ) D h₀ g w
      (Holed.holedRuns hΦ _ _ (fun _ _ _ => trivial) (fun _ _ _ => subset_rfl) (fun _ => subset_rfl)
        fun _ _ _ => subset_rfl) hs hh hg hj⟩

end Holes

end SC.Pool
end SSA.V4b3f8f5b
