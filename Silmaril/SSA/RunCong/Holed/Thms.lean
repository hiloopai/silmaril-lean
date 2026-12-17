module

public import Silmaril.SSA.RunCong.Holed.Defs
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqPoolHoles.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.SafetyRuns.Thms
public import Silmaril.SSA.RunCong.Interface.Thms
import Silmaril.Proofs.SSA.RunCong.Holed.Validity
import Silmaril.Proofs.SSA.RunCong.Holed.Comparison

/-!
# Substitution into programs typed on runs

Neel Krishnaswami, *ssa-v2*, `notes/concurrent/refinement.md` §4.15, row 6,
at `212a869c4e9041f8e76f2ae708ad5dfabe25f039`. Silmaril proofs,
17 December 2026. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 W Fml X : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {p : Part 𝔸 W Fml}

/-- Under W1, every observed result satisfies the return post at *all* larger
sets of known names. The stop post, initial knowledge and tree stay fixed. -/
theorem ValidRuns.stablePost (hW : NomSepAlg.W1 𝔸 W) {c : Tree (thrSigF 𝔸 Fml S).R X}
    (h : ValidRuns M sem Q Sp D c p) :
    ValidRuns M sem (RunCong.Holed.stablePost Q) Sp D c p :=
  RunCong.Holed.Proofs.stable hW h

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))

include hW hM hE hI hsem

/-- Loop validity with arbitrary indexed exit, invariant and stop posts.
On each return the declared exit post already holds at every larger index. -/
theorem ValidRuns.dagger_of_body {A : Type u} [Nominal 𝔸 A] {a : A} {sd : Finset 𝔸}
    {c : A → Tree (thrSigF 𝔸 Fml S).R (X ⊕ A)}
    {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}
    (hs : FunSupports (↑sd : Set 𝔸) c)
    (hc : ∀ K a r, sd ⊆ K →
      Supports (↑K : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, r) ∈ J K →
      ValidRuns M sem (fun L => sumPost (Q L) (J L)) Sp K (c a) r)
    (hsd : sd ⊆ D) (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ J D) :
    ValidRuns M sem Q Sp D (Tree.dagger c a) p :=
  RunCong.Holed.Proofs.dagger hW hM hE hI hsem hs hc hsd ha hm

variable {H : ActSig.{u}} [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)]
  {ty : HoleTy 𝔸 W Fml H} {sr : Finset 𝔸} {r : Fill 𝔸 S Fml H}
  {Φ : Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X}

/-- A filling with the declared types gives the exact two posts of the program
at every part in the judgment. The names supporting the filling must be known. -/
theorem HoledRuns.validRuns (hr : Fill.HasRuns M sem ty sr r) (h : HoledRuns M sem ty Φ Q Sp D p)
    (hsr : sr ⊆ D) : ValidRuns M sem Q Sp D (Φ r) p :=
  RunCong.Holed.Proofs.validRuns hW hM hE hI hsem hr h hsr

variable {r' : Fill 𝔸 S Fml H}

/-- (P4) on runs. Pointwise refinement of typed fillings is preserved in
every program of the grammar, at its declared stop post. -/
theorem HoledRuns.leR_runs (hr : Fill.HasRuns M sem ty sr r) (hr' : Fill.HasRuns M sem ty sr r')
    (hle : Fill.LeR M sem ty sr r r') (h : HoledRuns M sem ty Φ Q Sp D p) (hsr : sr ⊆ D) :
    LeR M sem Sp D (Φ r) (Φ r') p :=
  RunCong.Holed.Proofs.leR hW hM hE hI hsem hr hr' hle h hsr

/-- Substitution also holds at any larger stop post, including a nonmonotone one. -/
theorem HoledRuns.leR_above_runs (hr : Fill.HasRuns M sem ty sr r) (hr' : Fill.HasRuns M sem ty sr r')
    (hle : Fill.LeR M sem ty sr r r') (h : HoledRuns M sem ty Φ Q Sp D p) (hsr : sr ⊆ D)
    (Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)) (hS : ∀ K, Sp K ⊆ Sp' K) :
    LeR M sem Sp' D (Φ r) (Φ r') p :=
  (HoledRuns.leR_runs hW hM hE hI hsem hr hr' hle h hsr).stop_mono hS

/-- (P4) for mutual refinement, with the five observations in both directions. -/
theorem HoledRuns.equivR_runs (hr : Fill.HasRuns M sem ty sr r) (hr' : Fill.HasRuns M sem ty sr r')
    (heq : Fill.EquivR M sem ty sr r r') (h : HoledRuns M sem ty Φ Q Sp D p) (hsr : sr ⊆ D) :
    EquivR M sem Sp D (Φ r) (Φ r') p :=
  ⟨HoledRuns.leR_runs hW hM hE hI hsem hr hr' (fun k γ K b s a q m => (heq k γ K b s a q m).1) h hsr,
    HoledRuns.leR_runs hW hM hE hI hsem hr' hr (fun k γ K b s a q m => (heq k γ K b s a q m).2) h hsr⟩

end SSA.Pool

namespace SSA.Designated.Ref

open _root_.SSA.Ref _root_.SSA.Designated.SC Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg}
  {P : CAssn T Γ}

/-- A region valid in partial SC gives a filling with empty support.
The argument supplies the environment and the incoming obligation token. -/
theorem SafeRel.ValidReg.has_runs (h : (scRuns T).ValidReg L r P) :
    Pool.Fill.HasRuns I.Mt T.sem (regTy L P) ∅ (regFill r) :=
  ⟨regFill_supports r, fun _ γo D p _ hγ hp hm =>
    (scRuns_validReg.mp h) γo.1 (p, γo.2) hm D (supp_env_subset hγ) hp⟩

private theorem supp_arg {γ : I.env Γ} {D : Finset 𝔸} (o : Obs) (h : supp γ ⊆ D) :
    supp (γ, o) ⊆ D := by
  simpa only [supp_prod, Obs.supp_eq, Finset.union_empty] using h

/-- The obligation token carries no names, so the hole test is also sufficient. -/
theorem regFill_hasRuns_iff :
    Pool.Fill.HasRuns I.Mt T.sem (regTy L P) ∅ (regFill r) ↔ (scRuns T).ValidReg L r P :=
  ⟨fun h γ q hm D hγ hp => h.2 PUnit.unit (γ, q.2) D q.1 (Finset.empty_subset D)
    (supp_arg q.2 hγ) hp hm,
    SafeRel.ValidReg.has_runs⟩

variable {r' : CTm T Γ ξ l .reg}

/-- Convert a pointwise order of region denotations into the existing order of fillings. -/
theorem _root_.SSA.RunEffects.RegLe.leR_runs (h : RunEffects.RegLe r r' P) :
    Pool.Fill.LeR I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  fun _ γo D p _ hγ hp hm => h γo.1 (p, γo.2) hm D (supp_env_subset hγ) hp

/-- Comparison at the region hole is exactly comparison at the precondition. -/
theorem regFill_leR_iff :
    Pool.Fill.LeR I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') ↔ RunEffects.RegLe r r' P :=
  ⟨fun h γ q hm D hγ hp => h PUnit.unit (γ, q.2) D q.1 (Finset.empty_subset D)
    (supp_arg q.2 hγ) hp hm,
    RunEffects.RegLe.leR_runs⟩

/-- Substitution of regions in a run-typed program. Only the upper region
needs a typing premise: the region post ignores the knowledge index, so
its partial validity descends along the given refinement. -/
theorem _root_.SSA.RunEffects.RegLe.holed_runs (hle : RunEffects.RegLe r r' P)
    (hw : NomSepAlg.W1 𝔸 W) (hm : ∀ a, I.Mt.PersAct a) (he : I.Mt.Equivariant) (hi : I.Mt.NoInvent)
    (hv : (scRuns T).ValidReg L r' P) {X : Type} [Nominal 𝔸 X]
    {Φ : Pool.Fill 𝔸 I.sig T.Fml (regHoles I Γ l) → T.Tr X}
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)}
    {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    (h : Pool.HoledRuns I.Mt T.sem (regTy L P) Φ Q Sp D p) :
    Pool.LeR I.Mt T.sem Sp D (Φ (regFill r)) (Φ (regFill r')) p :=
  h.leR_runs hw hm he hi T.sem_smul (SafeRel.ValidReg.sub_le (scRuns_sub_leRet hw) hle hv).has_runs
    hv.has_runs hle.leR_runs (Finset.empty_subset D)

/-- A region equation on runs gives the same typed pool relation in every
program of the grammar, including its return post and its stop post. -/
theorem _root_.SSA.Designated.SC.PoolRelRuns.Reg.holed_runs (e : PoolRelRuns.Reg L r r' P)
    (hw : NomSepAlg.W1 𝔸 W) (hm : ∀ a, I.Mt.PersAct a) (he : I.Mt.Equivariant) (hi : I.Mt.NoInvent)
    {X : Type} [Nominal 𝔸 X] {Φ : Pool.Fill 𝔸 I.sig T.Fml (regHoles I Γ l) → T.Tr X}
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)}
    {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    (h : Pool.HoledRuns I.Mt T.sem (regTy L P) Φ Q Sp D p) :
    PoolRelRuns T Q Sp D (Φ (regFill r)) (Φ (regFill r')) p :=
  ⟨h.validRuns hw hm he hi T.sem_smul e.valid.has_runs (Finset.empty_subset D),
    h.validRuns hw hm he hi T.sem_smul e.symm.valid.has_runs (Finset.empty_subset D),
    e.le.holed_runs hw hm he hi e.symm.valid h, e.symm.le.holed_runs hw hm he hi e.valid h⟩

end SSA.Designated.Ref
