module

public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolSync.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolUntil.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolStuck.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidInv.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolValidLe.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolHoles.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolWeak.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLeR.lean
   Revision 1df3cb17934d33043540b19d20eeca6dc938c1b3. See docs/ssa/ssa-v2/krishnaswami-run-safety.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

/-! ## The definitions -/

section Def

variable (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))

/-- **The five clauses, of two pools beside `E`**: what `σ` shows beside `E` from `q`, `σ'` shows, and
where `σ` is stuck, `σ'` is. -/
structure PoolLeR (E : Env 𝔸 W Fml X) (D : Finset 𝔸) (σ σ' : Cfg 𝔸 S W Fml X) (q : E.Q) :
    Prop where
  /-- the four clauses -/
  le : PoolLe M sem E D σ σ' q
  /-- the fifth -/
  stuck : ∀ q', StuckAt M sem E D σ q q' → StuckAt M sem E D σ' q q'

/-- **`c ≤ c'` at the part `p`, on runs**, when the names `D` are known, for a thread that may stop
with a part of `Sp`: both are valid on runs with `p`, for any result and for `Sp` at `stop`; what the pool
of `c` shows, the pool of `c'` shows; and where the pool of `c` is stuck, the pool of `c'` is. -/
structure LeR (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D : Finset 𝔸)
    (c c' : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) : Prop where
  /-- `c` is valid on runs -/
  valid : ValidRuns M sem (fun _ => Set.univ) Sp D c p
  /-- `c'` is valid on runs -/
  valid' : ValidRuns M sem (fun _ => Set.univ) Sp D c' p
  /-- the four clauses -/
  shows : ShowsLeS M sem Sp D c c' p
  /-- the fifth clause -/
  stuck : ShowsStuckS M sem Sp D c c' p

/-- `c ≤ c'` on runs, for a thread that does not stop. -/
abbrev LeRet (D : Finset 𝔸) (c c' : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) : Prop :=
  LeR M sem (fun _ => ∅) D c c' p

/-- `c ≃ c'` on runs: the order both ways. -/
def EquivR (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D : Finset 𝔸)
    (c c' : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) : Prop :=
  LeR M sem Sp D c c' p ∧ LeR M sem Sp D c' c p

/-- `c ≃ c'` on runs, for a thread that does not stop. -/
abbrev EquivRet (D : Finset 𝔸) (c c' : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) : Prop :=
  EquivR M sem (fun _ => ∅) D c c' p

end Def

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D D' : Finset 𝔸}
  {c c' c'' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-! ## Two pools -/

namespace PoolLeR

variable {E : Env 𝔸 W Fml X} {σ σ' σ'' : Cfg 𝔸 S W Fml X} {q : E.Q}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem refl (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X) (q : E.Q) : PoolLeR M sem E D σ σ q :=
  ⟨PoolLe.refl D σ q, fun _ h => h⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem trans (h : PoolLeR M sem E D σ σ' q) (h' : PoolLeR M sem E D σ' σ'' q) :
    PoolLeR M sem E D σ σ'' q :=
  ⟨h.le.trans h'.le, fun q' hs => h'.stuck q' (h.stuck q' hs)⟩

end PoolLeR

/-! ## The order -/

namespace LeR

/-- A tree that is valid on runs is below itself. -/
theorem refl (h : ValidRuns M sem (fun _ => Set.univ) Sp D c p) : LeR M sem Sp D c c p :=
  ⟨h, h, ShowsLeS.refl Sp D c p, ShowsStuckS.refl Sp D c p⟩

theorem trans (h : LeR M sem Sp D c c' p) (h' : LeR M sem Sp D c' c'' p) :
    LeR M sem Sp D c c'' p :=
  ⟨h.valid, h'.valid', h.shows.trans h'.shows, h.stuck.trans h'.stuck⟩

/-- The order when some names are known gives the order when more are. -/
theorem mono (h : LeR M sem Sp D c c' p) (hD : D ⊆ D') : LeR M sem Sp D' c c' p :=
  ⟨h.valid.mono hD, h.valid'.mono hD, h.shows.mono hD, h.stuck.mono hD⟩

/-- The order for a thread that may stop with a part of `Sp` gives the order for one that may stop
with more. -/
theorem stop_mono (h : LeR M sem Sp D c c' p) (hS : ∀ D, Sp D ⊆ Sp' D) :
    LeR M sem Sp' D c c' p :=
  ⟨h.valid.conseq (fun _ => subset_rfl) hS, h.valid'.conseq (fun _ => subset_rfl) hS,
    h.shows.stop_mono hS,
    fun E _ D₁ q t T o hD hK hSt => h.stuck E D₁ q t T o hD hK (hSt.mono hS)⟩

/-- **From the order of `LeSRev`.**  If `c ≤ c'` there, and the pool of `c'` is stuck where the pool of `c` is,
then `c ≤ c'` on runs: (S) gives (R). -/
theorem of_leS (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) (h : LeSRev M sem Sp D c c' p)
    (hst : ShowsStuckS M sem Sp D c c' p) : LeR M sem Sp D c c' p :=
  ⟨h.safe.validRuns (fun _ _ _ => subset_rfl) hSp,
    h.safe'.validRuns (fun _ _ _ => subset_rfl) hSp, h.shows, hst⟩

/-- **To the order of `LeSRev`**, for two trees that are (S)-safe. -/
theorem leS (h : LeR M sem Sp D c c' p) (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D c p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D c' p) : LeSRev M sem Sp D c c' p :=
  ⟨hs, hs', h.shows⟩

/-- **The order is the five clauses of the pools of one thread**, beside every environment with
names that the pool fits, from a state whose names are known. -/
theorem poolLeR_one (h : LeR M sem Sp D c c' p) (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q]
    {D₁ : Finset 𝔸} {q : E.Q} {t : 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml} (hD : D ⊆ D₁)
    (hK : Start E D₁ T t p o q) (hS : StopOk sem Sp o)
    (hF : Fits sem (Cfg.one T t c p o) (E.part q)) :
    PoolLeR M sem E D₁ (Cfg.one T t c p o) (Cfg.one T t c' p o) q :=
  ⟨showsLeS_iff.1 h.shows E D₁ q t T o hD hK hS hF, h.stuck E D₁ q t T o hD hK hS hF⟩

/-- **(P3), with five clauses.**  If `c ≤ c'` on runs at `p`, a pool with the thread `t` at `c` with the
part `p` is below the pool with `t` at `c'`: if no run of the first beside `E` comes to a fault, and no
run of the second. -/
theorem poolLeR {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] (hW : NomSepAlg.W1 𝔸 W)
    (hM : ∀ a, M.PersAct a) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {s : Finset 𝔸} (h : LeR M sem Sp s c c' p) (hsD : s ⊆ D) {σ : Cfg 𝔸 S W Fml X} {t : 𝔸}
    (ht : σ.pool.val t = some (c, p)) {q : E.Q} (hK : Known E D σ q)
    (hG : Sound M sem E (D, σ, q)) (hG' : Sound M sem E (D, σ.setThr t c' p, q))
    (hSp : StopOk sem Sp (σ.tok.val t)) :
    PoolLeR M sem E D σ (σ.setThr t c' p) q :=
  ⟨h.shows.poolLe hW hM hE hI hsem h.valid'.sup hsD ht hK hG hSp,
    h.shows.replace_stuck hW hM hE hI hsem h.valid'.sup h.stuck hsD ht hK hG hG' hSp⟩

end LeR

end Pool

end SSA
