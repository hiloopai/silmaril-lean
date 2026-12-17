module

public import Silmaril.SSA.KrishnaswamiPEKnown.Thread.PoolSidesPEKnown.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPEKnown.Thread.PoolSidesPEGiven.Runs
import Silmaril.Proofs.SSA.KrishnaswamiPEKnown.Thread.PoolSidesPEGiven.Crossing
import Silmaril.Proofs.SSA.KrishnaswamiPEKnown.Thread.PoolSidesPEGiven.Receipt

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSidesPEGiven.lean
   Revision eacde6ef2bf24484bb990e54ee63f9546111c73c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Veacde6ef.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.Vc314fd3e.SC.Pool
open _root_.SSA.V710257e1.SC.Pool (SafeActs)
open _root_.SSA.SC.Pool.Script (Mv)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

theorem sdCut.reach_sdSys {L : SSA.Pool.Env 𝔸 W Fml X} {π : FinPerm 𝔸}
    {v w : (Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) × Finset 𝔸 × Finset 𝔸}
    (h : (sdCut M sem L π).Reach v w) : (sdSys M sem L).Reach v w :=
  sdCut.proof_reach_sdSys h

theorem sdSys.reach_sys {L : SSA.Pool.Env 𝔸 W Fml X}
    {v w : (Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) × Finset 𝔸 × Finset 𝔸}
    (h : (sdSys M sem L).Reach v w) : (sys M sem L).Reach v.1 w.1 :=
  sdSys.proof_reach_sys h

/-- Along a run the names known grow. -/
theorem sys_reach_mono {L : SSA.Pool.Env 𝔸 W Fml X} {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q}
    (h : (sys M sem L).Reach s s') : s.1 ⊆ s'.1 :=
  proof_sys_reach_mono h

/-- Along a run the pool fits. -/
theorem sys_reach_fits {L : SSA.Pool.Env 𝔸 W Fml X} {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q}
    (h : (sys M sem L).Reach s s') (hF : Fits sem s.2.1 (L.part s.2.2)) :
    Fits sem s'.2.1 (L.part s'.2.2) :=
  proof_sys_reach_fits h hF

/-- A run of a pool that is valid on runs has threads that do not fault at an action of the model
from their part alone. -/
theorem OkAt.safeActs {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {t : 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} (h : OkAt M sem Post Sp t D σ) :
    SafeActs M σ :=
  OkAt.proof_safeActs h

theorem mem_supp_of_swap_ne {A : Type*} [Nominal 𝔸 A] {u u' : 𝔸} {x : A}
    (h : FinPerm.swap u u' • x ≠ x) (hu' : u' ∉ supp (𝔸 := 𝔸) x) : u ∈ supp (𝔸 := 𝔸) x :=
  proof_mem_supp_of_swap_ne h hu'

theorem supp_lk_part {s : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} (h : Supports (↑s : Set 𝔸) σ) {ℓ : 𝔸}
    {e : Fml × LockE (Part 𝔸 W Fml)} (he : σ.lk.val ℓ = some e) : supp (𝔸 := 𝔸) e.2.part ⊆ s :=
  proof_supp_lk_part h he

theorem supp_th_part {s : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} (h : Supports (↑s : Set 𝔸) σ) {a : 𝔸}
    {e : Fml × ThrE (Part 𝔸 W Fml)} (he : σ.th.val a = some e) : supp (𝔸 := 𝔸) e.2.part ⊆ s :=
  proof_supp_th_part h he

/-- **A step that is not in `sdCut`** changes an entry of the side of the environment that keeps a
part that names `u`. -/
theorem cross_step {Q : Type u} {u u' : 𝔸}
    {v v' : (Finset 𝔸 × Cfg 𝔸 S W Fml X × Q) × Finset 𝔸 × Finset 𝔸}
    (hnot : ¬ StepFix (FinPerm.swap u u') v v') (hK : Supports (↑v.1.1 : Set 𝔸) v.1.2.1)
    (hu' : u' ∉ v.1.1) :
    (∃ ℓ, ℓ ∉ v.2.1 ∧ v'.1.2.1.lk.val ℓ ≠ v.1.2.1.lk.val ℓ ∧
        ∃ e, v.1.2.1.lk.val ℓ = some e ∧ u ∈ supp (𝔸 := 𝔸) e.2.part) ∨
      ∃ a, a ∉ v.2.2 ∧ v'.1.2.1.th.val a ≠ v.1.2.1.th.val a ∧
        ∃ e, v.1.2.1.th.val a = some e ∧ u ∈ supp (𝔸 := 𝔸) e.2.part :=
  proof_cross_step hnot hK hu'

/-- **A move that is not in `sdCut`** takes from the side of the pool, and its label gives `u`. -/
theorem cross_move {L : SSA.Pool.Env 𝔸 W Fml X} {u u' : 𝔸}
    {v v' : (Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) × Finset 𝔸 × Finset 𝔸} {acc : Bool}
    (hm : (sdSys M sem L).move v acc v') (hnot : ¬ MoveFix (FinPerm.swap u u') v v')
    (hK : Supports (↑v.1.1 : Set 𝔸) v.1.2.1) (hu' : u' ∉ v.1.1) :
    ∃ (z : Part 𝔸 W Fml) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml X) (q' : L.Q)
      (σ' : Cfg 𝔸 S W Fml X),
      FitsAt sem v.1.2.1 (L.part v.1.2.2) z ∧ L.move v.1.2.2 B N l acc q' ∧
      Move sem v.1.2.1 (L.part v.1.2.2) l σ' (L.part q') ∧ Fits sem σ' (L.part q') ∧
      Disjoint B (v.1.1 ∪ supp z.1) ∧ TakesPool v.2.1 v.2.2 l ∧ u ∈ l.given :=
  proof_cross_move hm hnot hK hu'

/-- **The names of a move that takes from the side of the pool**: it makes no name, the names of its
label are of the part of the environment before or given, and so are those of the part after. -/
theorem Move.probe_names (hW : NomSepAlg.W1 𝔸 W) {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} {PL PT : Finset 𝔸} (h : Move sem σ g l σ' g')
    (hT : TakesPool PL PT l) :
    l.made = ∅ ∧ l.names ⊆ supp (𝔸 := 𝔸) g ∪ l.given ∧ supp (𝔸 := 𝔸) g' ⊆ supp g ∪ l.given :=
  Move.proof_probe_names hW h hT

/-- The labels of a history of moves of a script are those of the records of its state. -/
theorem Script.Gen.lbl_of {G : Finset 𝔸} {H : Set (SHist 𝔸 W Fml X)}
    {q₀ q : (Env.script G H).Q} {x : SHist 𝔸 W Fml X}
    (hg : Script.Gen (Env.script G H) q₀ x q) :
    ∀ r ∈ x.recs, ∃ r₀ ∈ q.recs, r.lbl = r₀.lbl :=
  Script.Gen.proof_lbl_of hg

omit [Infinite 𝔸] in
/-- A support of a history supports its records. -/
theorem SHist.supports_rec {s : Set 𝔸} {x : SHist 𝔸 W Fml X} (hs : Supports s x) {r : SRec 𝔸 W Fml X}
    (hr : r ∈ x.recs) : Supports s r :=
  SHist.proof_supports_rec hs hr

omit [Infinite 𝔸] in
/-- The start of a history with one more record is the start of the history, or it is all. -/
theorem SHist.pre_snoc_cases {x h : SHist 𝔸 W Fml X} {r' r : SRec 𝔸 W Fml X}
    (hp : (x.snoc r').Pre (h.snoc r)) : (x = h ∧ r' = r) ∨ (x.snoc r').Pre h :=
  SHist.proof_pre_snoc_cases hp

variable {own : W → Finset 𝔸} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

/-- **A probe after a run in `sdCut` gives no name `u`**, if `PEOkKn` holds: the hypotheses of
`GivenTakenOk`, a run in `sdCut` to a state whose names known have not `u'`, and a move from it that
takes from the side of the pool and gives `u`, are not all so. -/
theorem probe_false (hK : PEOkKn (X := X) M sem own) (hP : PEHyp M sem own)
    {D₀ D G : Finset 𝔸} {H : Set (SHist 𝔸 W Fml X)}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {T : Tbl 𝔸 W Fml} {t : 𝔸}
    {o : Option Fml} {h : SHist 𝔸 W Fml X} {s : Finset 𝔸} {u u' : 𝔸}
    (hle : LeR M sem Sp D₀ c c' p) (hD0 : D₀ ⊆ D) (hok : Script.Ok G H)
    (hS : Start (Env.script G H) D T t p o h) (hSp : StopOk sem Sp o)
    (hfit : Fits sem (Cfg.one T t c p o) h.part)
    (hs : Supports (↑s : Set 𝔸) c') (hps : supp (𝔸 := 𝔸) p ⊆ s) (hts : t ∈ s)
    (hos : supp (𝔸 := 𝔸) o ⊆ s) (huD : u ∈ D) (hus : u ∉ s)
    {Dw : Finset 𝔸} {σw : Cfg 𝔸 S W Fml X} {hw : SHist 𝔸 W Fml X} {PLw PTw : Finset 𝔸}
    (hR : (sdCut M sem (Env.script G H) (FinPerm.swap u u')).Reach
      ((D, Cfg.one T t c p o, h), ∅, ∅) ((Dw, σw, hw), PLw, PTw))
    (hu' : u' ∉ Dw) {l : MvLbl 𝔸 W Fml X} {σ₂ : Cfg 𝔸 S W Fml X} {g₂ : Part 𝔸 W Fml}
    (hMv : Move sem σw hw.part l σ₂ g₂) (hF2 : Fits sem σ₂ g₂) (hTP : TakesPool PLw PTw l)
    (hul : u ∈ l.given) : False :=
  proof_probe_false hK hP hle hD0 hok hS hSp hfit hs hps hts hos huD hus hR hu' hMv hF2 hTP hul

/-- **`PEOkKn` gives `GivenTakenOk`.** -/
theorem givenTakenOk_of (hK : PEOkKn (X := X) M sem own) : GivenTakenOk (X := X) M sem Sp own :=
  proof_givenTakenOk_of hK

end SSA.Veacde6ef.SC.Pool
