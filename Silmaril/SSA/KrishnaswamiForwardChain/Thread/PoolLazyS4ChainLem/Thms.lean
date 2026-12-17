module

public import Silmaril.SSA.KrishnaswamiForwardS4.Thread.PoolLazyS4.Shared.Defs
public import Silmaril.SSA.KrishnaswamiPEKnown.Thread.PoolSidesPEGiven.Thms
import Silmaril.Proofs.SSA.KrishnaswamiForwardChain.Thread.PoolLazyS4ChainLem

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyS4ChainLem.lean
   Revision 12a1dcfa25edb35efda91b7370db4d45d2fa11b1. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V12a1dcfa.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.V710257e1.SC.Pool
open _root_.SSA.Vc314fd3e.SC.Pool hiding FwdAt CopyKept FwdStartOk FwdStepOk FwdMoveOk
open _root_.SSA.Ve4af7af9.SC.Pool (slotTblEnv TakesOut)
open _root_.SSA.V79f482db.SC.Pool hiding FwdAt FwdStepOk FwdStartOk
open scoped Pointwise ProdAlg
open _root_.SSA.Veacde6ef.SC.Pool
open _root_.SSA.SC.Pool.Script (Mv)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

/-- A take takes from the side of some pool. -/
theorem IsTake.takesPool {l : MvLbl 𝔸 W Fml X} (h : IsTake l) :
    ∃ PL PT : Finset 𝔸, TakesPool PL PT l :=
  IsTake.proof_takesPool h

/-- **The record of a take is in order**: put after a history whose part is the part of the
environment before the take, it makes no name, and it has the names of the history and those that
the pool gives. -/
theorem take_rec_ok (hW : NomSepAlg.W1 𝔸 W) {σ σ₁ : Cfg 𝔸 S W Fml X} {g₁ : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} {x : SHist 𝔸 W Fml X} (hl : IsTake l)
    (hMv : Move sem σ x.part l σ₁ g₁) :
    (⟨∅, l, false, g₁⟩ : SRec 𝔸 W Fml X).lbl.made ⊆ (⟨∅, l, false, g₁⟩ : SRec 𝔸 W Fml X).made ∧
    ∀ s : Finset 𝔸, Supports (↑s : Set 𝔸) x →
      Supports (↑(s ∪ (⟨∅, l, false, g₁⟩ : SRec 𝔸 W Fml X).made ∪
        (⟨∅, l, false, g₁⟩ : SRec 𝔸 W Fml X).lbl.given) : Set 𝔸)
        (⟨∅, l, false, g₁⟩ : SRec 𝔸 W Fml X) :=
  proof_take_rec_ok hW hl hMv

/-- **The starts of a history with one more record are in order**, if those of the history are and
the record is in order after it. -/
theorem Script.Ok.pre_snoc {G : Finset 𝔸} {x : SHist 𝔸 W Fml X} {r : SRec 𝔸 W Fml X}
    (hok : Script.Ok G {y | y.Pre x}) (hf : r.lbl.made ⊆ r.made)
    (hm : ∀ s : Finset 𝔸, G ⊆ s → Supports (↑s : Set 𝔸) x →
      Supports (↑(s ∪ r.made ∪ r.lbl.given) : Set 𝔸) r) :
    Script.Ok G {y | y.Pre (x.snoc r)} :=
  Script.Ok.proof_pre_snoc hok hf hm

theorem sdDark.reach_sdSys {L : SSA.Pool.Env 𝔸 W Fml X} {u : 𝔸}
    {v w : (Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) × Finset 𝔸 × Finset 𝔸}
    (h : (sdDark M sem L u).Reach v w) : (sdSys M sem L).Reach v w :=
  sdDark.proof_reach_sdSys h

/-- **A chain of takes is a run in `sdDark` beside the script** of the starts of a history with the
records of the takes put after it, from any names known; the starts are in order if those of the
history are. -/
theorem chain_script (hW : NomSepAlg.W1 𝔸 W) (u : 𝔸)
    {σ σ₂ : Cfg 𝔸 S W Fml X} {g g₂ : Part 𝔸 W Fml} {PL PT PL₂ PT₂ : Finset 𝔸}
    (hc : TakeChain sem σ g PL PT σ₂ g₂ PL₂ PT₂) :
    ∀ x : SHist 𝔸 W Fml X, x.part = g → Fits sem σ g →
    ∃ x' : SHist 𝔸 W Fml X, x.Pre x' ∧ x'.part = g₂ ∧
      (∀ G : Finset 𝔸, Script.Ok G {y | y.Pre x} → Script.Ok G {y | y.Pre x'}) ∧
      ∀ (G : Finset 𝔸) (H : Set (SHist 𝔸 W Fml X)), (∀ y, y.Pre x' → y ∈ H) →
        ∀ D : Finset 𝔸, ∃ D' : Finset 𝔸,
          (sdDark M sem (Env.script G H) u).Reach ((D, σ, x), PL, PT) ((D', σ₂, x'), PL₂, PT₂) :=
  proof_chain_script hW u hc

/-- **A run in `sdDark` beside `L` is a run in `sdDark` beside the script** of a set of histories
that has the starts of the history of the run: `Script.replay`, with the sides. -/
theorem dark_replay {L : SSA.Pool.Env 𝔸 W Fml X} {u : 𝔸}
    (hkn : ∀ q B N l acc q', L.move q B N l acc q' → B ⊆ N) {q₀ : L.Q}
    {h : SHist 𝔸 W Fml X} {w₀ : Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q} {PL PT : Finset 𝔸}
    (hg : Script.Gen L q₀ h w₀.2.2)
    {v : (Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) × Finset 𝔸 × Finset 𝔸}
    (hr : (sdDark M sem L u).Reach (w₀, PL, PT) v) :
    ∃ h', Script.Gen L q₀ h' v.1.2.2 ∧ h.Pre h' ∧ ∀ (G : Finset 𝔸) (H : Set (SHist 𝔸 W Fml X)),
      (∀ h₁ : SHist 𝔸 W Fml X, h₁.Pre h' → h₁ ∈ H) →
        (sdDark M sem (Env.script G H) u).Reach ((w₀.1, w₀.2.1, h), PL, PT)
          ((v.1.1, v.1.2.1, h'), v.2.1, v.2.2) :=
  proof_dark_replay hkn hg hr

/-- **A step of `sdDark u` is a step of `sdCut (swap u u')`**, from a state whose names known
support the pool and have not `u'`: the part that it takes from the side of the environment names
neither. -/
theorem stepFix_of_dark {Q : Type u} {u u' : 𝔸}
    {v v' : (Finset 𝔸 × Cfg 𝔸 S W Fml X × Q) × Finset 𝔸 × Finset 𝔸}
    (hd : StepDark u v v') (hK : Supports (↑v.1.1 : Set 𝔸) v.1.2.1) (hu' : u' ∉ v.1.1) :
    StepFix (FinPerm.swap u u') v v' :=
  proof_stepFix_of_dark hd hK hu'

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

variable {own : W → Finset 𝔸} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

/-- **A run in `sdDark u` beside a script is a run in `sdCut (swap u u')`**, to a state whose names
known have not `u'`, under the hypotheses of `probe_false`: a step is in `sdCut` by
`stepFix_of_dark`; the first move that is not takes from the side of the pool and gives `u`
(`cross_move`), after a run in `sdCut`, and `probe_false` says that it does not. -/
theorem dark_cut (hK : PEOkKn (X := X) M sem own) (hP : PEHyp M sem own)
    {D₀ D G : Finset 𝔸} {H : Set (SHist 𝔸 W Fml X)}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {T : Tbl 𝔸 W Fml} {t : 𝔸}
    {o : Option Fml} {h : SHist 𝔸 W Fml X} {s : Finset 𝔸} {u u' : 𝔸}
    (hle : LeR M sem Sp D₀ c c' p) (hD0 : D₀ ⊆ D) (hok : Script.Ok G H)
    (hS : Start (Env.script G H) D T t p o h) (hSp : StopOk sem Sp o)
    (hfit : Fits sem (Cfg.one T t c p o) h.part)
    (hs : Supports (↑s : Set 𝔸) c') (hps : supp (𝔸 := 𝔸) p ⊆ s) (hts : t ∈ s)
    (hos : supp (𝔸 := 𝔸) o ⊆ s) (huD : u ∈ D) (hus : u ∉ s)
    {v : (Finset 𝔸 × Cfg 𝔸 S W Fml X × SHist 𝔸 W Fml X) × Finset 𝔸 × Finset 𝔸}
    (hR : (sdDark M sem (Env.script G H) u).Reach ((D, Cfg.one T t c p o, h), ∅, ∅) v)
    (hu' : u' ∉ v.1.1) :
    (sdCut M sem (Env.script G H) (FinPerm.swap u u')).Reach
      ((D, Cfg.one T t c p o, h), ∅, ∅) v :=
  proof_dark_cut hK hP hle hD0 hok hS hSp hfit hs hps hts hos huD hus hR hu'

end

end SSA.V12a1dcfa.SC.Pool
