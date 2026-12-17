module

public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBack.Thms
public import Silmaril.SSA.KrishnaswamiUnifPrefix.Thread.PoolUnifPrefix.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSidesPE.lean
   Revision c314fd3e43d75001809225c02af0b151f555c373. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.Vc314fd3e.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr stripTok markHeld stripTok_smul stripTok_empty markHeld_empty)
open _root_.SSA.V710257e1.SC.Pool
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

/-- **The system with the sides.**  A step puts the entries that it changes on the side of the pool; a
move takes those that it changes off it. -/
def sdSys (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (L : SSA.Pool.Env 𝔸 W Fml X) :
    Sys ((Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) × Finset 𝔸 × Finset 𝔸) where
  step v v' := (sys M sem L).step v.1 v'.1 ∧
    (∀ ℓ, ℓ ∈ v'.2.1 ↔ ℓ ∈ v.2.1 ∨ v'.1.2.1.lk.val ℓ ≠ v.1.2.1.lk.val ℓ) ∧
    ∀ a, a ∈ v'.2.2 ↔ a ∈ v.2.2 ∨ v'.1.2.1.th.val a ≠ v.1.2.1.th.val a
  move v acc v' := (sys M sem L).move v.1 acc v'.1 ∧
    (∀ ℓ, ℓ ∈ v'.2.1 ↔ ℓ ∈ v.2.1 ∧ v'.1.2.1.lk.val ℓ = v.1.2.1.lk.val ℓ) ∧
    ∀ a, a ∈ v'.2.2 ↔ a ∈ v.2.2 ∧ v'.1.2.1.th.val a = v.1.2.1.th.val a
  bot v := v.1.2.1.AtBot

/-- **A step in which every part that crosses is fixed by `π`**: the part that an entry of the side of
the environment kept, if the step changes the entry (an `acquire`, a `destroy`, a `join`). -/
def StepFix {Q : Type u} (π : FinPerm 𝔸)
    (v v' : (Finset 𝔸 × Cfg 𝔸 S W Fml X × Q) × Finset 𝔸 × Finset 𝔸) : Prop :=
  (∀ ℓ, ℓ ∉ v.2.1 → v'.1.2.1.lk.val ℓ ≠ v.1.2.1.lk.val ℓ →
    ∀ e, v.1.2.1.lk.val ℓ = some e → π • e.2.part = e.2.part) ∧
  ∀ a, a ∉ v.2.2 → v'.1.2.1.th.val a ≠ v.1.2.1.th.val a →
    ∀ e, v.1.2.1.th.val a = some e → π • e.2.part = e.2.part

/-- **A move in which every part that crosses is fixed by `π`**: the part that an entry of the side of
the pool kept, if the move changes the entry; and a result that leaves the outbox, with its value, the
id of its thread and its run token. -/
def MoveFix {Q : Type u} (π : FinPerm 𝔸)
    (v v' : (Finset 𝔸 × Cfg 𝔸 S W Fml X × Q) × Finset 𝔸 × Finset 𝔸) : Prop :=
  (∀ ℓ ∈ v.2.1, v'.1.2.1.lk.val ℓ ≠ v.1.2.1.lk.val ℓ →
    ∀ e, v.1.2.1.lk.val ℓ = some e → π • e.2.part = e.2.part) ∧
  (∀ a ∈ v.2.2, v'.1.2.1.th.val a ≠ v.1.2.1.th.val a →
    ∀ e, v.1.2.1.th.val a = some e → π • e.2.part = e.2.part) ∧
  ∀ (t : 𝔸) (x : X) (p : Part 𝔸 W Fml), v.1.2.1.out.val t = some (x, p) →
    v'.1.2.1.out.val t = none →
    π t = t ∧ π • x = x ∧ π • p = p ∧ π • v.1.2.1.tok.val t = v.1.2.1.tok.val t

/-- **The system with the sides, cut to the transitions in which no part that `π` moves crosses.** -/
def sdCut (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (L : SSA.Pool.Env 𝔸 W Fml X)
    (π : FinPerm 𝔸) : Sys ((Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) × Finset 𝔸 × Finset 𝔸) where
  step v v' := (sdSys M sem L).step v v' ∧ StepFix π v v'
  move v acc v' := (sdSys M sem L).move v acc v' ∧ MoveFix π v v'
  bot v := v.1.2.1.AtBot

/-- **The pool beside the renamed script**: the threads, the run tokens, the outbox and the rest slot of
`σ'` are those of `σ`; an entry of the side of the pool is that of `σ`; the others are those of the table
of `σ` renamed by `π`. -/
structure SdMix (π : FinPerm 𝔸) (PL PT : Finset 𝔸) (σ σ' : Cfg 𝔸 S W Fml X) : Prop where
  /-- the threads -/
  pool : σ'.pool = σ.pool
  /-- the run tokens -/
  tok : σ'.tok = σ.tok
  /-- the outbox -/
  out : σ'.out = σ.out
  /-- the rest slot -/
  rest : σ'.rest = σ.rest
  /-- the locks -/
  lk : ∀ ℓ, σ'.lk.val ℓ =
    if ℓ ∈ PL then σ.lk.val ℓ else if π⁻¹ ℓ ∈ PL then none else (π • σ.toTbl).lk.val ℓ
  /-- the thread entries -/
  th : ∀ a, σ'.th.val a =
    if a ∈ PT then σ.th.val a else if π⁻¹ a ∈ PT then none else (π • σ.toTbl).th.val a

/-- The label of a move takes from the side of the pool: a result, or the part that an entry of the
side of the pool keeps. -/
def TakesPool (PL PT : Finset 𝔸) : MvLbl 𝔸 W Fml X → Prop
  | .cont _ _ _ _ => True
  | .node (.acquire ℓ _) => ℓ ∈ PL
  | .node (.destroy ℓ _) => ℓ ∈ PL
  | .node (.join a _) => a ∈ PT
  | _ => False

/-- **The hypotheses of (PE)** on the model: (W1); the actions do not consult the frame, may inhale,
are equivariant and invent no name; the formulas are equivariant; (V); two states that join own names
that are apart; a state owns names of its support. -/
structure PEHyp (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (own : W → Finset 𝔸) :
    Prop where
  w1 : NomSepAlg.W1 𝔸 W
  loc : ∀ a, M.LocalAct a
  pers : ∀ a, M.PersAct a
  equiv : M.Equivariant
  noInv : M.NoInvent
  semEq : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ)
  valSwap : ValSwap own
  ownApart : ∀ a b c : W, Join a b c → Disjoint (own a) (own b)
  ownSupp : ∀ h : W, own h ⊆ supp h

/-- **(PE): what is to be shown.**  `π` swaps `u` with a name `u'` that is new for the whole run, and
fixes the part, the id and the run token of the start.  A finite run of the pool of `c` beside the
script of `H`, in the system with the sides, in which no part that `π` moves crosses and the actions of
the pool are safe, is a run of the same pool, with `c` not renamed, from the table of the start renamed
by `π`, beside the script renamed by `π` (its histories and the names that it has for good), to a state
that is the last state with the entries of the side of the environment renamed.  And a move of the pool
from the last state whose label takes from the side of the pool is a move, with the same label, from
that state: the part that the pool gives is not renamed.  A proposition: it is not proved. -/
def PEOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (own : W → Finset 𝔸) : Prop :=
  PEHyp M sem own →
  ∀ (G : Finset 𝔸) (H : Set (SHist 𝔸 W Fml X)) (u u' : 𝔸) (D : Finset 𝔸) (T : Tbl 𝔸 W Fml)
    (t : 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) (o : Option Fml)
    (h : SHist 𝔸 W Fml X) (D₁ : Finset 𝔸) (σ₁ : Cfg 𝔸 S W Fml X) (h₁ : SHist 𝔸 W Fml X)
    (PL PT : Finset 𝔸),
    Script.Ok G H → Start (Env.script G H) D T t p o h →
    Fits sem (Cfg.one T t c p o) h.part → u' ∉ D₁ →
    FinPerm.swap u u' • p = p → FinPerm.swap u u' t = t → FinPerm.swap u u' • o = o →
    (∀ v, (sdCut M sem (Env.script G H) (FinPerm.swap u u')).Reach
        ((D, Cfg.one T t c p o, h), ∅, ∅) v → SafeActs M v.1.2.1) →
    (sdCut M sem (Env.script G H) (FinPerm.swap u u')).Reach
      ((D, Cfg.one T t c p o, h), ∅, ∅) ((D₁, σ₁, h₁), PL, PT) →
    ∃ (D₁' : Finset 𝔸) (σ₁' : Cfg 𝔸 S W Fml X),
      (sys M sem (Env.script (G.map (FinPerm.swap u u').toEmbedding)
          (FinPerm.swap u u' • H))).Reach
        (D ∪ {u'}, Cfg.one (FinPerm.swap u u' • T) t c p o, FinPerm.swap u u' • h)
        (D₁', σ₁', FinPerm.swap u u' • h₁) ∧
      SdMix (FinPerm.swap u u') PL PT σ₁ σ₁' ∧
      ∀ (l : MvLbl 𝔸 W Fml X) (σ₂ : Cfg 𝔸 S W Fml X) (g₂ : Part 𝔸 W Fml),
        Move sem σ₁ h₁.part l σ₂ g₂ → Fits sem σ₂ g₂ → TakesPool PL PT l →
        ∃ (σ₂' : Cfg 𝔸 S W Fml X) (g₂' : Part 𝔸 W Fml),
          Move sem σ₁' (FinPerm.swap u u' • h₁).part l σ₂' g₂' ∧ Fits sem σ₂' g₂'

/-- **The corollary that (S3) uses: what is to be shown.**  `c ≤ c'` on runs, beside a script.  A set
`s` with the names of the tree of `c'`, of the part, of the id and of the run token has not the name
`u`, which is known at the start.  If, after a run in the system with the sides, a move of the script
takes from the side of the pool and its label gives `u`, then a step of the run changed an entry of the
side of the environment that kept a part that names `u`: the pool took the name before it gave it.
From (PE) and `LeR.given_named`.  A proposition: it is not proved. -/
def GivenTakenOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (own : W → Finset 𝔸) : Prop :=
  PEHyp M sem own →
  ∀ (D₀ D G : Finset 𝔸) (H : Set (SHist 𝔸 W Fml X)) (c c' : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) (T : Tbl 𝔸 W Fml) (t : 𝔸) (o : Option Fml) (h : SHist 𝔸 W Fml X)
    (s : Finset 𝔸) (u : 𝔸) (D₁ : Finset 𝔸) (σ₁ σ₂ : Cfg 𝔸 S W Fml X) (h₁ h₂ : SHist 𝔸 W Fml X)
    (PL PT B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml X) (acc : Bool) (z : Part 𝔸 W Fml),
    LeR M sem Sp D₀ c c' p → D₀ ⊆ D → Script.Ok G H → Start (Env.script G H) D T t p o h →
    StopOk sem Sp o → Fits sem (Cfg.one T t c p o) h.part →
    Supports (↑s : Set 𝔸) c' → supp (𝔸 := 𝔸) p ⊆ s → t ∈ s → supp (𝔸 := 𝔸) o ⊆ s →
    u ∈ D → u ∉ s →
    (sdSys M sem (Env.script G H)).Reach ((D, Cfg.one T t c p o, h), ∅, ∅)
      ((D₁, σ₁, h₁), PL, PT) →
    FitsAt sem σ₁ h₁.part z → (Env.script G H).move h₁ B N l acc h₂ →
    Move sem σ₁ h₁.part l σ₂ h₂.part → Fits sem σ₂ h₂.part → Disjoint B (D₁ ∪ supp (𝔸 := 𝔸) z.1) →
    TakesPool PL PT l → u ∈ l.given →
    ∃ v v' : (Finset 𝔸 × Cfg 𝔸 S W Fml X × SHist 𝔸 W Fml X) × Finset 𝔸 × Finset 𝔸,
      (sdSys M sem (Env.script G H)).Reach ((D, Cfg.one T t c p o, h), ∅, ∅) v ∧
      (sdSys M sem (Env.script G H)).step v v' ∧
      (sdSys M sem (Env.script G H)).Reach v' ((D₁, σ₁, h₁), PL, PT) ∧
      ((∃ ℓ, ℓ ∉ v.2.1 ∧ v'.1.2.1.lk.val ℓ ≠ v.1.2.1.lk.val ℓ ∧
          ∃ e, v.1.2.1.lk.val ℓ = some e ∧ u ∈ supp (𝔸 := 𝔸) e.2.part) ∨
        ∃ a, a ∉ v.2.2 ∧ v'.1.2.1.th.val a ≠ v.1.2.1.th.val a ∧
          ∃ e, v.1.2.1.th.val a = some e ∧ u ∈ supp (𝔸 := 𝔸) e.2.part)

end

end SSA.Vc314fd3e.SC.Pool
