module

public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEInv.Defs
import Silmaril.Proofs.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEInv.Table
import Silmaril.Proofs.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEInv.Tokens

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSidesPEInv.lean
   Revision 2d0080c609ab86c94ceec0991a2a93b69b488fdf. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V2d0080c6.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.Vc314fd3e.SC.Pool
open _root_.SSA.Veacde6ef.SC.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

/-- **The mixed pool is in `SdMix`.** -/
theorem sdMix_mixCfg (π : FinPerm 𝔸) (PL PT : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X) :
    SdMix π PL PT σ (mixCfg π PL PT σ) :=
  proof_sdMix_mixCfg π PL PT σ

/-- With no entry of the side of the pool, the mixed table is the renamed one. -/
theorem mixTbl_empty (π : FinPerm 𝔸) (T : Tbl 𝔸 W Fml) : mixTbl π ∅ ∅ T = π • T :=
  proof_mixTbl_empty π T

/-- At the start: the pool of one thread with its table renamed. -/
theorem mixCfg_one (π : FinPerm 𝔸) (T : Tbl 𝔸 W Fml) (t : 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) (o : Option Fml) :
    mixCfg π ∅ ∅ (Cfg.one T t c p o) = Cfg.one (π • T) t c p o :=
  proof_mixCfg_one π T t c p o

section TokOk

variable {π : FinPerm 𝔸} {u : 𝔸} {PL PT : Finset 𝔸} {p q r : Part 𝔸 W Fml}

theorem fmap_join_some_left {β : Type u} [NomCell 𝔸 β] {m₁ m₂ m : FMap 𝔸 β} (h : Join m₁ m₂ m)
    {a : 𝔸} {b : β} (e : m.val a = some b) :
    (∃ b₁, m₁.val a = some b₁ ∧ m₂.val a = none ∧ b₁ = b) ∨
      (∃ b₂, m₁.val a = none ∧ m₂.val a = some b₂ ∧ b₂ = b) ∨
      (∃ b₁ b₂, m₁.val a = some b₁ ∧ m₂.val a = some b₂ ∧ Cell.cjoin b₁ b₂ b) :=
  proof_fmap_join_some_left h e

theorem fmap_join_of_left {β : Type u} [NomCell 𝔸 β] {m₁ m₂ m : FMap 𝔸 β} (h : Join m₁ m₂ m)
    {a : 𝔸} {b : β} (e : m₁.val a = some b) : ∃ b', m.val a = some b' :=
  proof_fmap_join_of_left h e

theorem excl_join_left {m₁ m₂ m : FMap 𝔸 (Excl Fml)} (h : Join m₁ m₂ m) {a : 𝔸} {b : Excl Fml}
    (e : m₁.val a = some b) : m.val a = some b :=
  proof_excl_join_left h e

theorem PTokOk.join (h₁ : PTokOk π u PL PT p) (h₂ : PTokOk π u PL PT q) (h : Join p q r) :
    PTokOk π u PL PT r :=
  PTokOk.proof_join h₁ h₂ h

theorem ETokOk.join (h₁ : ETokOk π PL PT p) (h₂ : ETokOk π PL PT q) (h : Join p q r) :
    ETokOk π PL PT r :=
  ETokOk.proof_join h₁ h₂ h

/-- The cell of a join at a name that the left part has a cell of has the formula of that cell. -/
theorem cell_join_left {m₁ m₂ m : FMap 𝔸 (LCell Fml)} (h : Join m₁ m₂ m) {a : 𝔸} {b : LCell Fml}
    (e : m₁.val a = some b) : ∃ b', m.val a = some b' ∧ b'.fml = b.fml :=
  proof_cell_join_left h e

theorem PTokOk.left (h : PTokOk π u PL PT r) (hj : Join p q r) : PTokOk π u PL PT p :=
  PTokOk.proof_left h hj

theorem PTokOk.right (h : PTokOk π u PL PT r) (hj : Join p q r) : PTokOk π u PL PT q :=
  PTokOk.proof_right h hj

theorem ETokOk.left (h : ETokOk π PL PT r) (hj : Join p q r) : ETokOk π PL PT p :=
  ETokOk.proof_left h hj

theorem ETokOk.right (h : ETokOk π PL PT r) (hj : Join p q r) : ETokOk π PL PT q :=
  ETokOk.proof_right h hj

theorem PTokOk.emp : PTokOk π u PL PT (emp : Part 𝔸 W Fml) :=
  PTokOk.proof_emp

theorem ETokOk.emp : ETokOk π PL PT (emp : Part 𝔸 W Fml) :=
  ETokOk.proof_emp

/-- With more entries of the side of the pool, less is asked of the side of the pool. -/
theorem PTokOk.mono {PL' PT' : Finset 𝔸} (h : PTokOk π u PL PT p) (hL : PL ⊆ PL') (hT : PT ⊆ PT') :
    PTokOk π u PL' PT' p :=
  PTokOk.proof_mono h hL hT

/-- With fewer entries of the side of the pool, less is asked of the side of the environment. -/
theorem ETokOk.mono {PL' PT' : Finset 𝔸} (h : ETokOk π PL PT p) (hL : PL' ⊆ PL) (hT : PT' ⊆ PT) :
    ETokOk π PL' PT' p :=
  ETokOk.proof_mono h hL hT

variable {u' : 𝔸}

omit [NomSepAlg 𝔸 W] in
theorem fixed_val_of_fixed {β : Type u} [Nominal 𝔸 β] {m : FMap 𝔸 β} (hm : π • m = m)
    (hu' : u' ∉ supp (𝔸 := 𝔸) m) (hπ : π = FinPerm.swap u u') {a : 𝔸} {b : β}
    (e : m.val a = some b) : a ≠ u ∧ π • b = b :=
  proof_fixed_val_of_fixed hm hu' hπ e

theorem supp_tok_sub (p : Part 𝔸 W Fml) :
    supp (𝔸 := 𝔸) p.2.1 ⊆ supp p ∧ supp (𝔸 := 𝔸) p.2.2.1 ⊆ supp p ∧
      supp (𝔸 := 𝔸) p.2.2.2 ⊆ supp p :=
  proof_supp_tok_sub p

theorem PTokOk.of_fixed (hp : π • p = p) (hu' : u' ∉ supp (𝔸 := 𝔸) p)
    (hπ : π = FinPerm.swap u u') : PTokOk π u PL PT p :=
  PTokOk.proof_of_fixed hp hu' hπ

theorem ETokOk.of_fixed (hp : π • p = p) (hu' : u' ∉ supp (𝔸 := 𝔸) p)
    (hπ : π = FinPerm.swap u u') : ETokOk π PL PT p :=
  ETokOk.proof_of_fixed hp hu' hπ

end TokOk

/-- **The invariant at the start**: the part, the id and the run token of the thread are fixed by `π`,
and `u'` is not of their names. -/
theorem PEInv.start {π : FinPerm 𝔸} {u u' : 𝔸} (hπ : π = FinPerm.swap u u') {T : Tbl 𝔸 W Fml}
    {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {o : Option Fml}
    {g : Part 𝔸 W Fml} (hp : π • p = p) (ht : π t = t) (ho : π • o = o)
    (hu'p : u' ∉ supp (𝔸 := 𝔸) p) (hu't : u' ≠ t) :
    PEInv π u u' ∅ ∅ (Cfg.one T t c p o) g :=
  PEInv.proof_start hπ hp ht ho hu'p hu't

end SSA.V2d0080c6.SC.Pool
