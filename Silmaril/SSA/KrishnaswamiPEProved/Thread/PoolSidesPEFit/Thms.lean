module

public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEFit.Defs
public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEInv.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEFit.Tables
import Silmaril.Proofs.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEFit.Products

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSidesPEFit.lean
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
  {own : W → Finset 𝔸}

namespace PEFit

section Swap

variable {u u' : 𝔸} {P : Finset 𝔸}

omit [Infinite 𝔸] in
theorem swap_fix {x : 𝔸} (h1 : x ≠ u) (h2 : x ≠ u') : FinPerm.swap u u' x = x :=
  proof_swap_fix h1 h2

omit [Infinite 𝔸] in
theorem swap_inv_apply (x : 𝔸) : (FinPerm.swap u u')⁻¹ x = FinPerm.swap u u' x :=
  proof_swap_inv_apply x

omit [Infinite 𝔸] in
theorem fix_of_mem (uP : u ∉ P) (u'P : u' ∉ P) {x : 𝔸} (hx : x ∈ P) : FinPerm.swap u u' x = x :=
  proof_fix_of_mem uP u'P hx

omit [Infinite 𝔸] in
theorem mem_of_apply_mem (uP : u ∉ P) (u'P : u' ∉ P) {x : 𝔸} (hx : FinPerm.swap u u' x ∈ P) :
    x ∈ P :=
  proof_mem_of_apply_mem uP u'P hx

omit [Infinite 𝔸] in
theorem inv_not_mem (uP : u ∉ P) (u'P : u' ∉ P) {x : 𝔸} (hx : x ∉ P) :
    (FinPerm.swap u u')⁻¹ x ∉ P :=
  proof_inv_not_mem uP u'P hx

end Swap

/-- The key lemma on maps: a map with no cell at `u` or `u'`, whose cells off `P` are fixed by
`π`, joins the renamed map of its partner, whose cells on `P` are fixed by `π`; the join is the
mixed join. -/
theorem join_mix {β : Type u} [NomCell 𝔸 β] {u u' : 𝔸} {P : Finset 𝔸}
    {m₁ m₂ m : FMap 𝔸 β} (uP : u ∉ P) (u'P : u' ∉ P) (hj : Join m₁ m₂ m)
    (h1 : ∀ a b, m₁.val a = some b → a ∉ P → FinPerm.swap u u' • b = b)
    (h2 : ∀ a b, m₂.val a = some b → a ∈ P → FinPerm.swap u u' • b = b)
    (hu : m₁.val u = none) (hu' : m₁.val u' = none) :
    Join m₁ (FinPerm.swap u u' • m₂) (mixMap P (FinPerm.swap u u') m) :=
  proof_join_mix uP u'P hj h1 h2 hu hu'

/-- The domain of a mixed map. -/
theorem mem_mixMap_dom {β : Type u} [SMul (FinPerm 𝔸) β] {u u' : 𝔸} {P : Finset 𝔸}
    {m : FMap 𝔸 β} (uP : u ∉ P) (u'P : u' ∉ P) {a : 𝔸} :
    a ∈ (mixMap P (FinPerm.swap u u') m).dom ↔
      (a ∈ P ∧ a ∈ m.dom) ∨ ((FinPerm.swap u u')⁻¹ a ∉ P ∧ (FinPerm.swap u u')⁻¹ a ∈ m.dom) :=
  proof_mem_mixMap_dom uP u'P

/-- A property of parts that the unit has and that a join keeps holds of a product. -/
theorem bigJoin_pred {L : Type*} [SepAlg L] {ι : Type*} [DecidableEq ι] {f : ι → L}
    {s : Finset ι} {x : L} (Q : L → Prop) (h0 : Q emp)
    (hj : ∀ a b c, Q a → Q b → Join a b c → Q c) (h : BigJoin f s x) (hs : ∀ i ∈ s, Q (f i)) :
    Q x :=
  proof_bigJoin_pred Q h0 hj h hs

/-- The names of the part at a slot. -/
theorem supp_part_sub {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml}
    (h : Supports (↑D : Set 𝔸) σ) (hg : supp (𝔸 := 𝔸) g ⊆ D) (s : Slot 𝔸) :
    supp (𝔸 := 𝔸) (σ.part g s) ⊆ D :=
  proof_supp_part_sub h hg s

section Mix

variable {π : FinPerm 𝔸} {PL PT : Finset 𝔸}

/-- The tokens of the whole, mixed as the table is, agree with the mixed table. -/
theorem agree_mix {T : Tbl 𝔸 W Fml} {z : Part 𝔸 W Fml} (w : W) (h : T.Agree z) :
    (mixTbl π PL PT T).Agree
      ((w, mixMap PT π z.2.1, mixMap PL π z.2.2.1, mixMap PT π z.2.2.2) : Part 𝔸 W Fml) :=
  proof_agree_mix w h

/-- The mixed table of a good table is good. -/
theorem good_mix
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {T : Tbl 𝔸 W Fml} (h : T.Good sem) : (mixTbl π PL PT T).Good sem :=
  proof_good_mix hsem h

end Mix

/-- The states of the two sides join with the side of the environment renamed. -/
theorem w_join (hP : PEHyp M sem own) {u u' : 𝔸} {a b c : W} (hj : Join a b c)
    (ha : u' ∉ supp (𝔸 := 𝔸) a) (hb : u' ∉ supp (𝔸 := 𝔸) b) :
    ∃ w, Join a (FinPerm.swap u u' • b) w :=
  proof_w_join hP hj ha hb

theorem none_of_not_supp {β : Type u} [Nominal 𝔸 β] {m : FMap 𝔸 β} {x : 𝔸}
    (h : x ∉ supp (𝔸 := 𝔸) m) : m.val x = none :=
  proof_none_of_not_supp h

/-- The tokens of the two sides join with the side of the environment renamed: the join is the whole
with its tokens mixed. -/
theorem tok_join {u u' : 𝔸} {PL PT : Finset 𝔸} {zP zE z : Part 𝔸 W Fml}
    (uL : u ∉ PL) (uT : u ∉ PT) (u'L : u' ∉ PL) (u'T : u' ∉ PT) (hj : Join zP zE z)
    (hp : PTokOk (FinPerm.swap u u') u PL PT zP) (he : ETokOk (FinPerm.swap u u') PL PT zE)
    (hu' : u' ∉ supp (𝔸 := 𝔸) zP) :
    Join zP.2.1 (FinPerm.swap u u' • zE.2.1) (mixMap PT (FinPerm.swap u u') z.2.1) ∧
      Join zP.2.2.1 (FinPerm.swap u u' • zE.2.2.1) (mixMap PL (FinPerm.swap u u') z.2.2.1) ∧
      Join zP.2.2.2 (FinPerm.swap u u' • zE.2.2.2) (mixMap PT (FinPerm.swap u u') z.2.2.2) :=
  proof_tok_join uL uT u'L u'T hj hp he hu'

/-- A slot of the side of the environment, renamed, is not of the side of the pool. -/
theorem not_poolSide_smul {u u' : 𝔸} {PL PT : Finset 𝔸} (uL : u ∉ PL) (uT : u ∉ PT)
    (u'L : u' ∉ PL) (u'T : u' ∉ PT) {s : Slot 𝔸} (hs : ¬ Slot.PoolSide PL PT s) :
    ¬ Slot.PoolSide PL PT (FinPerm.swap u u' • s) :=
  proof_not_poolSide_smul uL uT u'L u'T hs

/-- **The product of the mixed pool**: the product of the side of the pool, joined with the renamed
product of the side of the environment. -/
theorem prod_mix {u u' : 𝔸} {PL PT : Finset 𝔸} (uL : u ∉ PL) (uT : u ∉ PT) (u'L : u' ∉ PL)
    (u'T : u' ∉ PT) {σ : Cfg 𝔸 S W Fml X} {g zP zE z' : Part 𝔸 W Fml}
    (hzP : BigJoin (σ.part g) (σ.slots.filter fun s => Slot.PoolSide PL PT s) zP)
    (hzE : BigJoin (σ.part g) (σ.slots.filter fun s => ¬ Slot.PoolSide PL PT s) zE)
    (hj : Join zP (FinPerm.swap u u' • zE) z') :
    BigJoin ((mixCfg (FinPerm.swap u u') PL PT σ).part (FinPerm.swap u u' • g))
      (mixCfg (FinPerm.swap u u') PL PT σ).slots z' :=
  proof_prod_mix uL uT u'L u'T hzP hzE hj

end PEFit

/-- **The mixed pool fits the renamed part of the environment**, with a whole whose names are known,
or are `u'`. -/
theorem PEInv.fitsAt (hP : PEHyp M sem own) {π : FinPerm 𝔸} {u u' : 𝔸} {D PL PT : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml}
    (hN : PENames π u u' D σ g) (hI : PEInv π u u' PL PT σ g) (hf : FitsAt sem σ g z) :
    ∃ z', FitsAt sem (mixCfg π PL PT σ) (π • g) z' ∧ supp (𝔸 := 𝔸) z' ⊆ D ∪ {u'} :=
  PEInv.proof_fitsAt hP hN hI hf

end SSA.V2d0080c6.SC.Pool
