module

public import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLiberalJoinOk.Defs
import Silmaril.Proofs.SSA.KrishnaswamiLiberalJoin.Thread.PoolLiberalJoinOk

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLiberalJoinOk.lean
   Revision 6807f84994b3fcea242231f64cc8f6ebc6d1246e. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V6807f849.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

/-- **(1)**: a thread of the pool at `⊥` is a thread of the one pool at `⊥`. -/
theorem libJoin_atBot {π : FinPerm 𝔸} {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × LibSt 𝔸 S W Fml X E.Q}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {m : Cfg 𝔸 S W Fml X}
    (h : LibJoin M sem E G π v u m) (hb : v.2.1.AtBot) : u.2.1.AtBot :=
  proof_libJoin_atBot h hb

/-- A step of the one pool, renamed. -/
theorem transfer_step (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) {D U : Finset 𝔸} {m : Cfg 𝔸 S W Fml X} {q : E.Q} {π : FinPerm 𝔸}
    {w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hGD : G ⊆ D) (hm : Supports (↑D : Set 𝔸) m)
    (hq : Supports (↑D : Set 𝔸) q) (hπ : ∀ a ∈ G, π a = a)
    (h : (sys M sem E).step (D, m, q) w) :
    ∃ (π' : FinPerm 𝔸) (u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q), (∀ a ∈ G, π' a = a) ∧
      (sys M sem E).step (U, π • m, π • q) u' ∧ u'.2.1 = π' • w.2.1 ∧ u'.2.2 = π' • w.2.2 :=
  proof_transfer_step hE hsem hN hGD hm hq hπ h

/-- A move of `E` beside the one pool, renamed. -/
theorem transfer_move
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) {D U : Finset 𝔸} {m : Cfg 𝔸 S W Fml X} {q : E.Q} {π : FinPerm 𝔸}
    {acc : Bool} {w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hGD : G ⊆ D)
    (hm : Supports (↑D : Set 𝔸) m) (hq : Supports (↑D : Set 𝔸) q) (hπ : ∀ a ∈ G, π a = a)
    (h : (sys M sem E).move (D, m, q) acc w) :
    ∃ (π' : FinPerm 𝔸) (u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q), (∀ a ∈ G, π' a = a) ∧
      (sys M sem E).move (U, π • m, π • q) acc u' ∧ u'.2.1 = π' • w.2.1 ∧
        u'.2.2 = π' • w.2.2 :=
  proof_transfer_move hsem hN hGD hm hq hπ h

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

variable {σ σ₁ σ₂ : Cfg 𝔸 S W Fml X}

theorem Spl.core_eq (h : Spl σ σ₁ σ₂) : σ.core = σ₁.core ∪ σ₂.core :=
  Spl.proof_core_eq h

theorem Spl.core_disj (h : Spl σ σ₁ σ₂) : Disjoint σ₁.core σ₂.core :=
  Spl.proof_core_disj h

theorem Spl.part_of {σ₀ : Cfg 𝔸 S W Fml X} (hpool : ∀ {a x}, σ₀.pool.val a = some x → σ.pool.val a = some x)
    (htok : ∀ {a x}, σ₀.tok.val a = some x → σ.tok.val a = some x)
    (hlk : ∀ {a x}, σ₀.lk.val a = some x → σ.lk.val a = some x)
    (hth : ∀ {a x}, σ₀.th.val a = some x → σ.th.val a = some x)
    (hout : ∀ {a x}, σ₀.out.val a = some x → σ.out.val a = some x)
    (g g' : Part 𝔸 W Fml) {i : Slot 𝔸} (hi : i ∈ σ₀.core) : σ.part g i = σ₀.part g' i :=
  Spl.proof_part_of (@hpool) (@htok) (@hlk) (@hth) (@hout) g g' hi

theorem Spl.part_left (h : Spl σ σ₁ σ₂) (g g' : Part 𝔸 W Fml) {i : Slot 𝔸} (hi : i ∈ σ₁.core) :
    σ.part g i = σ₁.part g' i :=
  Spl.proof_part_left h g g' hi

theorem Spl.part_right (h : Spl σ σ₁ σ₂) (g g' : Part 𝔸 W Fml) {i : Slot 𝔸} (hi : i ∈ σ₂.core) :
    σ.part g i = σ₂.part g' i :=
  Spl.proof_part_right h g g' hi

theorem Spl.core_iff (h : Spl σ σ₁ σ₂) (g g₁ g₂ : Part 𝔸 W Fml) {x : Part 𝔸 W Fml} :
    BigJoin (σ.part g) σ.core x ↔
      ∃ x₁ x₂, BigJoin (σ₁.part g₁) σ₁.core x₁ ∧ BigJoin (σ₂.part g₂) σ₂.core x₂ ∧
        Join x₁ x₂ x :=
  Spl.proof_core_iff h g g₁ g₂

/-- **The product is the same in the two readings.** -/
theorem Spl.prod_iff (h : Spl σ σ₁ σ₂) {g g₁ z : Part 𝔸 W Fml}
    (hs : BigJoin (σ₂.part g) σ₂.slots g₁) :
    BigJoin (σ.part g) σ.slots z ↔ BigJoin (σ₁.part g₁) σ₁.slots z :=
  Spl.proof_prod_iff h hs

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

/-- The one pool is the pool `ρ` and the pool of the liberal environment, each with its table: the
table of the liberal environment is at the names of `priv`, and that of `ρ` is not. -/
theorem LibMg.spl {Q : Type u} {ρ m : Cfg 𝔸 S W Fml X} {o : LibSt 𝔸 S W Fml X Q}
    (h : LibMg ρ o m) (hold : o.pool.lk.dom ∪ o.pool.th.dom ⊆ o.priv ∧
      Disjoint o.priv (ρ.lk.dom ∪ ρ.th.dom)) : Spl m ρ o.pool :=
  LibMg.proof_spl h hold

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

variable {P : Finset 𝔸} {T₂ T Tm : Tbl 𝔸 W Fml}

theorem TblMg.lk_of (h : TblMg P T₂ T Tm) {a : 𝔸} (ha : a ∉ P) : Tm.lk.val a = T.lk.val a :=
  TblMg.proof_lk_of h ha

theorem TblMg.th_of (h : TblMg P T₂ T Tm) {a : 𝔸} (ha : a ∉ P) : Tm.th.val a = T.th.val a :=
  TblMg.proof_th_of h ha

theorem TblMg.thIns (h : TblMg P T₂ T Tm) {a : 𝔸} (ha : a ∉ P) (e : Fml × ThrE (Part 𝔸 W Fml)) :
    TblMg P T₂ (T.thIns a e) (Tm.thIns a e) :=
  TblMg.proof_thIns h ha e

theorem TblMg.thDel (h : TblMg P T₂ T Tm) {a : 𝔸} (ha : a ∉ P) :
    TblMg P T₂ (T.thDel a) (Tm.thDel a) :=
  TblMg.proof_thDel h ha

theorem TblMg.lkIns (h : TblMg P T₂ T Tm) {a : 𝔸} (ha : a ∉ P) (e : Fml × LockE (Part 𝔸 W Fml)) :
    TblMg P T₂ (T.lkIns a e) (Tm.lkIns a e) :=
  TblMg.proof_lkIns h ha e

theorem TblMg.lkDel (h : TblMg P T₂ T Tm) {a : 𝔸} (ha : a ∉ P) :
    TblMg P T₂ (T.lkDel a) (Tm.lkDel a) :=
  TblMg.proof_lkDel h ha

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

/-- **A node, on the merged table.**  A node done on the table `T`, at a name that is not of `P`, is
done on a table that is `T` but at the names of `P`; the tables after are merged the same way.  The
name is not of `P`: it is an entry of `T`, which has none of `P`, or it is made, and then it is asked. -/
theorem TAct.mg {P : Finset 𝔸} {T₂ T Tm T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml}
    {l : SSA.Pool.Lbl 𝔸 W Fml} (h : TAct sem T p l T' p') (hm : TblMg P T₂ T Tm)
    (hmade : ∀ n ∈ l.made, n ∉ P) (hP : Disjoint P (T.lk.dom ∪ T.th.dom)) :
    ∃ Tm', TAct sem Tm p l Tm' p' ∧ TblMg P T₂ T' Tm' :=
  TAct.proof_mg h hm hmade hP

/-- The tables after a node are those before, but at the name of the node; a made name is new. -/
theorem TAct.dom_sub {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') : T'.lk.dom ∪ T'.th.dom ⊆ T.lk.dom ∪ T.th.dom ∪ l.made :=
  TAct.proof_dom_sub h

theorem LibMg.mgRel {Q : Type u} {ρ m : Cfg 𝔸 S W Fml X} {o : LibSt 𝔸 S W Fml X Q}
    (h : LibMg ρ o m) : MgRel o.priv o.pool ρ m :=
  LibMg.proof_mgRel h

theorem MgRel.libMg {Q : Type u} {ρ m : Cfg 𝔸 S W Fml X} {o : LibSt 𝔸 S W Fml X Q}
    (h : MgRel o.priv o.pool ρ m) : LibMg ρ o m :=
  MgRel.proof_libMg h

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

variable {P : Finset 𝔸} {σ₂ ρ m : Cfg 𝔸 S W Fml X}

theorem MgRel.setThr (h : MgRel P σ₂ ρ m) {t : 𝔸} (ht : σ₂.pool.val t = none)
    (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) :
    MgRel P σ₂ (ρ.setThr t c p) (m.setThr t c p) :=
  MgRel.proof_setThr h ht c p

theorem MgRel.dropThr (h : MgRel P σ₂ ρ m) {t : 𝔸} (ht : σ₂.pool.val t = none) :
    MgRel P σ₂ (ρ.dropThr t) (m.dropThr t) :=
  MgRel.proof_dropThr h ht

theorem MgRel.setTok (h : MgRel P σ₂ ρ m) {t : 𝔸} (ht : σ₂.tok.val t = none) (Q : Fml) :
    MgRel P σ₂ (ρ.setTok t Q) (m.setTok t Q) :=
  MgRel.proof_setTok h ht Q

theorem MgRel.dropTok (h : MgRel P σ₂ ρ m) {t : 𝔸} (ht : σ₂.tok.val t = none) :
    MgRel P σ₂ (ρ.dropTok t) (m.dropTok t) :=
  MgRel.proof_dropTok h ht

theorem MgRel.putOut (h : MgRel P σ₂ ρ m) {t : 𝔸} (ht : σ₂.out.val t = none) (x : X)
    (p : Part 𝔸 W Fml) : MgRel P σ₂ (ρ.putOut t x p) (m.putOut t x p) :=
  MgRel.proof_putOut h ht x p

theorem MgRel.dropOut (h : MgRel P σ₂ ρ m) {t : 𝔸} (ht : σ₂.out.val t = none) :
    MgRel P σ₂ (ρ.dropOut t) (m.dropOut t) :=
  MgRel.proof_dropOut h ht

theorem MgRel.setRest (h : MgRel P σ₂ ρ m) {r r' : Part 𝔸 W Fml} (hr : Join r σ₂.rest r') :
    MgRel P σ₂ (ρ.setRest r) (m.setRest r') :=
  MgRel.proof_setRest h hr

theorem MgRel.withTbl (h : MgRel P σ₂ ρ m) {T Tm : Tbl 𝔸 W Fml} (hT : TblMg P σ₂.toTbl T Tm) :
    MgRel P σ₂ (ρ.withTbl T) (m.withTbl Tm) :=
  MgRel.proof_withTbl h hT

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

/-- **A step of a thread of `ρ` is a step of the one pool.**  The names of `P` are no entry and no
id of `ρ`; the step makes no name of `P` and no id of `σ₂`; the one pool has a whole, with the state of
the model of the whole of `ρ`, and with no run token of a name that the step makes. -/
theorem Step.carryMg {P : Finset 𝔸} {σ₂ ρ ρ' m : Cfg 𝔸 S W Fml X} {g gm z z' : Part 𝔸 W Fml}
    {t : 𝔸} {B N : Finset 𝔸} (h : Step M sem ρ g t B N ρ') (hR : MgRel P σ₂ ρ m)
    (hP : Disjoint P (ρ.lk.dom ∪ ρ.th.dom ∪ ρ.pool.dom))
    (hB : Disjoint B (P ∪ σ₂.pool.dom ∪ σ₂.out.dom ∪ σ₂.tok.dom))
    (hz : BigJoin (ρ.part g) ρ.slots z) (hz' : BigJoin (m.part gm) m.slots z')
    (hz1 : z'.1 = z.1) (hzB : ∀ b ∈ B, b ∉ z'.2.2.2.dom) (hmo : Disjoint m.pool.dom m.out.dom) :
    ∃ m', Step M sem m gm t B N m' ∧ MgRel P σ₂ ρ' m' :=
  Step.proof_carryMg h hR hP hB hz hz' hz1 hzB hmo

theorem Mix.supports {β : Type*} [MulAction (FinPerm 𝔸) β] {m m₁ m₂ : FMap 𝔸 β} {s : Set 𝔸}
    (h : Mix m m₁ m₂) (h₁ : Supports s m₁) (h₂ : Supports s m₂) : Supports s m :=
  Mix.proof_supports h h₁ h₂

/-- A support of the two pools supports the one. -/
theorem Spl.supports {σ σ₁ σ₂ : Cfg 𝔸 S W Fml X} {s : Set 𝔸} (h : Spl σ σ₁ σ₂)
    (h₁ : Supports s σ₁) (h₂ : Supports s σ₂) : Supports s σ :=
  Spl.proof_supports h h₁ h₂

/-- The component of the run tokens of a part that a set supports has its names in the set. -/
theorem part_tok_dom {s : Finset 𝔸} {z : Part 𝔸 W Fml} (h : Supports (↑s : Set 𝔸) z) :
    z.2.2.2.dom ⊆ s :=
  proof_part_tok_dom h

/-- The state of the model of a part that a set supports has its names in the set. -/
theorem part_fst_supp {s : Finset 𝔸} {z : Part 𝔸 W Fml} (h : Supports (↑s : Set 𝔸) z) :
    supp (𝔸 := 𝔸) z.1 ⊆ s :=
  proof_part_fst_supp h

/-- The state of the model of the whole of a pool does not depend on the tokens of the part of the
environment. -/
theorem whole_fst {σ : Cfg 𝔸 S W Fml X} {g g' z z' : Part 𝔸 W Fml} (he : g.1 = g'.1)
    (hz : BigJoin (σ.part g) σ.slots z) (hz' : BigJoin (σ.part g') σ.slots z') : z.1 = z'.1 :=
  proof_whole_fst he hz hz'

/-- **The whole of the one pool** has the state of the model of the whole of `ρ` beside the part
shown, and a set that supports the two pools and the part of `E` supports it. -/
theorem LibJoin.whole {π : FinPerm 𝔸} {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × LibSt 𝔸 S W Fml X E.Q}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {m : Cfg 𝔸 S W Fml X}
    (h : LibJoin M sem E G π v u m) {zm z : Part 𝔸 W Fml}
    (hzm : BigJoin (m.part (E.part v.2.2.env)) m.slots zm)
    (hz : BigJoin (v.2.1.part ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part v.2.2)) v.2.1.slots z) :
    zm.1 = z.1 :=
  LibJoin.proof_whole h hzm hz

/-- The names that a step of a thread learns are names of the pool, of the whole, and those that it
makes, at a model that invents no name. -/
theorem Step.learnt (hI : M.NoInvent) {σ σ' : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t : 𝔸}
    {B N s : Finset 𝔸} (h : Step M sem σ g t B N σ') (hσ : Supports (↑s : Set 𝔸) σ)
    (hz : BigJoin (σ.part g) σ.slots z) : N ⊆ s ∪ supp z.1 ∪ B :=
  Step.proof_learnt hI h hσ hz

/-- The ids and the entries of a pool after a step are those before, and names that it makes. -/
theorem Step.doms {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g t B N σ') :
    σ'.pool.dom ∪ σ'.out.dom ⊆ σ.pool.dom ∪ σ.out.dom ∪ B ∧
      σ'.lk.dom ∪ σ'.th.dom ⊆ σ.lk.dom ∪ σ.th.dom ∪ B :=
  Step.proof_doms h

/-- **(2)**: a step of a thread of the pool beside the liberal environment is a step of the one pool,
and the relation is kept at a renaming that goes on from `π`. -/
theorem libJoinX_step (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) {π : FinPerm 𝔸} {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × LibSt 𝔸 S W Fml X E.Q}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {m : Cfg 𝔸 S W Fml X}
    (h : LibJoinX M sem E G π v u m) (hs : (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).step v v') :
    ∃ (π' : FinPerm 𝔸) (u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) (m' : Cfg 𝔸 S W Fml X),
      (sys M sem E).step u u' ∧ LibJoinX M sem E G π' v' u' m' :=
  proof_libJoinX_step hW hE hI hsem hN h hs

end

end SSA.V6807f849.SC.Pool
