module

public import Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLiberalSoundB.Thms
import Silmaril.Proofs.SSA.KrishnaswamiLiberalSound.Thread.PoolLiberalSoundC

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLiberalSoundC.lean
   Revision e4af7af9c2c80e8a1127c424e6398732ed3f78bd. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Ve4af7af9.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr stripTok markHeld stripTok_smul stripTok_empty markHeld_empty)
open _root_.SSA.V6807f849.SC.Pool
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

theorem stripTok_run_mem {P : Finset 𝔸} {a : 𝔸} (ha : a ∈ P) (g : Part 𝔸 W Fml) :
    (stripTok P g).2.2.2.val a = none :=
  proof_stripTok_run_mem ha g

theorem stripTok_sub {P : Finset 𝔸} {a b : Part 𝔸 W Fml} (h : Sub a b) :
    Sub (stripTok P a) (stripTok P b) :=
  proof_stripTok_sub h

theorem TAct.ent_or {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') : (Lbl.ent l) ∈ T.lk.dom ∪ T.th.dom ∨ (Lbl.ent l) ∈ l.made :=
  TAct.proof_ent_or h

/-- The entries of a table after a node of the environment are those before, and names that it
makes. -/
theorem EAct.dom_sub {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : EAct sem T p l T' p') : T'.lk.dom ∪ T'.th.dom ⊆ T.lk.dom ∪ T.th.dom ∪ l.made :=
  EAct.proof_dom_sub h

/-- The product of a pool at two parts of the environment, one the other with `d`. -/
theorem Cfg.prod_env_join {σ : Cfg 𝔸 S W Fml X} {g g' x x' d : Part 𝔸 W Fml}
    (hx : BigJoin (σ.part g) σ.slots x) (hx' : BigJoin (σ.part g') σ.slots x') (hd : Join g' d g) :
    Join x' d x :=
  Cfg.proof_prod_env_join hx hx' hd

/-- **The facts that every case reads**: a support `s` (the clause `freeX`), the whole `zm` of the one
pool, the whole of `ρ` at the product of the liberal environment, and the one pool as two. -/
theorem LibJoinF.ctx (hN : E.Named G) {π : FinPerm 𝔸} {D : Finset 𝔸} {ρ : Cfg 𝔸 S W Fml X}
    {o : LibSt 𝔸 S W Fml X E.Q} {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {m : Cfg 𝔸 S W Fml X}
    (h : LibJoinF M sem E G π (D, ρ, o) u m) {z : Part 𝔸 W Fml}
    (hF : FitsAt sem ρ (stripTok o.priv o.prod) z) :
    ∃ (s : Finset 𝔸) (zm : Part 𝔸 W Fml), s ⊆ D ∧ G ⊆ s ∧ Supports (↑s : Set 𝔸) ρ ∧
      Supports (↑s : Set 𝔸) o.pool ∧ Supports (↑s : Set 𝔸) o.env ∧ Disjoint s o.free ∧
      Supports (↑s : Set 𝔸) m ∧ Supports (↑s : Set 𝔸) zm ∧ Supports (↑s : Set 𝔸) o.prod ∧
      Supports (↑s : Set 𝔸) (E.part o.env) ∧
      FitsAt sem m (E.part o.env) zm ∧ BigJoin (ρ.part o.prod) ρ.slots zm ∧ zm.1 = z.1 ∧
      Spl m ρ o.pool ∧ o.free ⊆ D ∧ o.priv ⊆ D :=
  LibJoinF.proof_ctx hN h hF

/-- **A node of `E` beside `ρ` is a node of `E` beside the one pool.**  `ρ` does the node with the part
shown (without the tokens of `P`), and `E` does it with its own table; the one pool does it on its
table, which is that of `ρ` out of `P`. -/
theorem EAct.liftEnv {P : Finset 𝔸} {σ₂ ρ m : Cfg 𝔸 S W Fml X} {gE gE' g₁ g₁' zm : Part 𝔸 W Fml}
    {l : SSA.Pool.Lbl 𝔸 W Fml} {T' T₀ T₀' : Tbl 𝔸 W Fml}
    (hρ : EAct sem ρ.toTbl (stripTok P g₁) l T' (stripTok P g₁'))
    (hE : EAct sem T₀ gE l T₀' gE')
    (hR : MgRel P σ₂ ρ m) (hold : Disjoint P (ρ.lk.dom ∪ ρ.th.dom))
    (hmade : ∀ n ∈ l.made, n ∉ P)
    (hp : BigJoin (σ₂.part gE) σ₂.slots g₁) (hp' : BigJoin (σ₂.part gE') σ₂.slots g₁')
    (hFm : FitsAt sem m gE zm)
    (hloose : ∀ (a : 𝔸) (Q : Fml), zm.2.2.2.val a = some ⟨Q⟩ → a ∉ P → ρ.th.val a = none →
      ∀ p ∈ sem Q, stripTok P p = p) :
    ∃ Tm', EAct sem m.toTbl gE l Tm' gE' ∧ TblMg P σ₂.toTbl T' Tm' :=
  EAct.proof_liftEnv hρ hE hR hold hmade hp hp' hFm hloose

/-- **A move of `E` beside `ρ`** is the move of `E` beside the one pool, with the same mark. -/
theorem libJoinF_case_env
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) {π : FinPerm 𝔸} {D : Finset 𝔸} {ρ ρ' : Cfg 𝔸 S W Fml X}
    {o : LibSt 𝔸 S W Fml X E.Q} {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {m : Cfg 𝔸 S W Fml X}
    {z : Part 𝔸 W Fml} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} {acc : Bool} {q' : E.Q}
    {g₁' : Part 𝔸 W Fml}
    (h : LibJoinF M sem E G π (D, ρ, o) u m)
    (hF : FitsAt sem ρ (stripTok o.priv o.prod) z)
    (hEm : E.move o.env B N l acc q')
    (hnew : ∀ l₀, l = .node l₀ → Disjoint l₀.new (o.pool.pool.dom ∪ o.pool.out.dom))
    (hok : MvOk sem (E.part o.env) l (E.part q'))
    (hprod' : BigJoin (o.pool.part (E.part q')) o.pool.slots g₁')
    (hmv : Move sem ρ (stripTok o.priv o.prod) l ρ' (stripTok o.priv g₁'))
    (hfit : Fits sem ρ' (stripTok o.priv g₁'))
    (hd : Disjoint B (D ∪ supp z.1))
    (hKS' : Known (SSA.SC.Pool.Env.liberal M sem E fun _ => False) (D ∪ N ∪ supp z.1) ρ'
      ⟨o.pool, g₁', q', o.free, o.priv⟩) :
    ∃ (π' : FinPerm 𝔸) (u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) (m' : Cfg 𝔸 S W Fml X),
      (sys M sem E).move u acc u' ∧
      LibJoinF M sem E G π' (D ∪ N ∪ supp z.1, ρ', ⟨o.pool, g₁', q', o.free, o.priv⟩) u' m' :=
  proof_libJoinF_case_env hsem hN h hF hEm hnew hok hprod' hmv hfit hd hKS'

/-- **`E` takes a result of an old thread**: it is the move of `E` beside the one pool that takes that
result, with the same mark. -/
theorem libJoinF_case_take
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) {π : FinPerm 𝔸} {D : Finset 𝔸} {ρ : Cfg 𝔸 S W Fml X}
    {o : LibSt 𝔸 S W Fml X E.Q} {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {m : Cfg 𝔸 S W Fml X}
    {z : Part 𝔸 W Fml} {B N : Finset 𝔸} {acc : Bool} {q' : E.Q} {t : 𝔸} {x : X}
    {r r' : Part 𝔸 W Fml}
    (h : LibJoinF M sem E G π (D, ρ, o) u m)
    (hF : FitsAt sem ρ (stripTok o.priv o.prod) z)
    (hEm : E.move o.env B N (.cont t x r (o.pool.tok.val t)) acc q')
    (hout : o.pool.out.val t = some (x, r)) (hr : Join r (o.pool.tokPart t) r')
    (hj : Join (E.part o.env) r' (E.part q'))
    (hprod' : BigJoin (((o.pool.dropOut t).dropTok t).part (E.part q'))
      ((o.pool.dropOut t).dropTok t).slots o.prod)
    (hd : Disjoint B (D ∪ supp z.1))
    (hKS' : Known (SSA.SC.Pool.Env.liberal M sem E fun _ => False) (D ∪ N ∪ supp z.1) ρ
      ⟨(o.pool.dropOut t).dropTok t, o.prod, q', o.free, o.priv⟩) :
    ∃ (π' : FinPerm 𝔸) (u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) (m' : Cfg 𝔸 S W Fml X),
      (sys M sem E).move u acc u' ∧
      LibJoinF M sem E G π' (D ∪ N ∪ supp z.1, ρ,
        ⟨(o.pool.dropOut t).dropTok t, o.prod, q', o.free, o.priv⟩) u' m' :=
  proof_libJoinF_case_take hsem hN h hF hEm hout hr hj hprod' hd hKS'

end

end SSA.Ve4af7af9.SC.Pool
