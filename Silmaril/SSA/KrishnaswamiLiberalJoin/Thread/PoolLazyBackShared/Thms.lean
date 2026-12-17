module

public import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBackShared.Defs
import Silmaril.Proofs.SSA.KrishnaswamiLiberalJoin.Thread.PoolLazyBackShared

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackShared.lean
   Revision 6807f84994b3fcea242231f64cc8f6ebc6d1246e. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V6807f849.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul)
open scoped Pointwise ProdAlg

open _root_.SSA.SC.Pool (tk tk_join tk_hdl tk_cell tk_runTok tk_emp tk_eq_of_snd tk_subset_left tk_subset_right tk_subset_supp tk_subset_supp_part)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

variable {X : Type u} {Q : Type u} [MulAction (FinPerm 𝔸) Q]

omit [Infinite 𝔸] in
/-- A map read over two maps, without a name at which the first has nothing. -/
theorem orElse_erase_map {α β : Type u} {m' mo : FMap 𝔸 β} {ms : FMap 𝔸 α} {f : α → β}
    {t : 𝔸}
    (h : ∀ a, m'.val a = (mo.val a).orElse fun _ => (ms.val a).map f) (ht : mo.val t = none) :
    ∀ a, (m'.erase t).val a = (mo.val a).orElse fun _ => ((ms.erase t).val a).map f :=
  proof_orElse_erase_map h ht

omit [Infinite 𝔸] in
/-- The same, with no map. -/
theorem orElse_erase {β : Type u} {m' mo ms : FMap 𝔸 β} {t : 𝔸}
    (h : ∀ a, m'.val a = (mo.val a).orElse fun _ => ms.val a) (ht : mo.val t = none) :
    ∀ a, (m'.erase t).val a = (mo.val a).orElse fun _ => (ms.erase t).val a :=
  proof_orElse_erase h ht

/-- A finite map with a name of `P` put in, without the names of `P`. -/
theorem FMap.without_insert {β : Type*} (m : FMap 𝔸 β) {P : Finset 𝔸} {a : 𝔸} (ha : a ∈ P)
    (b : β) : (m.insert a b).without P = m.without P :=
  FMap.proof_without_insert m ha b

theorem FMap.pick_val {β : Type*} (P : Finset 𝔸) (m₁ m₂ : FMap 𝔸 β) (a : 𝔸) :
    (FMap.pick P m₁ m₂).val a = if a ∈ P then m₁.val a else m₂.val a :=
  FMap.proof_pick_val P m₁ m₂ a

theorem FMap.without_of_disjoint {β : Type*} {m : FMap 𝔸 β} {P : Finset 𝔸}
    (h : Disjoint m.dom P) : m.without P = m :=
  FMap.proof_without_of_disjoint h

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem FMap.without_union {β : Type*} (m : FMap 𝔸 β) (A B : Finset 𝔸) :
    m.without (A ∪ B) = (m.without A).without B :=
  FMap.proof_without_union m A B

/-- A permutation that fixes a name: the cell of the permuted map there. -/
theorem FMap.smul_val_fixed {β : Type*} [MulAction (FinPerm 𝔸) β] {ρ : FinPerm 𝔸} {n : 𝔸}
    (hn : ρ n = n) (m : FMap 𝔸 β) : (ρ • m).val n = (m.val n).map fun b => ρ • b :=
  FMap.proof_smul_val_fixed hn m

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A map whose entries are at names of `X` and are supported by `X` is supported by `X`. -/
theorem FMap.supports_of_vals {β : Type*} [MulAction (FinPerm 𝔸) β] {m : FMap 𝔸 β}
    {X : Set 𝔸} (h : ∀ a b, m.val a = some b → a ∈ X ∧ Supports X b) : Supports X m :=
  FMap.proof_supports_of_vals h

omit [NomSepAlg 𝔸 W] in
/-- The names of the tokens of a part are names of its tokens. -/
theorem tkn_subset_supp_snd (p : Part 𝔸 W Fml) : tkn p ⊆ supp (𝔸 := 𝔸) p.2 :=
  proof_tkn_subset_supp_snd p

/-- The names of the tokens of a run token. -/
theorem tkn_runTok (a : 𝔸) (Q : Fml) : tkn (runTok W a Q) ⊆ {a} :=
  proof_tkn_runTok a Q

/-- A held share of a cell makes the cell of a larger part held. -/
theorem held_of_ojoin {c : LCell Fml} {y z : Option (LCell Fml)} (h : OJoin (some c) y z)
    (hc : c.held = true) : ∃ c', z = some c' ∧ c'.held = true :=
  proof_held_of_ojoin h hc

/-- Two held shares of a cell do not join. -/
theorem held_clash {c c' : LCell Fml} {z : Option (LCell Fml)} (h : OJoin (some c) (some c') z)
    (hc : c.held = true) (hc' : c'.held = true) : False :=
  proof_held_clash h hc hc'

theorem TokEq.symm {m : 𝔸} {a b : Part 𝔸 W Fml} (h : TokEq m a b) : TokEq m b a :=
  TokEq.proof_symm h

theorem TokEq.trans {m : 𝔸} {a b c : Part 𝔸 W Fml} (h : TokEq m a b) (h' : TokEq m b c) :
    TokEq m a c :=
  TokEq.proof_trans h h'

/-- A join with a part that has no token at `m` keeps the tokens at `m`. -/
theorem join_tokEq {a b c : Part 𝔸 W Fml} {m : 𝔸} (h : Join a b c) (hm : m ∉ tkn b) :
    TokEq m a c :=
  proof_join_tokEq h hm

/-- Two handles do not join. -/
theorem hdl_clash {a b : Excl Fml} {z : Option (Excl Fml)} (h : OJoin (some a) (some b) z) :
    False :=
  proof_hdl_clash h

/-- A held cell of a part is a held cell of a part that it is in. -/
theorem held_sub {a b : Part 𝔸 W Fml} {n : 𝔸} {c : LCell Fml} (h : Sub a b)
    (ha : a.2.2.1.val n = some c) (hc : c.held = true) :
    ∃ c', b.2.2.1.val n = some c' ∧ c'.held = true :=
  proof_held_sub h ha hc

/-- A handle of a part is a handle of a part that it is in. -/
theorem hdl_sub' {a b : Part 𝔸 W Fml} {n : 𝔸} {e : Excl Fml} (h : Sub a b)
    (ha : a.2.1.val n = some e) : ∃ e', b.2.1.val n = some e' :=
  proof_hdl_sub' h ha

/-- Two handles of one id do not join. -/
theorem hdl_excl {a b c : Part 𝔸 W Fml} {n : 𝔸} (h : Join a b c) (ha : n ∈ a.2.1.dom)
    (hb : n ∈ b.2.1.dom) : False :=
  proof_hdl_excl h ha hb

/-- No cell joins with the whole cell. -/
theorem cell_full_excl {a b c : Part 𝔸 W Fml} {n : 𝔸} {s : Bool} {R : Fml} (h : Join a b c)
    (ha : n ∈ a.2.2.1.dom) (hb : b.2.2.1.val n = some (LCell.full s R)) : False :=
  proof_cell_full_excl h ha hb

/-- The names of the tokens of a part are those of a part that it is in. -/
theorem tkn_mono {a c : Part 𝔸 W Fml} (h : Sub a c) : tkn a ⊆ tkn c :=
  proof_tkn_mono h

/-- The tokens of a join. -/
theorem tkn_join {a b c : Part 𝔸 W Fml} (h : Join a b c) : tkn c = tkn a ∪ tkn b :=
  proof_tkn_join h

/-- (W1) of the tokens. -/
theorem supp_tok_join {a b c : Part 𝔸 W Fml} (h : Join a b c) :
    supp (𝔸 := 𝔸) c.2 = supp a.2 ∪ supp b.2 :=
  proof_supp_tok_join h

theorem supp_tok_left {a b c : Part 𝔸 W Fml} (h : Join a b c) :
    supp (𝔸 := 𝔸) a.2 ⊆ supp c.2 :=
  proof_supp_tok_left h

theorem hdls_at {a b c : Part 𝔸 W Fml} (h : Join a b c) (n : 𝔸) :
    OJoin (a.2.1.val n) (b.2.1.val n) (c.2.1.val n) :=
  proof_hdls_at h n

theorem tkn_emp : tkn (emp : Part 𝔸 W Fml) = ∅ :=
  proof_tkn_emp

theorem tkn_subset_supp (p : Part 𝔸 W Fml) : tkn p ⊆ supp (𝔸 := 𝔸) p :=
  proof_tkn_subset_supp p

theorem tkn_hdl (a : 𝔸) (φ : Fml) : tkn (hdl W a φ) = {a} :=
  proof_tkn_hdl a φ

theorem tkn_cell (ℓ : 𝔸) (c : LCell Fml) : tkn (cell W ℓ c) = {ℓ} :=
  proof_tkn_cell ℓ c

theorem ojoin_held {a : LCell Fml} {y z : Option (LCell Fml)} (h : OJoin (some a) y z) :
    ∃ c, z = some c ∧ (a.held = true → c.held = true) :=
  proof_ojoin_held h

/-- The part of a node with a cell has a cell there, held if the cell is. -/
theorem cell_held_of_join {p₀ p : Part 𝔸 W Fml} {ℓ : 𝔸} {cl : LCell Fml}
    (h : Join p₀ (cell W ℓ cl) p) :
    ∃ c, p.2.2.1.val ℓ = some c ∧ (cl.held = true → c.held = true) :=
  proof_cell_held_of_join h

/-- The names of the tokens of a part are names of the part. -/
theorem supp_snd_subset (p : Part 𝔸 W Fml) : supp (𝔸 := 𝔸) p.2 ⊆ supp p :=
  proof_supp_snd_subset p

/-- A join without the tokens of a set. -/
theorem stripTok_join {P : Finset 𝔸} {a b c : Part 𝔸 W Fml} (h : Join a b c) :
    Join (stripTok P a) (stripTok P b) (stripTok P c) :=
  proof_stripTok_join h

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A part with no token in `P` is itself without the tokens of `P`. -/
theorem stripTok_eq_of_disjoint {P : Finset 𝔸} {p : Part 𝔸 W Fml} (h : Disjoint (tkn p) P) :
    stripTok P p = p :=
  proof_stripTok_eq_of_disjoint h

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- Without a run token at a name of `P`, the part without the tokens of `P` is the same. -/
theorem stripTok_erase_run {P : Finset 𝔸} {t : 𝔸} (ht : t ∈ P) (g : Part 𝔸 W Fml) :
    stripTok P ((g.1, g.2.1, g.2.2.1, g.2.2.2.erase t) : Part 𝔸 W Fml) = stripTok P g :=
  proof_stripTok_erase_run ht g

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- The run token of a name outside `P` is kept. -/
theorem stripTok_run_of {P : Finset 𝔸} {t : 𝔸} (ht : t ∉ P) (g : Part 𝔸 W Fml) :
    (stripTok P g).2.2.2.val t = g.2.2.2.val t :=
  proof_stripTok_run_of ht g

omit [Infinite 𝔸] [Nominal 𝔸 Fml] in
/-- A run token at a name outside `P` is kept whole. -/
theorem stripTok_runTok {P : Finset 𝔸} {t : 𝔸} (ht : t ∉ P) (Q : Fml) :
    stripTok P (runTok W t Q) = runTok W t Q :=
  proof_stripTok_runTok ht Q

/-- A part joined with tokens at names of `A` only: the two have the same tokens outside `A`, and the
same state of the model. -/
theorem stripTok_eq_of_join {y u z : Part 𝔸 W Fml} {A : Finset 𝔸} (h : Join y u z)
    (hu1 : u.1 = emp) (hu : tkn u ⊆ A) : stripTok A y = stripTok A z :=
  proof_stripTok_eq_of_join h hu1 hu

/-- The tokens outside `P`, from those outside a part `A` of `P`. -/
theorem stripTok_mono {y z : Part 𝔸 W Fml} {A P : Finset 𝔸} (h : stripTok A y = stripTok A z)
    (hAP : A ⊆ P) : stripTok P y = stripTok P z :=
  proof_stripTok_mono h hAP

/-- Leaving out names at which a part has no token changes nothing. -/
theorem stripTok_union_fresh {g : Part 𝔸 W Fml} {P B : Finset 𝔸} (h : Disjoint (tkn g) B) :
    stripTok (P ∪ B) g = stripTok P g :=
  proof_stripTok_union_fresh h

/-- Four parts, regrouped. -/
theorem join_4 {L : Type*} [SepAlg L] {a b c d ab cd z : L} (h1 : Join a b ab) (h2 : Join c d cd)
    (h3 : Join ab cd z) : ∃ ac bd, Join a c ac ∧ Join b d bd ∧ Join ac bd z :=
  proof_join_4 h1 h2 h3

/-- Two joins with the same second part and first parts with the same tokens have the same tokens. -/
theorem snd_join_eq {a a' b c c' : Part 𝔸 W Fml} (h : Join a b c) (h' : Join a' b c')
    (e : a.2 = a'.2) : c.2 = c'.2 :=
  proof_snd_join_eq h h' e

/-- **A node, without the tokens of a set** that has not the name of its entry, nor a token of the part of
its label. -/
theorem TAct.strip {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml} {P : Finset 𝔸}
    (h : TAct sem T p l T' p') (hn : (Lbl.ent l) ∉ P) (hg : Disjoint (tkn (Lbl.gv l)) P) :
    TAct sem T (stripTok P p) l T' (stripTok P p') :=
  TAct.proof_strip h hn hg

/-- **A join, from the join without the tokens of `P`**, and joins at the names of `P`, those of `X`. -/
theorem unstrip_join {a b c X : Part 𝔸 W Fml} {P : Finset 𝔸}
    (h : Join (stripTok P a) (stripTok P b) c)
    (hX : ∀ m ∈ P, OJoin (a.2.1.val m) (b.2.1.val m) (X.2.1.val m) ∧
      OJoin (a.2.2.1.val m) (b.2.2.1.val m) (X.2.2.1.val m) ∧
      OJoin (a.2.2.2.val m) (b.2.2.2.val m) (X.2.2.2.val m)) :
    ∃ c', Join a b c' ∧ stripTok P c' = c :=
  proof_unstrip_join h hX

/-- A part with no token in `P` is the part without the tokens of `P`. -/
theorem stripTok_of_disjoint {q : Part 𝔸 W Fml} {P : Finset 𝔸} (h : Disjoint (tkn q) P) :
    stripTok P q = q :=
  proof_stripTok_of_disjoint h

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem stripTok_union (A B : Finset 𝔸) (g : Part 𝔸 W Fml) :
    stripTok (A ∪ B) g = stripTok B (stripTok A g) :=
  proof_stripTok_union A B g

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- **The old threads have no run token at the id of a run token of the pool**, if the id is no entry
that the old threads or the rest made: the two tokens would both be in the whole of the source. -/
theorem old_tok_none {Q₀ : Type u} {σ : Cfg 𝔸 S W Fml Z}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q₀)} {g z gE : Part 𝔸 W Fml} {t : 𝔸} {Q : Fml}
    (hfit : FitsAt sem σ g z) (hg : g.2 = x.shown.2)
    (hprod : BigJoin (x.pool.part (stripTok x.env.priv x.env.prod)) x.pool.slots x.prod)
    (hlib : BigJoin (x.env.pool.part gE) x.env.pool.slots x.env.prod)
    (htok : σ.tok.val t = some Q) (h1 : t ∉ x.env.priv) (h2 : t ∉ x.priv) :
    x.env.pool.tok.val t = none :=
  proof_old_tok_none hfit hg hprod hlib htok h1 h2

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
/-- After a `stop` of a thread with an entry that is running: the part goes to the entry, and the run
token goes. -/
theorem Cfg.prod_stop_own {X : Type u} {σ₂ : Cfg 𝔸 S W Fml X} {g P : Part 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {Q : Fml}
    (hP : BigJoin (σ₂.part g) σ₂.slots P) (ht : σ₂.pool.val t = some (c, p))
    (hth : σ₂.th.val t = some (Q, .running)) (htok : σ₂.tok.val t = some Q) :
    BigJoin ((((σ₂.withTbl (σ₂.toTbl.thIns t (Q, .stopped p))).dropThr t).dropTok t).part g)
      (((σ₂.withTbl (σ₂.toTbl.thIns t (Q, .stopped p))).dropThr t).dropTok t).slots
      ((P.1, P.2.1, P.2.2.1, P.2.2.2.erase t) : Part 𝔸 W Fml) :=
  Cfg.proof_prod_stop_own hP ht hth htok

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
/-- After a `stop` of a thread with no entry: the part goes to the rest, and the run token goes. -/
theorem Cfg.prod_stopRest {X : Type u} {σ₂ : Cfg 𝔸 S W Fml X} {g P : Part 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {Q : Fml}
    (hP : BigJoin (σ₂.part g) σ₂.slots P) (ht : σ₂.pool.val t = some (c, p))
    (htok : σ₂.tok.val t = some Q) :
    ∃ r', Join p σ₂.rest r' ∧ BigJoin ((((σ₂.dropThr t).setRest r').dropTok t).part g)
      (((σ₂.dropThr t).setRest r').dropTok t).slots
      ((P.1, P.2.1, P.2.2.1, P.2.2.2.erase t) : Part 𝔸 W Fml) :=
  Cfg.proof_prod_stopRest hP ht htok

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
/-- After a `stop` by `out`: the part leaves the pool, and the run token goes. -/
theorem Cfg.prod_stop_out {X : Type u} {σ₂ : Cfg 𝔸 S W Fml X} {g P : Part 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {Q : Fml}
    (hP : BigJoin (σ₂.part g) σ₂.slots P) (ht : σ₂.pool.val t = some (c, p))
    (htok : σ₂.tok.val t = some Q) :
    ∃ E : Part 𝔸 W Fml, Join p E P ∧
      Join ((E.1, E.2.1, E.2.2.1, E.2.2.2.erase t) : Part 𝔸 W Fml) (runTok W t Q) E ∧
      BigJoin (((σ₂.dropThr t).dropTok t).part g) ((σ₂.dropThr t).dropTok t).slots
        ((E.1, E.2.1, E.2.2.1, E.2.2.2.erase t) : Part 𝔸 W Fml) :=
  Cfg.proof_prod_stop_out hP ht htok

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
/-- After `EAct.stop`: the table has the thread stopped with the part. -/
theorem fits_stop_tgt {X : Type u} {σ : Cfg 𝔸 S W Fml X} {gs g₁ gs'' z p : Part 𝔸 W Fml} {t : 𝔸}
    {Q : Fml} (hF : FitsAt sem σ gs z) (hth : σ.th.val t = some (Q, .running)) (hpQ : p ∈ sem Q)
    (h1 : Join g₁ (runTok W t Q) gs) (h2 : Join p gs'' g₁) :
    Fits sem (σ.withTbl (σ.toTbl.thIns t (Q, .stopped p))) gs'' :=
  proof_fits_stop_tgt hF hth hpQ h1 h2

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
/-- After `EAct.gone`: the table is the same. -/
theorem fits_gone_tgt {X : Type u} {σ : Cfg 𝔸 S W Fml X} {gs gs'' z : Part 𝔸 W Fml} {t : 𝔸}
    {Q : Fml} (hF : FitsAt sem σ gs z) (hth : σ.th.val t = none)
    (h1 : Join gs'' (runTok W t Q) gs) : Fits sem σ gs'' :=
  proof_fits_gone_tgt hF hth h1

/-- A name outside a support of a pool is no thread, no result, no run token and no entry of it. -/
theorem Cfg.fresh_of_supports {X : Type u} [Nominal 𝔸 X] {σ : Cfg 𝔸 S W Fml X} {D : Finset 𝔸}
    (h : Supports (↑D : Set 𝔸) σ) {m : 𝔸} (hm : m ∉ D) :
    m ∉ σ.pool.dom ∧ m ∉ σ.out.dom ∧ m ∉ σ.tok.dom ∧ σ.lk.val m = none ∧
      σ.th.val m = none :=
  Cfg.proof_fresh_of_supports h hm

theorem CellFree.join {n : 𝔸} {a b c : Part 𝔸 W Fml} (h : Join a b c) (ha : CellFree n a)
    (hb : CellFree n b) : CellFree n c :=
  CellFree.proof_join h ha hb

theorem CellFree.emp (n : 𝔸) : CellFree n (emp : Part 𝔸 W Fml) :=
  CellFree.proof_emp n

theorem CellFree.bigJoin {ι : Type*} [DecidableEq ι] {n : 𝔸} {f : ι → Part 𝔸 W Fml}
    {s : Finset ι} {w : Part 𝔸 W Fml} (h : BigJoin f s w) (hf : ∀ i ∈ s, CellFree n (f i)) :
    CellFree n w :=
  CellFree.proof_bigJoin h hf

theorem CellFree.of_sub_none {n : 𝔸} {y w : Part 𝔸 W Fml} (h : Sub y w)
    (hw : w.2.2.1.val n = none) : CellFree n y :=
  CellFree.proof_of_sub_none h hw

theorem CellFree.of_sub {n : 𝔸} {y w : Part 𝔸 W Fml} (h : Sub y w) (hw : CellFree n w) :
    CellFree n y :=
  CellFree.proof_of_sub h hw

theorem sub_of_slot {ι : Type*} [DecidableEq ι] {f : ι → Part 𝔸 W Fml} {s : Finset ι}
    {w : Part 𝔸 W Fml} {i : ι} (h : BigJoin f s w) (hi : i ∈ s) : Sub (f i) w :=
  proof_sub_of_slot h hi

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- The product of a pool, with the environment and the rest apart. -/
theorem Cfg.bj_decomp {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml}
    (h : BigJoin (σ.part g) σ.slots z) :
    ∃ R₁ t, BigJoin (σ.part emp) ((σ.slots.erase .env).erase .rest) R₁ ∧ Join σ.rest R₁ t ∧
      Join g t z :=
  Cfg.proof_bj_decomp h

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- The product of a pool, from the environment, the rest and the other slots. -/
theorem Cfg.bj_comp {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z R₁ t : Part 𝔸 W Fml}
    (h1 : BigJoin (σ.part emp) ((σ.slots.erase .env).erase .rest) R₁) (h2 : Join σ.rest R₁ t)
    (h3 : Join g t z) : BigJoin (σ.part g) σ.slots z :=
  Cfg.proof_bj_comp h1 h2 h3

/-- The parts of the phantoms, where the table of the pool changes at names whose part is the unit. -/
theorem phantom_congr {Q : Type u} {σ σ₁ : Cfg 𝔸 S W Fml Z} {y : LzSt 𝔸 S W Fml Y Q}
    {ph : Part 𝔸 W Fml}
    (h : BigJoin (fun a => ((y.pool.th.val a).map fun e => e.2.part).getD emp)
      (y.pool.th.dom.filter fun a => a ∉ y.priv ∧ a ∉ σ.th.dom) ph)
    (hph : ∀ a ∈ y.pool.th.dom, a ∉ y.priv → (a ∈ σ₁.th.dom ↔ a ∈ σ.th.dom) ∨
      ((y.pool.th.val a).map fun e => e.2.part).getD emp = emp) :
    BigJoin (fun a => ((y.pool.th.val a).map fun e => e.2.part).getD emp)
      (y.pool.th.dom.filter fun a => a ∉ y.priv ∧ a ∉ σ₁.th.dom) ph :=
  proof_phantom_congr h hph

/-- **A `stop` with an entry, where the part stayed in the pool**: the product before is the product
after with the run token, and the part shown before is the part shown after with the part `p` and the
run token. Then `p` is empty. -/
theorem part_emp_of_stop {g₀ g₁' p M : Part 𝔸 W Fml} {P H : Finset 𝔸} {a : 𝔸} {Q Q' : Fml}
    (hX : Join g₁' (runTok W a Q) g₀) (haP : a ∉ P)
    (hA : Join (markHeld H (stripTok P g₁')) p M)
    (hB : Join M (runTok W a Q') (markHeld H (stripTok P g₀))) : p = emp :=
  proof_part_emp_of_stop hX haP hA hB

/-- The names that a permutation of the bindings to come gives a name seen: names known, or names
that are bound later. -/
theorem bdPerm_seen {Q : Type u} {pre : List (𝔸 × 𝔸)} {x : LzSt 𝔸 S W Fml Y Q} {D : Finset 𝔸}
    (hP : Proph pre x) (hwD : x.wait ⊆ D) {n : 𝔸} (hn : n ∈ D) :
    bdPerm pre n ∈ D ∪ (pre.map Prod.snd).toFinset :=
  proof_bdPerm_seen hP hwD hn

/-- **The names of the target**: the pool of the target is supported by the names known and the names
bound later, and the part of the liberal environment of the target by the names known. -/
theorem target_supports (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {pre : List (𝔸 × 𝔸)} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (hP : Proph pre y)
    (hPool : BackPool (bdPerm pre) σ y σ') (hTbl : BackTbl (bdPerm pre) gh.Pc σ y σ')
    (hLib : BackLib fz (pre.map Prod.snd).toFinset gh.Pc D σ y.env (E.part y.env.env) x')
    (hInv : BackInv sem own G gh D σ y ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env)
      (E.part y.env.env))
    (hσD : Supports (↑D : Set 𝔸) σ) (hyD : Supports (↑D : Set 𝔸) y) :
    Supports (↑(D ∪ (pre.map Prod.snd).toFinset) : Set 𝔸) σ' ∧
      Supports (↑D : Set 𝔸) ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') :=
  proof_target_supports H hP hPool hTbl hLib hInv hσD hyD

/-- A node changes the table at the name of its entry only. -/
theorem TAct.val_ne {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') {m : 𝔸} (hm : m ≠ (Lbl.ent l)) :
    T'.lk.val m = T.lk.val m ∧ T'.th.val m = T.th.val m :=
  TAct.proof_val_ne h hm

/-- **A node on a table is the same node on a table that has the same entry at the name of the
node**, with the result changed at that name only. -/
theorem TAct.lift {T T₂ T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') (hlk : T₂.lk.val (Lbl.ent l) = T.lk.val (Lbl.ent l))
    (hth : T₂.th.val (Lbl.ent l) = T.th.val (Lbl.ent l)) :
    ∃ T₂', TAct sem T₂ p l T₂' p' ∧
      (∀ m, T₂'.lk.val m = if m = (Lbl.ent l) then T'.lk.val m else T₂.lk.val m) ∧
      (∀ m, T₂'.th.val m = if m = (Lbl.ent l) then T'.th.val m else T₂.th.val m) :=
  TAct.proof_lift h hlk hth

/-- **A node done with the part at a slot that is not of the table**, in a product `z` that need not
agree with the table: the product stays defined, with the same tokens but at the name of the node, the
same run tokens and the same state of the model.  What the agreement gave is asked: the names that the
node makes have no token in `z`, and at an `acquire` the cell of `z` is not held. -/
theorem TAct.prodAt {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z p p' : Part 𝔸 W Fml}
    {l : SSA.Pool.Lbl 𝔸 W Fml} {T' : Tbl 𝔸 W Fml} {i : Slot 𝔸} (h : TAct sem σ.toTbl p l T' p')
    (hz : BigJoin (σ.part g) σ.slots z) (hi : i ∈ σ.slots) (hie : ∀ a, i ≠ .ent a)
    (hil : ∀ ℓ, i ≠ .lock ℓ) (hp : σ.part g i = p)
    (hnew : ∀ a ∈ l.made, a ∉ z.2.1.dom ∧ a ∉ z.2.2.1.dom)
    (hacq : ∀ ℓ r, l = .acquire ℓ r → ∀ cz, z.2.2.1.val ℓ = some cz → cz.held = false) :
    ∃ z', BigJoin (Function.update ((σ.withTbl T').part g) i p') (σ.withTbl T').slots z' ∧
      stripTok {(Lbl.ent l)} z' = stripTok {(Lbl.ent l)} z ∧ z'.2.2.2 = z.2.2.2 :=
  TAct.proof_prodAt h hz hi hie hil hp hnew hacq

/-- **A node keeps the tokens at a name** that is not the name of its entry, nor a name of a token of the
part of its label. -/
theorem TAct.tokEq {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml} {m : 𝔸}
    (h : TAct sem T p l T' p') (hn : m ≠ (Lbl.ent l)) (hg : m ∉ tkn (Lbl.gv l)) : TokEq m p' p :=
  TAct.proof_tokEq h hn hg

/-- A node changes the table only at the name of its entry: the lock of a node on a lock, the thread
of another node. -/
theorem TAct.tbl_eq {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') :
    (∀ m, ¬ (m = (Lbl.ent l) ∧ (Lbl.isLk l) = true) → T'.lk.val m = T.lk.val m) ∧
      (∀ m, ¬ (m = (Lbl.ent l) ∧ (Lbl.isLk l) = false) → T'.th.val m = T.th.val m) :=
  TAct.proof_tbl_eq h

/-- The entry of a node is in the table, if the node makes none. -/
theorem TAct.ent_mem {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') (hm : l.made = ∅) :
    (Lbl.ent l) ∈ T.lk.dom ∪ T.th.dom :=
  TAct.proof_ent_mem h hm

/-- **A node on another table** that has the same entry at the name of the node (for a `detach`, an
entry with the same formula and the empty part).  The table after is the other table, changed at the
name as the first was. -/
theorem TAct.retable {T T' T₂ : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p')
    (hlk : (Lbl.isLk l) = true → T₂.lk.val (Lbl.ent l) = T.lk.val (Lbl.ent l))
    (hth : (Lbl.isLk l) = false → T₂.th.val (Lbl.ent l) = T.th.val (Lbl.ent l) ∨
      ((∃ a, l = .detach a) ∧ ∃ Q e e₂, T.th.val (Lbl.ent l) = some (Q, e) ∧
        T₂.th.val (Lbl.ent l) = some (Q, e₂) ∧ e₂.part = emp)) :
    ∃ T₂', TAct sem T₂ p l T₂' p' ∧
      (∀ m, T₂'.lk.val m = if m = (Lbl.ent l) ∧ (Lbl.isLk l) = true then T'.lk.val m else T₂.lk.val m) ∧
      (∀ m, T₂'.th.val m = if m = (Lbl.ent l) ∧ (Lbl.isLk l) = false then T'.th.val m else T₂.th.val m) :=
  TAct.proof_retable h hlk hth

/-- **A node done with a part of the part of the environment** `g = a · b`: the pool fits after it, with
`a' · b`.  The tree `c₀` is any tree: the proof puts a thread with the part `a` beside the pool. -/
theorem TAct.fit_frame {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z a b a' : Part 𝔸 W Fml}
    {l : SSA.Pool.Lbl 𝔸 W Fml} {T' : Tbl 𝔸 W Fml} (c₀ : Tree (thrSigF 𝔸 Fml S).R X)
    (hF : FitsAt sem σ g z) (hg : Join a b g) (h : TAct sem σ.toTbl a l T' a') (hl : l.plain) :
    ∃ g' z', Join a' b g' ∧ FitsAt sem (σ.withTbl T') g' z' :=
  TAct.proof_fit_frame c₀ hF hg h hl

/-- A node of a tree, after its results are read at another type. -/
theorem NodeOf.bind {X X' : Type u} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {l : SSA.Pool.Lbl 𝔸 W Fml}
    {B N : Finset 𝔸} (h : NodeOf c l B N c') (f : X → Tree (thrSigF 𝔸 Fml S).R X') :
    NodeOf (Tree.bind c f) l B N (Tree.bind c' f) :=
  NodeOf.proof_bind h f

/-- A `join` or a `detach` takes the thread out of the table. -/
theorem TAct.th_ent_none {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') (hlk : (Lbl.isLk l) = false) (hmade : l.made = ∅) (hpl : l.plain) :
    T'.th.val (Lbl.ent l) = none :=
  TAct.proof_th_ent_none h hlk hmade hpl

/-- A `join` or a `detach` is on a thread of the table. -/
theorem TAct.th_ent_mem {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') (hlk : (Lbl.isLk l) = false) (hmade : l.made = ∅) (hpl : l.plain) :
    (Lbl.ent l) ∈ T.th.dom :=
  TAct.proof_th_ent_mem h hlk hmade hpl

/-- The table of the target reads the table of the pool at a lock, when the own table has no free copy
and no entry that the rest made there, and the lock is not of `Pc` and not parked. -/
theorem rhs_lk_eq {Q : Type u} {ρ : FinPerm 𝔸} {Pc : Finset 𝔸} {y : LzSt 𝔸 S W Fml Y Q} {n : 𝔸}
    (X : Option (Fml × LockE (Part 𝔸 W Fml)))
    (hs : ∀ e, (ρ • y.pool).lk.val n = some e → n ∉ y.priv ∧ e.2.isHeld = true)
    (hn : (ρ • y.pool).lk.val n = none → n ∉ Pc ∧ n ∉ y.park.2.2.1.dom) :
    (match (ρ • y.pool).lk.val n with
      | some e => if n ∈ y.priv ∨ e.2.isHeld = false then some e else X
      | none => if n ∈ Pc ∨ n ∈ y.park.2.2.1.dom then none else X) = X :=
  proof_rhs_lk_eq X hs hn

/-- The table of the target reads the table of the pool at a thread, when the own table has no entry
there, and the thread is not of `Pc` and not parked. -/
theorem rhs_th_eq {Q : Type u} {ρ : FinPerm 𝔸} {Pc : Finset 𝔸} {y : LzSt 𝔸 S W Fml Y Q} {n : 𝔸}
    (X Xo : Option (Fml × ThrE (Part 𝔸 W Fml))) (P : Prop) [Decidable P]
    (h1 : n ∉ (ρ • y.pool).th.dom) (h2 : n ∉ Pc) (h3 : n ∉ y.park.2.1.dom) :
    (if n ∈ (ρ • y.pool).th.dom then (if P then Xo else none)
      else if n ∈ Pc ∨ n ∈ y.park.2.1.dom then none else X) = X :=
  proof_rhs_th_eq X Xo P h1 h2 h3

/-- **The product of the liberal environment of the target is that of the old threads with the part
`C` of the pool of the source**: its threads, its run tokens, its rest and its entries of `Pc`.  It is
so for every part of `E`. -/
theorem BackLib.split {Q : Type u} {fz : Z → Y} {U Pc D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {o : LibSt 𝔸 S W Fml Y Q} {gE : Part 𝔸 W Fml} {x' : LibSt 𝔸 S W Fml Y Q}
    (hL : BackLib fz U Pc D σ o gE x') (hPc : Disjoint Pc (o.pool.lk.dom ∪ o.pool.th.dom))
    (ho : BigJoin (o.pool.part gE) o.pool.slots o.prod) :
    ∃ C, Join o.prod C x'.prod ∧ ∀ g₀ X Y, BigJoin (o.pool.part g₀) o.pool.slots X → Join X C Y →
      BigJoin (x'.pool.part g₀) x'.pool.slots Y :=
  BackLib.proof_split hL hPc ho

/-- The handle shown at a name that the rest did not make: that of the product. -/
theorem LzSt.shown_hdl {Q : Type u} (x : LzSt 𝔸 S W Fml Y Q) {n : 𝔸} (h : n ∉ x.priv) :
    x.shown.2.1.val n = x.prod.2.1.val n :=
  LzSt.proof_shown_hdl x h

/-- The cell shown at a name that is no lock of the own table, and that the rest did not make. -/
theorem LzSt.shown_cell_out {Q : Type u} (x : LzSt 𝔸 S W Fml Y Q) {n : 𝔸}
    (h1 : n ∉ x.pool.lk.dom) (h2 : n ∉ x.priv) :
    x.shown.2.2.1.val n = x.prod.2.2.1.val n :=
  LzSt.proof_shown_cell_out x h1 h2

/-- The tokens parked are in the product. -/
theorem BackInv.park_sub {Q : Type u} [MulAction (FinPerm 𝔸) Q] {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} {gL gE : Part 𝔸 W Fml}
    (hI : BackInv sem own G gh D σ x gL gE) : Sub x.park x.prod :=
  BackInv.proof_park_sub hI

/-- The permutation of the bindings to come fixes the names of the own table. -/
theorem BackInv.fix_own {Q : Type u} [MulAction (FinPerm 𝔸) Q] {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} {gL gE : Part 𝔸 W Fml}
    {pre : List (𝔸 × 𝔸)} (hI : BackInv sem own G gh D σ x gL gE) (hP : Proph pre x) :
    (∀ ℓ, (bdPerm pre • x.pool).lk.val ℓ = (x.pool.lk.val ℓ).map (bdPerm pre • ·)) ∧
      (∀ a, (bdPerm pre • x.pool).th.val a = (x.pool.th.val a).map (bdPerm pre • ·)) :=
  BackInv.proof_fix_own hI hP

/-- **The table of the target after**, from the table before, where the two pools and the two tables
of the target are as before but at one name. -/
theorem BackTbl.update {Q : Type u} [MulAction (FinPerm 𝔸) Q] {ρ : FinPerm 𝔸} {Pc : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {y x₁ : LzSt 𝔸 S W Fml Y Q} {σ' σ'' : Cfg 𝔸 S W Fml Y}
    (h : BackTbl ρ Pc σ y σ') (n : 𝔸) (hT : x₁.pool.toTbl = y.pool.toTbl) (hpriv : x₁.priv = y.priv)
    (hpark : x₁.park = y.park)
    (hlk : ∀ b, b ≠ n → σ₁.lk.val b = σ.lk.val b ∧ σ''.lk.val b = σ'.lk.val b)
    (hth : ∀ b, b ≠ n → σ₁.th.val b = σ.th.val b ∧ σ''.th.val b = σ'.th.val b)
    (hlkn : σ''.lk.val n =
      match (ρ • y.pool).lk.val n with
      | some e => if n ∈ y.priv ∨ e.2.isHeld = false then some e else σ₁.lk.val n
      | none => if n ∈ Pc ∨ n ∈ y.park.2.2.1.dom then none else σ₁.lk.val n)
    (hthn : σ''.th.val n =
      if n ∈ (ρ • y.pool).th.dom then
        (if n ∈ y.priv ∨ n ∈ σ₁.th.dom then (ρ • y.pool).th.val n else none)
      else if n ∈ Pc ∨ n ∈ y.park.2.1.dom then none else σ₁.th.val n) :
    BackTbl ρ Pc σ₁ x₁ σ'' :=
  BackTbl.proof_update h n hT hpriv hpark hlk hth hlkn hthn

theorem mem_tkn_hdl {x : Part 𝔸 W Fml} {n : 𝔸} (h : n ∈ x.2.1.dom) : n ∈ tkn x :=
  proof_mem_tkn_hdl h

theorem mem_tkn_cell {x : Part 𝔸 W Fml} {n : 𝔸} (h : n ∈ x.2.2.1.dom) : n ∈ tkn x :=
  proof_mem_tkn_cell h

end

end SSA.V6807f849.SC.Pool
