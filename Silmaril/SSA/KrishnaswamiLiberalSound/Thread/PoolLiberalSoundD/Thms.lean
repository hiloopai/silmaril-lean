module

public import Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLiberalSoundC.Thms
import Silmaril.Proofs.SSA.KrishnaswamiLiberalSound.Thread.PoolLiberalSoundD

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLiberalSoundD.lean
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

variable {P : Finset 𝔸} {T₂ T Tm : Tbl 𝔸 W Fml}

/-- More names may be read from the first table, where the two tables agree. -/
theorem TblMg.widen (h : TblMg P T₂ T Tm) {P' : Finset 𝔸} (hPP : P ⊆ P')
    (hag : ∀ b ∈ P', b ∉ P → T₂.lk.val b = T.lk.val b ∧ T₂.th.val b = T.th.val b) :
    TblMg P' T₂ T Tm :=
  TblMg.proof_widen h hPP hag

theorem TblMg.thInsIn (h : TblMg P T₂ T Tm) {a : 𝔸} (ha : a ∈ P) (e : Fml × ThrE (Part 𝔸 W Fml)) :
    TblMg P (T₂.thIns a e) T (Tm.thIns a e) :=
  TblMg.proof_thInsIn h ha e

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

/-- **A node of the first table at a name of `P`** is the node on the merged table. -/
theorem TAct.mgIn {P : Finset 𝔸} {T₂ T Tm T₂' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml}
    {l : SSA.Pool.Lbl 𝔸 W Fml} (h : TAct sem T₂ p l T₂' p') (hm : TblMg P T₂ T Tm) (hent : (Lbl.ent l) ∈ P) :
    ∃ Tm', TAct sem Tm p l Tm' p' ∧ TblMg P T₂' T Tm' :=
  TAct.proof_mgIn h hm hent

/-- **A step of a thread of `σ₂` in its own table is a step of the one pool.**  The step is not an
action of the model; `P` has the entries of `σ₂` and the names that the step makes, which are no id
of `ρ` and no run token of the whole; a run token of the product of `σ₂` out of `P` is kept. -/
theorem Step.carryMgR {P : Finset 𝔸} {σ₂ σ₂' ρ m : Cfg 𝔸 S W Fml X} {g g₁ g₁' zm : Part 𝔸 W Fml}
    {t : 𝔸} {B N : Finset 𝔸} (h : Step M sem σ₂ g t B N σ₂')
    (hnb : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      σ₂.pool.val t ≠ some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hR : MgRel P σ₂ ρ m) (hold : σ₂.lk.dom ∪ σ₂.th.dom ⊆ P) (hBP : B ⊆ P)
    (hBρ : ∀ b ∈ B, b ∉ ρ.pool.dom ∧ b ∉ ρ.out.dom ∧ b ∉ ρ.tok.dom)
    (hz : BigJoin (m.part g) m.slots zm) (hzB : ∀ b ∈ B, b ∉ zm.2.2.2.dom)
    (hmo : Disjoint m.pool.dom m.out.dom)
    (hside : BigJoin (σ₂.part g) σ₂.slots g₁) (hside' : BigJoin (σ₂'.part g) σ₂'.slots g₁')
    (hq : ∀ a, a ∉ P → g₁'.2.2.2.val a = g₁.2.2.2.val a) :
    ∃ m', Step M sem m g t B N m' ∧ MgRel P σ₂' ρ m' :=
  Step.proof_carryMgR h hnb hR hold hBP hBρ hz hzB hmo hside hside' hq

/-- **A step of an old thread in its own table** is a step of that thread in the one pool.  It is
not marked, or marked only where `F` holds: that is in the statement of `libJoinF_move`. -/
theorem libJoinF_case_own (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hTok : TokNamed sem) (hN : E.Named G) {π : FinPerm 𝔸} {D : Finset 𝔸}
    {ρ σ₂ σ₂' : Cfg 𝔸 S W Fml X} {g₁ g₁' : Part 𝔸 W Fml} {q : E.Q} {V P : Finset 𝔸}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {m : Cfg 𝔸 S W Fml X} {z : Part 𝔸 W Fml} {t : 𝔸}
    {B N : Finset 𝔸}
    (h : LibJoinF M sem E G π (D, ρ, ⟨σ₂, g₁, q, V, P⟩) u m)
    (hF : FitsAt sem ρ (stripTok P g₁) z)
    (hst : Step M sem σ₂ (E.part q) t B N σ₂')
    (hnb : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      σ₂.pool.val t ≠ some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hprod' : BigJoin (σ₂'.part (E.part q)) σ₂'.slots g₁')
    (hq : (stripTok (P ∪ B) g₁').2 = (stripTok P g₁).2)
    (hfit : Fits sem ρ (stripTok (P ∪ B) g₁'))
    (hd : Disjoint (B \ V) (D ∪ supp z.1))
    (hKS' : Known (SSA.SC.Pool.Env.liberal M sem E fun _ => False) (D ∪ N ∪ supp z.1) ρ
      ⟨σ₂', g₁', q, V \ B, P ∪ B⟩) :
    ∃ (π' : FinPerm 𝔸) (u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) (m' : Cfg 𝔸 S W Fml X),
      (sys M sem E).step u u' ∧
      LibJoinF M sem E G π' (D ∪ N ∪ supp z.1, ρ, ⟨σ₂', g₁', q, V \ B, P ∪ B⟩) u' m' :=
  proof_libJoinF_case_own hW hE hI hsem hTok hN h hF hst hnb hprod' hq hfit hd hKS'

/-- The tokens of the whole of a pool do not change when a thread keeps the tokens of its part. -/
theorem Cfg.whole_snd_setThr {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    {p p' g z z' : Part 𝔸 W Fml} (hs : σ.pool.val t = some (c, p)) (hp : p'.2 = p.2)
    (hz : BigJoin (σ.part g) σ.slots z)
    (hz' : BigJoin ((σ.setThr t c' p').part g) (σ.setThr t c' p').slots z') : z.2 = z'.2 :=
  Cfg.proof_whole_snd_setThr hs hp hz hz'

omit [Nominal 𝔸 X] in
/-- A step of a thread beside the environment does not change the table of the pool. -/
theorem BStep.tbl_eq {σ₂ σ₂' : Cfg 𝔸 S W Fml X} {t : 𝔸} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    (h : BStep M sem σ₂ t B N l σ₂') : σ₂'.lk = σ₂.lk ∧ σ₂'.th = σ₂.th :=
  BStep.proof_tbl_eq h

omit [Nominal 𝔸 X] in
/-- A step of a thread beside the environment that makes no entry makes no id and no run token. -/
theorem BStep.ids_sub {σ₂ σ₂' : Cfg 𝔸 S W Fml X} {t : 𝔸} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    (h : BStep M sem σ₂ t B N l σ₂') (hl0 : l.made = ∅) :
    σ₂'.pool.dom ∪ σ₂'.out.dom ⊆ σ₂.pool.dom ∪ σ₂.out.dom ∧ σ₂'.tok.dom ⊆ σ₂.tok.dom :=
  BStep.proof_ids_sub h hl0

/-- **A step of an old thread that makes no entry, beside `ρ`, is a step of the one pool.**  `ρ` does
the move with the part shown; the one pool does the step with the table of `ρ` out of `P`.  At a
`stop` of a thread with no entry in the table of `ρ` the part of the formula is the unit, by `hloose`
(`stop`) or because the two products cancel (`stopRest`). -/
theorem BStep.mergeLib (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) {P : Finset 𝔸}
    {σ₂ σ₂' ρ ρ' m : Cfg 𝔸 S W Fml X} {g g₁ g₁' zm : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml X} (hb : BStep M sem σ₂ t B N l σ₂') (hl0 : l.made = ∅)
    (hR : MgRel P σ₂ ρ m) (hold : σ₂.lk.dom ∪ σ₂.th.dom ⊆ P)
    (hold' : Disjoint P (ρ.lk.dom ∪ ρ.th.dom))
    (hside : BigJoin (σ₂.part g) σ₂.slots g₁) (hside' : BigJoin (σ₂'.part g) σ₂'.slots g₁')
    (hmv : Move sem ρ (stripTok P g₁) l ρ' (stripTok P g₁')) (hfit : Fits sem ρ' (stripTok P g₁'))
    (hFm : FitsAt sem m g zm) (hρg : BigJoin (ρ.part g₁) ρ.slots zm)
    (hdz : Disjoint B (supp zm.1))
    (hloose : ∀ (a : 𝔸) (Q : Fml), zm.2.2.2.val a = some ⟨Q⟩ → a ∉ P → ρ.th.val a = none →
      ∀ p ∈ sem Q, stripTok P p = p) :
    ∃ m' N', Step M sem m g t B N' m' ∧ MgRel P σ₂' ρ' m' ∧ ρ'.pool = ρ.pool ∧
      ρ'.out = ρ.out ∧ ρ'.tok = ρ.tok ∧ ρ'.lk.dom ∪ ρ'.th.dom ⊆ ρ.lk.dom ∪ ρ.th.dom :=
  BStep.proof_mergeLib hW hM hb hl0 hR hold hold' hside hside' hmv hfit hFm hρg hdz hloose

/-- **A step of an old thread that makes no entry**, beside `ρ`, is a step of that thread in the one
pool. -/
theorem libJoinF_case_out (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hM : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) {π : FinPerm 𝔸} {D : Finset 𝔸}
    {ρ ρ' σ₂ σ₂' : Cfg 𝔸 S W Fml X} {g₁ g₁' : Part 𝔸 W Fml} {q : E.Q} {V P : Finset 𝔸}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {m : Cfg 𝔸 S W Fml X} {z : Part 𝔸 W Fml} {t : 𝔸}
    {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    (h : LibJoinF M sem E G π (D, ρ, ⟨σ₂, g₁, q, V, P⟩) u m)
    (hF : FitsAt sem ρ (stripTok P g₁) z)
    (hst : BStep M sem σ₂ t B N l σ₂') (hl0 : l.made = ∅)
    (hprod' : BigJoin (σ₂'.part (E.part q)) σ₂'.slots g₁')
    (hmv : Move sem ρ (stripTok P g₁) l ρ' (stripTok P g₁'))
    (hfit : Fits sem ρ' (stripTok P g₁'))
    (hd : Disjoint (B \ V) (D ∪ supp z.1))
    (hKS' : Known (SSA.SC.Pool.Env.liberal M sem E fun _ => False) (D ∪ N ∪ supp z.1) ρ'
      ⟨σ₂', g₁', q, V \ B, P⟩) :
    ∃ (π' : FinPerm 𝔸) (u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) (m' : Cfg 𝔸 S W Fml X),
      (sys M sem E).step u u' ∧
      LibJoinF M sem E G π' (D ∪ N ∪ supp z.1, ρ', ⟨σ₂', g₁', q, V \ B, P⟩) u' m' :=
  proof_libJoinF_case_out hW hE hI hM hsem hN h hF hst hl0 hprod' hmv hfit hd hKS'

end

end SSA.Ve4af7af9.SC.Pool
