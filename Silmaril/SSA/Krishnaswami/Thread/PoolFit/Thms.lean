module

public import Silmaril.SSA.Krishnaswami.Thread.PoolFit.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolFit

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolFit.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

namespace Tbl

variable {T : Tbl 𝔸 W Fml} {z : Part 𝔸 W Fml}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A handle, a run token and the entry of a thread that is running. -/
theorem Agree.thIns (h : T.Agree z) (a : 𝔸) (Q : Fml) :
    (T.thIns a (Q, .running)).Agree
      ((z.1, z.2.1.insert a ⟨Q⟩, z.2.2.1, z.2.2.2.insert a ⟨Q⟩) : Part 𝔸 W Fml) :=
  Agree.proof_thIns h a Q

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A thread of the table stops: its run token goes. -/
theorem Agree.thStop (h : T.Agree z) {a : 𝔸} {Q : Fml} {e : ThrE (Part 𝔸 W Fml)}
    (ha : T.th.val a = some (Q, e)) (pq : Part 𝔸 W Fml) :
    (T.thIns a (Q, .stopped pq)).Agree
      ((z.1, z.2.1, z.2.2.1, z.2.2.2.erase a) : Part 𝔸 W Fml) :=
  Agree.proof_thStop h ha pq

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- Without a handle and its entry. -/
theorem Agree.thDel (h : T.Agree z) (a : 𝔸) :
    (T.thDel a).Agree ((z.1, z.2.1.erase a, z.2.2) : Part 𝔸 W Fml) :=
  Agree.proof_thDel h a

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A whole cell and its entry. -/
theorem Agree.lkIns (h : T.Agree z) (ℓ : 𝔸) (R : Fml) (e : LockE (Part 𝔸 W Fml)) :
    (T.lkIns ℓ (R, e)).Agree
      ((z.1, z.2.1, z.2.2.1.insert ℓ (LCell.full e.isHeld R), z.2.2.2) : Part 𝔸 W Fml) :=
  Agree.proof_lkIns h ℓ R e

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- Without a cell and its entry. -/
theorem Agree.lkDel (h : T.Agree z) (ℓ : 𝔸) :
    (T.lkDel ℓ).Agree ((z.1, z.2.1, z.2.2.1.erase ℓ, z.2.2.2) : Part 𝔸 W Fml) :=
  Agree.proof_lkDel h ℓ

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A run token more, for a thread with no entry. -/
theorem Agree.runIns (h : T.Agree z) {a : 𝔸} (ha : T.th.val a = none) (Q : Fml) :
    T.Agree ((z.1, z.2.1, z.2.2.1, z.2.2.2.insert a ⟨Q⟩) : Part 𝔸 W Fml) :=
  Agree.proof_runIns h ha Q

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A run token less, for a thread that the table does not have running. -/
theorem Agree.runDel (h : T.Agree z) {a : 𝔸} (ha : ∀ Q, T.th.val a ≠ some (Q, .running)) :
    T.Agree ((z.1, z.2.1, z.2.2.1, z.2.2.2.erase a) : Part 𝔸 W Fml) :=
  Agree.proof_runDel h ha

theorem Good.thIns (h : T.Good sem) (a : 𝔸) (e : Fml × ThrE (Part 𝔸 W Fml))
    (he : ∀ p, e.2 = .stopped p → p ∈ sem e.1) : (T.thIns a e).Good sem :=
  Good.proof_thIns h a e he

theorem Good.thDel (h : T.Good sem) (a : 𝔸) : (T.thDel a).Good sem :=
  Good.proof_thDel h a

theorem Good.lkIns (h : T.Good sem) (ℓ : 𝔸) (e : Fml × LockE (Part 𝔸 W Fml))
    (hp : Precise sem e.1) (he : ∀ r, e.2 = .free r → r ∈ sem e.1) : (T.lkIns ℓ e).Good sem :=
  Good.proof_lkIns h ℓ e hp he

theorem Good.lkDel (h : T.Good sem) (ℓ : 𝔸) : (T.lkDel ℓ).Good sem :=
  Good.proof_lkDel h ℓ

end Tbl

/-- A node keeps the table good. -/
theorem TAct.good {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') (hT : T.Good sem) : T'.Good sem :=
  TAct.proof_good h hT

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A node that is not a `fork` or a `stop` makes no run token and takes none. -/
theorem Lbl.adj_plain {l : Lbl 𝔸 W Fml} (hl : l.plain) (z : Part 𝔸 W Fml) : l.adj z = z :=
  Lbl.proof_adj_plain hl z

/-- A node, done with the part at a slot that is not of the table, keeps the product defined, with
the same run tokens and the same state of the model, and the tokens agree with the new table when the run token of a `fork` is put
and that of a `stop` is taken. -/
theorem TAct.fitsAt {σ : Cfg 𝔸 S W Fml X} {g z p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    {T' : Tbl 𝔸 W Fml} {i : Slot 𝔸} (h : TAct sem σ.toTbl p l T' p') (hF : FitsAt sem σ g z)
    (hi : i ∈ σ.slots) (hie : ∀ a, i ≠ .ent a) (hil : ∀ ℓ, i ≠ .lock ℓ) (hp : σ.part g i = p) :
    ∃ z', BigJoin (Function.update ((σ.withTbl T').part g) i p') (σ.withTbl T').slots z' ∧
      T'.Agree (l.adj z') ∧ z'.2.2.2 = z.2.2.2 ∧ z'.1 = z.1 :=
  TAct.proof_fitsAt h hF hi hie hil hp

/-- A node that is not a `fork` or a `stop`, done by a thread of the pool with its part: the pool
fits again, with the same state of the model. -/
theorem TAct.fitsAt_thr_fst {σ : Cfg 𝔸 S W Fml X} {g z p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    {T' : Tbl 𝔸 W Fml} {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    (h : TAct sem σ.toTbl p l T' p') (hl : l.plain) (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (c, p)) (c' : Tree (thrSigF 𝔸 Fml S).R X) :
    ∃ z', FitsAt sem ((σ.withTbl T').setThr t c' p') g z' ∧ z'.1 = z.1 ∧ z'.2.2.2 = z.2.2.2 :=
  TAct.proof_fitsAt_thr_fst h hl hF ht c'

/-- A node that is not a `fork` or a `stop`, done by a thread of the pool with its part: the pool
fits again. -/
theorem TAct.fitsAt_thr {σ : Cfg 𝔸 S W Fml X} {g z p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    {T' : Tbl 𝔸 W Fml} {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    (h : TAct sem σ.toTbl p l T' p') (hl : l.plain) (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (c, p)) (c' : Tree (thrSigF 𝔸 Fml S).R X) :
    ∃ z', FitsAt sem ((σ.withTbl T').setThr t c' p') g z' := by
  obtain ⟨z', hz', -⟩ := h.fitsAt_thr_fst hl hF ht c'
  exact ⟨z', hz'⟩

/-- A node that is not a `fork` or a `stop`, done by the environment with its part: the pool fits
again. -/
theorem TAct.fitsAt_env {σ : Cfg 𝔸 S W Fml X} {g z g' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    {T' : Tbl 𝔸 W Fml} (h : TAct sem σ.toTbl g l T' g') (hl : l.plain) (hF : FitsAt sem σ g z) :
    ∃ z', FitsAt sem (σ.withTbl T') g' z' :=
  TAct.proof_fitsAt_env h hl hF

/-- The product without the run token of a thread. -/
theorem Cfg.bigJoin_dropTok {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} (t : 𝔸)
    (h : BigJoin (σ.part g) σ.slots z) :
    ∃ r, BigJoin ((σ.dropTok t).part g) (σ.dropTok t).slots r ∧ Join (σ.tokPart t) r z :=
  Cfg.proof_bigJoin_dropTok t h

/-- The whole without a run token that a part of it has. -/
theorem join_runTok_eq {a : 𝔸} {Q : Fml} {r z : Part 𝔸 W Fml} (h : Join (runTok W a Q) r z) :
    r = (z.1, z.2.1, z.2.2.1, z.2.2.2.erase a) :=
  proof_join_runTok_eq h

/-- A run token of a part is a run token of a larger part. -/
theorem run_mono {x z : Part 𝔸 W Fml} (h : Sub x z) {a : 𝔸} {Q : Fml}
    (hx : x.2.2.2.val a = some ⟨Q⟩) : z.2.2.2.val a = some ⟨Q⟩ :=
  runTok_sub (Sub.trans (Sub.of_join_right (join_runTok_erase hx)) h)

/-- The whole of a pool has the run tokens of its threads. -/
theorem Cfg.tok_whole {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml}
    (hz : BigJoin (σ.part g) σ.slots z) {a : 𝔸} {Q : Fml} (h : σ.tok.val a = some Q) :
    z.2.2.2.val a = some ⟨Q⟩ := by
  obtain ⟨r, -, hr⟩ := hz.take (Cfg.tok_mem_slots.2 (FMap.mem_dom_of_eq_some h))
  rw [Cfg.part_tok_of h] at hr
  exact runTok_sub ⟨r, join_comm hr⟩

/-- The whole of a pool has the run tokens of the environment. -/
theorem Cfg.env_whole {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml}
    (hz : BigJoin (σ.part g) σ.slots z) {a : 𝔸} {Q : Fml} (h : g.2.2.2.val a = some ⟨Q⟩) :
    z.2.2.2.val a = some ⟨Q⟩ := by
  obtain ⟨r, -, hr⟩ := hz.take Cfg.env_mem_slots
  exact run_mono ⟨r, join_comm hr⟩ h

/-- No thread of a pool has the run token of an id of which the whole has none. -/
theorem Cfg.tok_none_of_whole {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml}
    (hz : BigJoin (σ.part g) σ.slots z) {a : 𝔸} (h : a ∉ z.2.2.2.dom) : σ.tok.val a = none := by
  cases hQ : σ.tok.val a with
  | none => rfl
  | some Q => exact absurd (FMap.mem_dom_of_eq_some (Cfg.tok_whole hz hQ)) h

/-- A node of the environment that is not a `fork` or a `stop` is the node, without the run
token. -/
theorem EAct.tact_of_plain {T T' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    (h : EAct sem T g l T' g') (hl : l.plain) : TAct sem T g l T' g' :=
  EAct.proof_tact_of_plain h hl

/-- The id that a `fork` of the environment makes has no run token before, if the product is
defined after. -/
theorem EAct.fork_fresh {σ : Cfg 𝔸 S W Fml X} {g g' z z₁ : Part 𝔸 W Fml} {a : 𝔸} {Q : Fml}
    {T' : Tbl 𝔸 W Fml} (h : EAct sem σ.toTbl g (.fork a Q) T' g') (hF : FitsAt sem σ g z)
    (hz₁ : BigJoin ((σ.withTbl T').part g') (σ.withTbl T').slots z₁) : a ∉ z.2.2.2.dom :=
  EAct.proof_fork_fresh h hF hz₁

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A step of the pool keeps the fit, and one that is not an action of the model keeps the state
of the model.  A run token of the whole after the step is one of the whole before it, or the token
of a thread that the step has made. -/
theorem Step.fitsAt {σ σ' : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g t B N σ') (hF : FitsAt sem σ g z) :
    ∃ z', FitsAt sem σ' g z' ∧ ((∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      σ.pool.val t ≠ some (Tree.node ⟨.inl k, v⟩ κ, p)) → z'.1 = z.1) ∧
      z'.2.2.2.dom ⊆ z.2.2.2.dom ∪ N :=
  Step.proof_fitsAt h hF

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A step of the pool keeps the fit. -/
theorem Step.fits {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g t B N σ') (hF : Fits sem σ g) : Fits sem σ' g := by
  obtain ⟨z, hF⟩ := hF
  obtain ⟨z', hz', -⟩ := h.fitsAt hF
  exact ⟨z', hz'⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- `Step.fits`, with the state of the model: a step of a thread that is not at an action of the
model keeps it. -/
theorem Step.fitsAt_fst {σ σ' : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g t B N σ') (hF : FitsAt sem σ g z)
    (hnb : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      σ.pool.val t ≠ some (Tree.node ⟨.inl k, v⟩ κ, p)) :
    ∃ z', FitsAt sem σ' g z' ∧ z'.1 = z.1 := by
  obtain ⟨z', hz', hzw, -⟩ := h.fitsAt hF
  exact ⟨z', hz', hzw hnb⟩

end Pool

end SSA
