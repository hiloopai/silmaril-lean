module

public import Silmaril.SSA.KrishnaswamiForwardHeap.Product.PoolLazyFwdEnv.Thms
public import Silmaril.SSA.KrishnaswamiForwardHeap.Thread.PoolLazyFwdTok.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdEnvERestA.lean
   Revision f0941925ff744392f35ff862be1fee22e9cd6ad8. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Vf0941925.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fee_tkn_strip
    {𝔸 : Type u} [DecidableEq 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
    (P : Finset 𝔸) (x : Part 𝔸 W Fml) :
    tkn (stripTok P x) ⊆ tkn x ∧ Disjoint (tkn (stripTok P x)) P := by
  refine ⟨fun a ha => ?_, Finset.disjoint_left.2 fun a ha haP => ?_⟩
  · simp only [tkn, stripTok, FMap.without, Finset.mem_union, Finset.mem_sdiff] at ha ⊢
    tauto
  · simp only [tkn, stripTok, FMap.without, Finset.mem_union, Finset.mem_sdiff] at ha
    tauto

theorem proof_fee_bsEnv_tight
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    (hT : ∀ (q : E.Q) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Y) (acc : Bool) (q' : E.Q),
      E.move q B N l acc q' → N = B)
    {x x' : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Y}
    {acc : Bool} (h : BsEnv sem E x B N l acc x') : N = B := by
  cases h with
  | env hmE _ _ _ => exact hT _ _ _ _ _ _ hmE
  | take hmE _ _ _ _ => exact hT _ _ _ _ _ _ hmE

theorem proof_fee_move_round
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u} {Zr : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr]
    {τz : Zr → Z} {σa σa' : Cfg 𝔸 S W Fml Zr} {σb : Cfg 𝔸 S W Fml Z}
    {g g' : Part 𝔸 W Fml} {la : MvLbl 𝔸 W Fml Zr} {l₀ : MvLbl 𝔸 W Fml Y}
    (hR : RoundPool τz σa σb) (ht : σa.toTbl = σb.toTbl) (hla : LRel NoRes la l₀)
    (h : Move sem σa g la σa' g') :
    ∃ (lz : MvLbl 𝔸 W Fml Z) (σb' : Cfg 𝔸 S W Fml Z), LRel NoRes lz l₀ ∧
      Move sem σb g lz σb' g' ∧ RoundPool τz σa' σb' ∧ σa'.toTbl = σb'.toTbl := by
  have hpd : σa.pool.dom = σb.pool.dom := by
    ext t; rw [FMap.mem_dom_iff, FMap.mem_dom_iff, hR.pool t]; cases σa.pool.val t <;> simp
  have hod : σa.out.dom = σb.out.dom := by
    ext t; rw [FMap.mem_dom_iff, FMap.mem_dom_iff, hR.out t]; cases σa.out.val t <;> simp
  cases hla with
  | quiet =>
    cases h with
    | quiet hq => exact ⟨.quiet, σb, LRel.quiet, Move.quiet hq, hR, ht⟩
  | node l₁ =>
    cases h with
    | @node _ _ T' hact hn =>
      refine ⟨.node l₁, σb.withTbl T', LRel.node l₁, Move.node (by rw [← ht]; exact hact)
        (by rw [← hpd, ← hod]; exact hn), ⟨hR.pool, hR.out, hR.tok, hR.rest⟩, rfl⟩
  | cont _ _ _ hx => exact hx.elim

theorem proof_fee_lazy_move_start {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {Dl sn B : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Z} {e e' : LibSt 𝔸 S W Fml Y E.Q} {acc : Bool}
    {zl : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml Z} {l₀ : MvLbl 𝔸 W Fml Y}
    (hl : LRel NoRes l l₀)
    (hbs : BsEnv sem E (e.pool, e.prod, e.env) B B l₀ acc (e'.pool, e'.prod, e'.env))
    (hfr : e'.free = e.free) (hpv : e'.priv = e.priv)
    (hok : MvOk sem ((SSA.SC.Pool.Env.liberal M sem E F).part e) l₀ ((SSA.SC.Pool.Env.liberal M sem E F).part e'))
    (hfit : FitsAt sem σ ((SSA.SC.Pool.Env.liberal M sem E F).part e) zl)
    (hmv : Move sem σ ((SSA.SC.Pool.Env.liberal M sem E F).part e) l σ' ((SSA.SC.Pool.Env.liberal M sem E F).part e'))
    (hfit' : Fits sem σ' ((SSA.SC.Pool.Env.liberal M sem E F).part e'))
    (hd : Disjoint B (Dl ∪ supp (𝔸 := 𝔸) zl.1)) :
    (sys M sem (Env.lazyOf M sem E G Rs F)).move
      (Dl, σ, Sum.inl (LzSt.start S Y ((SSA.SC.Pool.Env.liberal M sem E F).part e) e sn)) acc
      (Dl ∪ B ∪ supp (𝔸 := 𝔸) zl.1, σ',
        Sum.inl (LzSt.start S Y ((SSA.SC.Pool.Env.liberal M sem E F).part e') e' (sn ∪ B ∪ l.names))) := by
  refine EMove.mk (l := l) ?_ ?_ ?_ ?_ hd
  · show FitsAt sem σ (SSA.Ve2a996fe.SC.Pool.LzSt.shown (LzSt.start S Y ((SSA.SC.Pool.Env.liberal M sem E F).part e) e sn)) zl
    rw [shown_start_eq]; exact hfit
  · show (Env.rest M sem (SSA.SC.Pool.Env.liberal M sem E F) G (fun q : LibSt 𝔸 S W Fml Y E.Q => q.free) Rs
      fun x => F x.env).move _ B B l acc _
    refine ⟨Or.inr (Or.inr ⟨l₀, hl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩),
      Finset.disjoint_empty_right _, Finset.disjoint_empty_right _, ?_, ?_⟩
    · exact BsEnv.env (Or.inr ⟨hbs, hfr, hpv⟩)
        (fun l' _ => by simp [LzSt.start]) hok (bigJoin_cfg0 (X := Y) _)
    · show B ⊆ sn ∪ B ∪ l.names
      exact Finset.subset_union_right.trans Finset.subset_union_left
    · intro a p _
      show stripTok ∅ p = p
      exact stripTok_empty p
  · show Move sem σ (SSA.Ve2a996fe.SC.Pool.LzSt.shown (LzSt.start S Y ((SSA.SC.Pool.Env.liberal M sem E F).part e) e sn)) l σ'
      (SSA.Ve2a996fe.SC.Pool.LzSt.shown (LzSt.start S Y ((SSA.SC.Pool.Env.liberal M sem E F).part e') e' (sn ∪ B ∪ l.names)))
    rw [shown_start_eq, shown_start_eq]; exact hmv
  · show Fits sem σ' (SSA.Ve2a996fe.SC.Pool.LzSt.shown (LzSt.start S Y ((SSA.SC.Pool.Env.liberal M sem E F).part e') e' (sn ∪ B ∪ l.names)))
    rw [shown_start_eq]; exact hfit'

end SSA.Vf0941925.SC.Pool
