module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnstop.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Thread.PoolUnstop

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolUnstop.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

section Carries

variable {a : 𝔸} {Q : Fml} {ca : Tree (thrSigF 𝔸 Fml S).R X} {pq : Part 𝔸 W Fml}
  {ρ τ : Cfg 𝔸 S W Fml X}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Unst.withTbl (h : Unst a Q ca pq ρ τ) {T : Tbl 𝔸 W Fml} (hT : T.th.val a = ρ.th.val a) :
    Unst a Q ca pq (ρ.withTbl T) (τ.withTbl (T.thSet a (some (Q, .running)))) :=
  Unst.proof_withTbl h hT

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Unst.setThr (h : Unst a Q ca pq ρ τ) {s : 𝔸} (hs : s ≠ a)
    (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) :
    Unst a Q ca pq (ρ.setThr s c p) (τ.setThr s c p) :=
  Unst.proof_setThr h hs c p

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Unst.dropThr (h : Unst a Q ca pq ρ τ) {s : 𝔸} (hs : s ≠ a) :
    Unst a Q ca pq (ρ.dropThr s) (τ.dropThr s) :=
  Unst.proof_dropThr h hs

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Unst.putOut (h : Unst a Q ca pq ρ τ) {s : 𝔸} (hs : s ≠ a) (x : X) (p : Part 𝔸 W Fml) :
    Unst a Q ca pq (ρ.putOut s x p) (τ.putOut s x p) :=
  Unst.proof_putOut h hs x p

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Unst.dropOut (h : Unst a Q ca pq ρ τ) (s : 𝔸) :
    Unst a Q ca pq (ρ.dropOut s) (τ.dropOut s) :=
  Unst.proof_dropOut h s

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Unst.setTok (h : Unst a Q ca pq ρ τ) {s : 𝔸} (hs : s ≠ a) (Q' : Fml) :
    Unst a Q ca pq (ρ.setTok s Q') (τ.setTok s Q') :=
  Unst.proof_setTok h hs Q'

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Unst.dropTok (h : Unst a Q ca pq ρ τ) {s : 𝔸} (hs : s ≠ a) :
    Unst a Q ca pq (ρ.dropTok s) (τ.dropTok s) :=
  Unst.proof_dropTok h hs

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Unst.setRest (h : Unst a Q ca pq ρ τ) (r : Part 𝔸 W Fml) :
    Unst a Q ca pq (ρ.setRest r) (τ.setRest r) :=
  Unst.proof_setRest h r

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- The relation is kept by what the other threads do. -/
theorem unst_carries :
    CarriesTh (Unst (S := S) (X := X) a Q ca pq) (fun s => s ≠ a) a (some (Q, .running)) :=
  proof_unst_carries

end Carries

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

section Lift

variable {a : 𝔸} {Q : Fml} {ca : Tree (thrSigF 𝔸 Fml S).R X} {pq : Part 𝔸 W Fml}
  {ρ ρ' τ : Cfg 𝔸 S W Fml X} {g g' z z' : Part 𝔸 W Fml} {B N : Finset 𝔸}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **A step of the pool after the `stop` is a step of the pool before it**, for a thread that is
not at a `join` or a `detach` of `a` with the handle in its part. -/
theorem Step.unstop {s : 𝔸} (h : Step M sem ρ g s B N ρ') (hU : Unst a Q ca pq ρ τ)
    (haB : a ∉ B) (hF : FitsAt sem ρ g z) (hF' : FitsAt sem τ g z') (ez : z'.1 = z.1)
    (er : z'.2.2.2 = z.2.2.2.insert a ⟨Q⟩)
    (hnj : ∀ (b : 𝔸) κ (p p₀ : Part 𝔸 W Fml) (Q' : Fml),
      ρ.pool.val s = some (Tree.node ⟨.inr .join, b⟩ κ, p) → Join p₀ (hdl W b Q') p → b ≠ a)
    (hnd : ∀ (b : 𝔸) κ (p p₀ : Part 𝔸 W Fml) (Q' : Fml),
      ρ.pool.val s = some (Tree.node ⟨.inr .detach, b⟩ κ, p) → Join p₀ (hdl W b Q') p → b ≠ a) :
    ∃ τ', Step M sem τ g s B N τ' ∧ Unst a Q ca pq ρ' τ' :=
  Step.proof_unstop h hU haB hF hF' ez er hnj hnd

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- **A move beside the pool after the `stop` is a move beside the pool before it**, if the part of
the environment has no handle of `a` and the move does not make `a`. -/
theorem Move.unstop {l : MvLbl 𝔸 W Fml X} (hm : Move sem ρ g l ρ' g') (hU : Unst a Q ca pq ρ τ)
    (hg : g.2.1.val a = none) (hmade : a ∉ l.made) :
    ∃ τ', Move sem τ g l τ' g' ∧ Unst a Q ca pq ρ' τ' :=
  Move.proof_unstop hm hU hg hmade

end Lift

section Fork

variable {a t : 𝔸} {Q : Fml} {cs ct ca : Tree (thrSigF 𝔸 Fml S).R X}
  {pp pp' px ps : Part 𝔸 W Fml} {σ τ : Cfg 𝔸 S W Fml X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- The pool that has forked is the pool before its child stops. -/
theorem FJThr.unst (h : FJThr a t Q cs ct ca pp pp' px ps σ τ) :
    Unst a Q ca px (τ.stopThr a Q px) τ :=
  ⟨rfl, h.thr_a, h.fj.th_a, h.fj.tok_a, by rw [h.fj.out]; exact h.fj.no_out⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- **The pool that has forked, after the child has stopped and the parent has joined it, is
the other pool**, with the thread at any tree. -/
theorem FJThr.stopThr_ahead (h : FJThr a t Q cs ct ca pp pp' px ps σ τ) :
    ((τ.stopThr a Q px).withTbl ((τ.stopThr a Q px).toTbl.thDel a)).setThr t cs ps = σ :=
  FJThr.proof_stopThr_ahead h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- **The pool that has forked fits where the pool after the `stop` of the child does**, and so
does the other pool: with the same state of the model, and with the run token of the child in
the first. -/
theorem FJThr.fits_stopped (h : FJThr a t Q cs ct ca pp pp' px ps σ τ) {g z : Part 𝔸 W Fml}
    (hF : FitsAt sem (τ.stopThr a Q px) g z) :
    ∃ z₁ z', FitsAt sem σ g z₁ ∧ z₁.1 = z.1 ∧ FitsAt sem τ g z' ∧ z'.1 = z.1 ∧
      z'.2.2.2 = z.2.2.2.insert a ⟨Q⟩ :=
  FJThr.proof_fits_stopped h hF

end Fork

end Pool

end SSA
