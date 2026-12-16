module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLawForkFork.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Thread.PoolLawForkFork

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawForkFork.lean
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

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X}

/-- **The parts of the two orders.**  The part `p` is `pc₁` and `pp₁`, and `pp₁` with the handle of `a`
has `pc₂`; `p` is `pc₂` and `pp₂`, and `pp₂` with the handle of `b'` has `pc₁`.  Then what is left in the two
orders is the same, but for the handle of `b'`. -/
theorem ff_split {a b' : 𝔸} {Q₁ Q₂ : Fml} {p pc₁ pp₁ pp₁' pc₂ pp₂ pp₂' ppV : Part 𝔸 W Fml}
    (h1 : Join pc₁ pp₁ p) (h2 : Join pp₁ (hdl W a Q₁) pp₁') (h3 : Join pc₂ pp₂ p)
    (h4 : Join pp₂ (hdl W b' Q₂) pp₂') (h5 : Join pc₁ ppV pp₂') (hb : p.2.1.val b' = none)
    (hab : a ≠ b') :
    ∃ pp ppV', Join ppV (hdl W a Q₁) ppV' ∧ Join pc₂ pp pp₁' ∧ Join pp (hdl W b' Q₂) ppV' :=
  proof_ff_split h1 h2 h3 h4 h5 hb hab

/-- A name that a support of a pool has not is no thread of the table, has no run token and no
result. -/
theorem Cfg.none_of_supports {σ : Cfg 𝔸 S W Fml X} {D : Finset 𝔸}
    (h : Supports (↑D : Set 𝔸) σ) {b : 𝔸} (hb : b ∉ D) :
    σ.th.val b = none ∧ σ.tok.val b = none ∧ σ.out.val b = none :=
  Cfg.proof_none_of_supports h hb

/-- A name that a support of a part has not: the part has no handle of it and no run token of
it. -/
theorem Part.none_of_supports {z : Part 𝔸 W Fml} {D : Finset 𝔸}
    (h : Supports (↑D : Set 𝔸) z) {b : 𝔸} (hb : b ∉ D) :
    b ∉ z.2.1.dom ∧ b ∉ z.2.2.2.dom ∧ b ∉ supp z.1 :=
  Part.proof_none_of_supports h hb

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- **The pools after the first `fork` of one and the two of the other.** -/
theorem FJThr.start2 {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml} {out : FMap 𝔸 (X × Part 𝔸 W Fml)}
    {rest : Part 𝔸 W Fml} {t a b' : 𝔸} {Q₁ Q₂ : Fml}
    {cL cR ka kb cs cm ct : Tree (thrSigF 𝔸 Fml S).R X} {p pc₁ pc₂ ps pm pp pp' : Part 𝔸 W Fml}
    (hb't : b' ≠ t) (hab : a ≠ b') (hTb' : T.th.val b' = none)
    (htk : tk.val b' = none) (hout : out.val b' = none) (hsplit : Join pc₂ pp ps)
    (hd : Join pp (hdl W b' Q₂) pp') :
    FJThr b' t Q₂ cs ct kb pp pp' pc₂ ps
      (((((⟨T, FMap.single t (cL, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X).setThr a ka pc₁).withTbl
        (T.thIns a (Q₁, .running))).setThr t cs ps).setTok a Q₁)
      (((((((((⟨T, FMap.single t (cR, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X).setThr b' kb
        pc₂).withTbl (T.thIns b' (Q₂, .running))).setThr t cm pm).setTok b' Q₂).setThr a ka
          pc₁).withTbl ((T.thIns b' (Q₂, .running)).thIns a (Q₁, .running))).setThr t ct
            pp').setTok a Q₁) :=
  FJThr.proof_start2 hb't hab hTb' htk hout hsplit hd

/-- **The pools after the second `fork`, up to the exchange of the names.**  The pool with one thread
more, `b'`, is the other pool after its `fork` of `b`, with `b` and `b'` exchanged, for `b` and `b'` that are no
names of the other pool. -/
theorem FJThr.fork_swap (hW : NomSepAlg.W1 𝔸 W) {b b' t : 𝔸} {P Q : Fml}
    {k : Tree (thrSigF 𝔸 Fml S).R X} {ra : 𝔸 → Tree (thrSigF 𝔸 Fml S).R X}
    {pp pp' pc ps ppU' : Part 𝔸 W Fml} {σ τ : Cfg 𝔸 S W Fml X}
    (h : FJThr b' t Q (forkN P Q k ra) (ra b') k pp pp' pc ps σ τ) {F : Finset 𝔸}
    (hσ : Supports (↑F : Set 𝔸) σ) (hbF : b ∉ F) (hb'F : b' ∉ F)
    (hj : Join pp (hdl W b Q) ppU') :
    τ = FinPerm.swap b b' • ((((σ.setThr b k pc).withTbl
      (σ.toTbl.thIns b (Q, .running))).setThr t (ra b) ppU').setTok b Q) :=
  FJThr.proof_fork_swap hW h hσ hbF hb'F hj

section FF

variable [MulAction (FinPerm 𝔸) E.Q] {D₀ : Finset 𝔸} {t : 𝔸} {P₁ Q₁ P₂ Q₂ : Fml}
  {k₁ k₂ : Tree (thrSigF 𝔸 Fml S).R X} {r : 𝔸 → 𝔸 → Tree (thrSigF 𝔸 Fml S).R X}

/-- **The relation is kept.** -/
theorem ff_isim (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named D₀) :
    (sys M sem E).ISim (sys M sem E) (FFRel M sem E D₀ t P₁ Q₁ P₂ Q₂ k₁ k₂ r) :=
  proof_ff_isim hW hE hsem hN

/-- States in the relation have the same state of the environment, and the same pool when the
first has no thread, up to a renaming that fixes the names known at the start. -/
theorem FFRel.same {n : ℕ} {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : FFRel M sem E D₀ t P₁ Q₁ P₂ Q₂ k₁ k₂ r n u v) :
    ∃ π : FinPerm 𝔸, (∀ a ∈ D₀, π a = a) ∧ v.2.2 = π • u.2.2 ∧
      (u.2.1.pool.dom = ∅ → v.2.1 = π • u.2.1) :=
  FFRel.proof_same h

end FF

section Law

variable {P₁ Q₁ P₂ Q₂ : Fml} {k₁ k₂ : Tree (thrSigF 𝔸 Fml S).R X}
  {r : 𝔸 → 𝔸 → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- **What the pool that forks `a` then `b` shows, the pool that forks `b` then `a` shows**, at each
part with which both are safe. -/
theorem LeSRev.fork_fork (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸}
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (forkN P₁ Q₁ k₁ fun a => forkN P₂ Q₂ k₂ fun b => r a b) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => r a b) p) :
    LeSRev M sem (fun _ => ∅) D (forkN P₁ Q₁ k₁ fun a => forkN P₂ Q₂ k₂ fun b => r a b)
      (forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => r a b) p :=
  LeSRev.proof_fork_fork hW hE hsem hs hs'

/-- **`fork-fork`**: `fork[P₁, Q₁] k₁ (a. fork[P₂, Q₂] k₂ (b. r a b)) ≃ fork[P₂, Q₂] k₂ (b. fork[P₁, Q₁] k₁ (a. r a b))`,
at each part with which both are safe, for a thread that does not stop. -/
theorem EquivSRev.fork_fork (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸}
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (forkN P₁ Q₁ k₁ fun a => forkN P₂ Q₂ k₂ fun b => r a b) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => r a b) p) :
    EquivSRev M sem (fun _ => ∅) D (forkN P₁ Q₁ k₁ fun a => forkN P₂ Q₂ k₂ fun b => r a b)
      (forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => r a b) p :=
  ⟨LeSRev.fork_fork hW hE hsem hs hs',
    LeSRev.fork_fork (r := fun b a => r a b) hW hE hsem hs' hs⟩

end Law

end Pool

end SSA
