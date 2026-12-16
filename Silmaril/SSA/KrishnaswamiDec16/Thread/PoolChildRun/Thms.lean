module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolForkJoin.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLocalFirst.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Thread.PoolChildRun

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolChildRun.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# The steps of the child alone, and the steps of the thread of the other pool (theorems.md (L2))

The pools of `FJThr`: in `σ` the thread `t` is at `x ; k`; in `τ` the thread `a`, which `t` has forked, is at
`x ; k'`.  The steps of one of them alone along `x`, at actions of the model (`TRun`), are steps of the
other along `x`, with the same results: an action of the model, done with a part, is done in the
same way with a larger part, and with a smaller part with which the thread is safe.

* `FJThr.start`: the pools at the `fork`, for any trees.
* `FJThr.trun_down`: **the steps of the child alone along `x` are steps of the thread of the other
  pool along `x`.**
* `FJThr.trun_up`: **the steps of the thread of the other pool along `x` are steps of the child
  alone along `x`**, if the child is safe with its part and the id of the child is not among the
  names known after them.
-/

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

variable {a t : 𝔸} {Q : Fml} {pp pp' : Part 𝔸 W Fml} {cs ct ca : Tree (thrSigF 𝔸 Fml S).R X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- The pools at the `fork`: the pool of one thread, and the pool after its `fork`. -/
theorem FJThr.start {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml} {out : FMap 𝔸 (X × Part 𝔸 W Fml)}
    {rest : Part 𝔸 W Fml} {cf : Tree (thrSigF 𝔸 Fml S).R X}
    {p pc : Part 𝔸 W Fml} (hat : a ≠ t) (hTa : T.th.val a = none) (htk : tk.val a = none)
    (hout : out.val a = none) (hsplit : Join pc pp p) (hd : Join pp (hdl W a Q) pp') :
    FJThr a t Q cs ct ca pp pp' pc p
      (⟨T, FMap.single t (cs, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X)
      (((((⟨T, FMap.single t (cf, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X).setThr a
        ca pc).withTbl (T.thIns a (Q, .running))).setThr t ct pp').setTok a Q) :=
  FJThr.proof_start hat hTa htk hout hsplit hd

omit [Infinite 𝔸] in
theorem names_step_sub {D D' Z N : Finset 𝔸} (h : D' ⊆ D) : D' ∪ N ∪ Z ⊆ D ∪ N ∪ Z :=
  proof_names_step_sub h

omit [Infinite 𝔸] in
theorem names_safe_sub (D Z N : Finset 𝔸) : D ∪ Z ∪ N ⊆ D ∪ (Z ∪ N) ∪ Z :=
  proof_names_safe_sub D Z N

variable {Zc : Type u} {k k' : Zc → Tree (thrSigF 𝔸 Fml S).R X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- The steps of a thread alone learn names. -/
theorem TRun.names {s : 𝔸} {x : Tree (thrSigF 𝔸 Fml S).R Zc}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {y : Zc} (h : TRun M sem E s k x u y u') :
    u.1 ⊆ u'.1 :=
  TRun.proof_names h

/-- **The steps of the child alone along `x` are steps of the thread of the other pool along `x`**,
with the same results.  The thread of the other pool is safe, and it is safe after them. -/
theorem FJThr.trun_down {x : Tree (thrSigF 𝔸 Fml S).R Zc}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {y : Zc} (h : TRun M sem E a k' x u y u') :
    ∀ {σ : Cfg 𝔸 S W Fml X} {D' : Finset 𝔸} {px ps : Part 𝔸 W Fml},
      FJThr a t Q (x.bind k) ct (x.bind k') pp pp' px ps σ u.2.1 → D' ⊆ u.1 →
      M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D' (x.bind k) ps →
      ∃ (D₁' : Finset 𝔸) (σ₁ : Cfg 𝔸 S W Fml X) (px₁ ps₁ : Part 𝔸 W Fml), D₁' ⊆ u'.1 ∧
        TRun M sem E t k x (D', σ, u.2.2) y (D₁', σ₁, u.2.2) ∧ u'.2.2 = u.2.2 ∧
        FJThr a t Q (k y) ct (k' y) pp pp' px₁ ps₁ σ₁ u'.2.1 ∧
        M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D₁' (k y) ps₁ :=
  @FJThr.proof_trun_down 𝔸 _ _ S W _ Fml _ sem X _ _ _ M E a t Q pp pp' ct Zc k k' x u u' y h

/-- **The steps of the thread of the other pool along `x` are steps of the child alone along `x`**,
with the same results, if the child is safe with its part, and the id of the child is not among
the names known after the steps.  The child is safe after them, and the pool fits. -/
theorem FJThr.trun_up {x : Tree (thrSigF 𝔸 Fml S).R Zc}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {y : Zc} (h : TRun M sem E t k x u y u') :
    ∀ {τ : Cfg 𝔸 S W Fml X} {Dτ : Finset 𝔸} {px ps : Part 𝔸 W Fml}, a ∉ u'.1 →
      FJThr a t Q (x.bind k) ct (x.bind k') pp pp' px ps u.2.1 τ → u.1 ⊆ Dτ →
      Dτ ⊆ insert a u.1 → Fits sem τ (E.part u.2.2) →
      M.SafeDRev sem (fun _ => ∅) (fun _ => sem Q) Dτ (x.bind k') px →
      ∃ (Dτ₁ : Finset 𝔸) (τ₁ : Cfg 𝔸 S W Fml X) (px₁ ps₁ : Part 𝔸 W Fml), u'.1 ⊆ Dτ₁ ∧
        Dτ₁ ⊆ insert a u'.1 ∧ u'.2.2 = u.2.2 ∧
        (sys M sem E).Reach (Dτ, τ, u.2.2) (Dτ₁, τ₁, u.2.2) ∧
        FJThr a t Q (k y) ct (k' y) pp pp' px₁ ps₁ u'.2.1 τ₁ ∧ Fits sem τ₁ (E.part u.2.2) ∧
        M.SafeDRev sem (fun _ => ∅) (fun _ => sem Q) Dτ₁ (k' y) px₁ :=
  @FJThr.proof_trun_up 𝔸 _ _ S W _ Fml _ sem X _ _ _ M E a t Q pp pp' ct Zc k k' x u u' y h

end Pool

end SSA
