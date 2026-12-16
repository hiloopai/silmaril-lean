module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSwap.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Thread.PoolSwap

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSwap.lean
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

/-- A product, with other parts at two slots that have the same product. -/
theorem bigJoin_move2 {L : Type*} [SepAlg L] {ι : Type*} [DecidableEq ι] {f : ι → L}
    {s : Finset ι} {i j : ι} {x y a b : L} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (hx : BigJoin f s x) (hy : Join (f i) (f j) y) (hab : Join a b y) :
    BigJoin (Function.update (Function.update f j b) i a) s x :=
  proof_bigJoin_move2 hi hj hij hx hy hab

theorem empThr_carries {a : 𝔸} {ca : Tree (thrSigF 𝔸 Fml S).R X} {px : Part 𝔸 W Fml} :
    Carries (EmpThr (S := S) (X := X) a ca px) (fun s => s ≠ a) :=
  proof_empThr_carries

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

section Emp

variable {τ τ' τ₀' : Cfg 𝔸 S W Fml X} {g gx px : Part 𝔸 W Fml} {t a : 𝔸} {B N : Finset 𝔸}
  {ca : Tree (thrSigF 𝔸 Fml S).R X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- The parts of the slots other than that of `t`, with the part of `a` in the part of the
environment. -/
theorem Cfg.prod_emp_thr (hta : t ≠ a) (ha : τ.pool.val a = some (ca, px)) (hgx : Join g px gx)
    (e : Part 𝔸 W Fml) :
    BigJoin (τ.part g) (τ.slots.erase (.thr t)) e ↔
      BigJoin ((τ.setThr a ca emp).part gx) ((τ.setThr a ca emp).slots.erase (.thr t)) e :=
  Cfg.proof_prod_emp_thr hta ha hgx e

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A step of the thread `t`, with the part of the thread `a` in the part of the environment. -/
theorem Step.emp_thr (hs : Step M sem τ g t B N τ') (hta : t ≠ a)
    (ha : τ.pool.val a = some (ca, px)) (hgx : Join g px gx) :
    ∃ τ₀', Step M sem (τ.setThr a ca emp) gx t B N τ₀' ∧ EmpThr a ca px τ' τ₀' :=
  Step.proof_emp_thr hs hta ha hgx

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A step of the thread `t`, with a part of the environment in the part of the thread `a`. -/
theorem Step.unemp_thr (hs : Step M sem (τ.setThr a ca emp) gx t B N τ₀') (hta : t ≠ a)
    (ha : τ.pool.val a = some (ca, px)) (hgx : Join g px gx) :
    ∃ τ', Step M sem τ g t B N τ' ∧ EmpThr a ca px τ' τ₀' :=
  Step.proof_unemp_thr hs hta ha hgx

end Emp

/-! ## The pool with the part of the child in the part of the parent -/

section Par

variable {a t : 𝔸} {Q : Fml} {cs ct ca : Tree (thrSigF 𝔸 Fml S).R X}
  {pp pp' px ps : Part 𝔸 W Fml} {σ τ : Cfg 𝔸 S W Fml X}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem FJ.setThr_right_t (h : FJ a t Q σ τ) (c : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) : FJ a t Q σ (τ.setThr t c p) :=
  FJ.proof_setThr_right_t h c p

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem FJ.of_setThr_right_t {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : FJ a t Q σ (τ.setThr t c p)) : FJ a t Q σ τ :=
  FJ.proof_of_setThr_right_t h

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem FJ.of_setThr_right_a {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : FJ a t Q σ (τ.setThr a c p)) : FJ a t Q σ τ :=
  FJ.proof_of_setThr_right_a h

variable {g z' : Part 𝔸 W Fml} {B N : Finset 𝔸} {τ' σ' : Cfg 𝔸 S W Fml X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- **The pool with the part of the child in the part of the parent**, which is at the tree `c`:
it fits, and it is the pool after a `fork` whose child has nothing.  With the part of the child
in the part of the environment it fits too. -/
theorem FJThr.merged (h : FJThr a t Q cs ct ca pp pp' px ps σ τ) (hF : FitsAt sem τ g z')
    (c : Tree (thrSigF 𝔸 Fml S).R X) :
    ∃ psh gx, Join pp' px psh ∧ Join g px gx ∧ px.2.1.val a = none ∧
      FitsAt sem ((τ.setThr a ca emp).setThr t c pp') gx z' ∧
      FitsAt sem ((τ.setThr a ca emp).setThr t c psh) g z' ∧
      FJThr a t Q cs c ca ps psh emp ps σ ((τ.setThr a ca emp).setThr t c psh) :=
  FJThr.proof_merged h hF c

variable {c : Tree (thrSigF 𝔸 Fml S).R X} {psh : Part 𝔸 W Fml} {υ υ' : Cfg 𝔸 S W Fml X}

/-- **A step of the parent, when the child has nothing, is its step in the other pool**: the
handle is taken from its part, with which it is safe without the handle. -/
theorem FJThr.step_down_all (h : FJThr a t Q c c ca ps psh emp ps σ υ)
    (hF : FitsAt sem υ g z') (hs : Step M sem υ g t B N υ') (haB : a ∉ B)
    {Qr : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D₀ : Finset 𝔸} (hsafe : M.SafeDRev sem Qr Sp D₀ c ps) (hd : Disjoint B D₀)
    (hnr : ∀ v, c ≠ Tree.ret v) (hns : ∀ κ, c ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ) :
    ∃ (σ' : Cfg 𝔸 S W Fml X) (c' : Tree (thrSigF 𝔸 Fml S).R X) (ps' psh' z : Part 𝔸 W Fml),
      FitsAt sem σ g z ∧ z.1 = z'.1 ∧ Step M sem σ g t B N σ' ∧
      FJThr a t Q c' c' ca ps' psh' emp ps' σ' υ' ∧ M.SafeDRev sem Qr Sp (D₀ ∪ N) c' ps' :=
  FJThr.proof_step_down_all h hF hs haB hsafe hd hnr hns

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **A step of the thread of the other pool is the step of the parent, when the child has
nothing**: its part gets the handle. -/
theorem FJThr.step_up_all (h : FJThr a t Q c c ca ps psh emp ps σ υ)
    (hF : FitsAt sem υ g z') (hs : Step M sem σ g t B N σ') (haB : a ∉ B)
    (hnr : ∀ v, c ≠ Tree.ret v) (hns : ∀ κ, c ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ) :
    ∃ (υ' : Cfg 𝔸 S W Fml X) (c' : Tree (thrSigF 𝔸 Fml S).R X) (ps' psh' : Part 𝔸 W Fml),
      Step M sem υ g t B N υ' ∧ FJThr a t Q c' c' ca ps' psh' emp ps' σ' υ' :=
  FJThr.proof_step_up_all h hF hs haB hnr hns

variable {Z : Type u} {x : Tree (thrSigF 𝔸 Fml S).R Z} {k k' : Z → Tree (thrSigF 𝔸 Fml S).R X}

/-- **A step of the parent in the pool that has forked is its step in the other pool**, where the
thread is at the same tree with another continuation, and is safe.  The part of the child is
added to the part of the parent, and then the handle is taken from it. -/
theorem FJThr.step_par_down
    (h : FJThr a t Q (Tree.bind x k) (Tree.bind x k') ca pp pp' px ps σ τ)
    (hx : Tree.ChildStops x) (hnr : ∀ v, x ≠ Tree.ret v)
    (hns : ∀ κ, x ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ)
    (hF : FitsAt sem τ g z') (hs : Step M sem τ g t B N τ') (haB : a ∉ B)
    {Qr : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D₀ : Finset 𝔸} (hsafe : M.SafeDRev sem Qr Sp D₀ (Tree.bind x k) ps) (hd : Disjoint B D₀) :
    ∃ (σ' : Cfg 𝔸 S W Fml X) (α : (thrSigF 𝔸 Fml S).Act)
      (κ : (thrSigF 𝔸 Fml S).R α → Tree (thrSigF 𝔸 Fml S).R Z) (b : (thrSigF 𝔸 Fml S).R α)
      (pp₁ pp₁' ps₁ z : Part 𝔸 W Fml), x = Tree.node α κ ∧ FitsAt sem σ g z ∧ z.1 = z'.1 ∧
        Step M sem σ g t B N σ' ∧
        FJThr a t Q (Tree.bind (κ b) k) (Tree.bind (κ b) k') ca pp₁ pp₁' px ps₁ σ' τ' ∧
        M.SafeDRev sem Qr Sp (D₀ ∪ N) (Tree.bind (κ b) k) ps₁ :=
  FJThr.proof_step_par_down h hx hnr hns hF hs haB hsafe hd

/-- **A step of the thread of the other pool is the step of the parent in the pool that has
forked**, where the thread is at the same tree with another continuation, and is safe.  The
handle is added to the part, and then the part of the child is taken from it. -/
theorem FJThr.step_par_up
    (h : FJThr a t Q (Tree.bind x k) (Tree.bind x k') ca pp pp' px ps σ τ)
    (hx : Tree.ChildStops x) (hnr : ∀ v, x ≠ Tree.ret v)
    (hns : ∀ κ, x ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ)
    (hF : FitsAt sem τ g z') (hs : Step M sem σ g t B N σ') (haB : a ∉ B)
    {Qr : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D₀ : Finset 𝔸} (hsafe : M.SafeDRev sem Qr Sp D₀ (Tree.bind x k') pp') (hd : Disjoint B D₀) :
    ∃ (τ' : Cfg 𝔸 S W Fml X) (α : (thrSigF 𝔸 Fml S).Act)
      (κ : (thrSigF 𝔸 Fml S).R α → Tree (thrSigF 𝔸 Fml S).R Z) (b : (thrSigF 𝔸 Fml S).R α)
      (pp₁ pp₁' ps₁ : Part 𝔸 W Fml), x = Tree.node α κ ∧ Step M sem τ g t B N τ' ∧
        FJThr a t Q (Tree.bind (κ b) k) (Tree.bind (κ b) k') ca pp₁ pp₁' px ps₁ σ' τ' ∧
        M.SafeDRev sem Qr Sp (D₀ ∪ N) (Tree.bind (κ b) k') pp₁' :=
  FJThr.proof_step_par_up h hx hnr hns hF hs haB hsafe hd

end Par

end Pool

end SSA
