module

public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolResume.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolReplace.Thms
import Silmaril.Proofs.SSA.KrishnaswamiGuarded.Thread.PoolResumeStep

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolResumeStep.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {Y Z : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}

/-! ## One transition -/

section Tr

variable {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Y} {q q' : E.Q} {σ₁ : Cfg 𝔸 S W Fml Z}
  {ρ₁ σ₂ : Cfg 𝔸 S W Fml Y} {g₁ z : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}

omit [Nominal 𝔸 Z] in
/-- **A step of a thread of the pool that goes on.**  The thread is not at `ret` in `σ₁`.  If it is a
thread of `σ₁`, it takes the step there; if it is a thread of the pool beside `E`, the step is a move
of the environment that goes on, and of the thread it is asked what `Step.split_right_of` asks.  The
pool beside `E` is as it was in the first case, and gets at most names that the step makes. -/
theorem rsplit_step (hW : NomSepAlg.W1 𝔸 W)
    (hP : PRel (Cont d) NoRes σ₁ ρ₁) (hsp : Split σ ρ₁ σ₂)
    (hside : BigJoin (σ₂.part (E.part q)) σ₂.slots g₁)
    (hids : σ₂.pool.dom ∪ σ₂.out.dom ⊆ D) (hF : FitsAt sem σ (E.part q) z)
    (hs : Step M sem σ (E.part q) s B N σ') (hd : Disjoint B (D ∪ supp z.1))
    (hret : ∀ y p, σ₁.pool.val s ≠ some (Tree.ret y, p))
    (hthr : ∀ c p, σ₂.pool.val s = some (c, p) →
      (∀ (k : S.Kind) (v : S.Arg k)
        (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y),
        c = Tree.node ⟨.inl k, v⟩ κ → M.step ⟨k, v⟩ p.1 ≠ none) ∧ Supports (↑D : Set 𝔸) c) :
    ∃ σ₁' ρ₁' σ₂' g₁',
      (W3r M sem E d).joined.step (D, σ₁, (σ₂, g₁, q))
        (D ∪ N ∪ supp z.1, σ₁', (σ₂', g₁', q)) ∧
      PRel (Cont d) NoRes σ₁' ρ₁' ∧
      JRel sem E (D ∪ N ∪ supp z.1, σ', q) (D ∪ N ∪ supp z.1, ρ₁', (σ₂', g₁', q)) ∧
      (s ∈ σ₁.pool.dom → σ₂' = σ₂) ∧
      σ₂'.pool.dom ∪ σ₂'.out.dom ⊆ σ₂.pool.dom ∪ σ₂.out.dom ∪ B ∧
      σ₁'.pool.dom ⊆ σ₁.pool.dom ∪ B :=
  proof_rsplit_step hW hP hsp hside hids hF hs hd hret hthr

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- **A move of `E`.**  It is a move of the environment that goes on; the pool beside `E` gets no id,
and the threads of `σ₁` are as they were. -/
theorem rsplit_move {l : MvLbl 𝔸 W Fml Y} {acc : Bool}
    (hP : PRel (Cont d) NoRes σ₁ ρ₁) (hsp : Split σ ρ₁ σ₂)
    (hside : BigJoin (σ₂.part (E.part q)) σ₂.slots g₁)
    (hids : σ₂.pool.dom ∪ σ₂.out.dom ⊆ D) (hF : FitsAt sem σ (E.part q) z)
    (hmE : E.move q B N l acc q') (hmv : Move sem σ (E.part q) l σ' (E.part q'))
    (hfit' : Fits sem σ' (E.part q')) (hd : Disjoint B (D ∪ supp z.1)) :
    ∃ σ₁' ρ₁' σ₂' g₁',
      (W3r M sem E d).joined.move (D, σ₁, (σ₂, g₁, q)) acc
        (D ∪ N ∪ supp z.1, σ₁', (σ₂', g₁', q')) ∧
      PRel (Cont d) NoRes σ₁' ρ₁' ∧
      JRel sem E (D ∪ N ∪ supp z.1, σ', q') (D ∪ N ∪ supp z.1, ρ₁', (σ₂', g₁', q')) ∧
      σ₂'.pool.dom ∪ σ₂'.out.dom ⊆ σ₂.pool.dom ∪ σ₂.out.dom ∧ σ₁'.pool = σ₁.pool :=
  proof_rsplit_move hP hsp hside hids hF hmE hmv hfit' hd

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- **A thread of `σ₁` at `ret` returns, and its result goes on**, when the names of the whole are
known: two steps of the reading, at the same state of the pool that goes on, and the names known
are the same.  The thread is then a thread of the pool beside `E`, at `d y`. -/
theorem rsplit_ret {y : Z} {p : Part 𝔸 W Fml}
    (hP : PRel (Cont d) NoRes σ₁ ρ₁) (hsp : Split σ ρ₁ σ₂)
    (hside : BigJoin (σ₂.part (E.part q)) σ₂.slots g₁)
    (hids : σ₂.pool.dom ∪ σ₂.out.dom ⊆ D) (hF : FitsAt sem σ (E.part q) z)
    (hz : supp z.1 ⊆ D) (hsD : s ∈ D) (hs : σ₁.pool.val s = some (Tree.ret y, p)) :
    ∃ g₁', (W3r M sem E d).joined.step (D, σ₁, (σ₂, g₁, q))
        (D, (σ₁.dropThr s).putOut s y p, (σ₂, g₁, q)) ∧
      (W3r M sem E d).joined.step (D, (σ₁.dropThr s).putOut s y p, (σ₂, g₁, q))
        (D, (σ₁.dropThr s).dropTok s, ((σ₂.setThr s (d y) p).putTok s (σ₁.tok.val s), g₁', q)) ∧
      PRel (Cont d) NoRes ((σ₁.dropThr s).dropTok s) ((ρ₁.dropThr s).dropTok s) ∧
      JRel sem E (D, σ, q)
        (D, (ρ₁.dropThr s).dropTok s, ((σ₂.setThr s (d y) p).putTok s (σ₁.tok.val s), g₁', q)) :=
  proof_rsplit_ret hP hsp hside hids hF hz hsD hs

end Tr

/-! ## The start -/

section Start

variable [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸}
  {p : Part 𝔸 W Fml} {o : Option Fml} {q : E.Q}

/-- **A start beside `E` is a start beside the environment that goes on**, with a pool whose names
are known: the names known support `d`, and the permutations that fix them keep `F`. -/
theorem Start.resume (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {sd : Finset 𝔸} (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D) {F : E.Q → Prop}
    (hFπ : ∀ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) → ∀ q, F q → F (π • q))
    (hK : Start E D T t p o q) {σ₂ : Cfg 𝔸 S W Fml Y} {g₁ : Part 𝔸 W Fml}
    (hσ₂ : Supports (↑D : Set 𝔸) σ₂) (hside : BigJoin (σ₂.part (E.part q)) σ₂.slots g₁) :
    Start (E.resume M sem d F) D T t p o (σ₂, g₁, q) :=
  ⟨hK.env.resume hW hM hE hI hsem hd hsd hFπ, hK.id, hK.tbl, hK.part, hK.tok,
    supports_pair hσ₂ (supports_pair (Cfg.supports_prod hσ₂
      (supports_iff_supp.2 (hK.env.supp_part (Finset.Subset.refl _) hK.state)) hside) hK.state)⟩

omit [Nominal 𝔸 Z] in
/-- **The start.**  The pool of the one thread `c ; d` beside `E` is the pool of `c` beside the environment
that goes on, which has no thread yet and whose names are known. -/
theorem resume_start {c : Tree (thrSigF 𝔸 Fml S).R Z} (hK : Start E D T t p o q)
    (hc : Supports (↑D : Set 𝔸) (Tree.bind c d))
    (hF : Fits sem (Cfg.one T t (Tree.bind c d) p o) (E.part q)) :
    ∃ (σ₂ : Cfg 𝔸 S W Fml Y) (g₁ : Part 𝔸 W Fml), Supports (↑D : Set 𝔸) σ₂ ∧
      BigJoin (σ₂.part (E.part q)) σ₂.slots g₁ ∧ σ₂.pool.dom ∪ σ₂.out.dom = ∅ ∧
      Fits sem (Cfg.one T t c p o) g₁ ∧
      PRel (Cont d) NoRes (Cfg.one T t c p o) (Cfg.one T t (Tree.bind c d) p o) ∧
      Split (Cfg.one T t (Tree.bind c d) p o) (Cfg.one T t (Tree.bind c d) p o) σ₂ :=
  proof_resume_start hK hc hF

end Start

end Pool

end SSA
