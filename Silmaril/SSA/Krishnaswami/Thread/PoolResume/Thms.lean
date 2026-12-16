module

public import Silmaril.SSA.Krishnaswami.Thread.PoolResume.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolResume

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolResume.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}

section Unret

variable {X : Type u}

namespace Unret

variable {P : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A thread at `ret` returns in `σ`: its id is one more of `P`. -/
theorem ret (h : Unret P σ τ) {s : 𝔸} {x : X} {p : Part 𝔸 W Fml}
    (hs : σ.pool.val s = some (Tree.ret x, p)) (hsP : s ∉ P) (ho : σ.out.val s = none) :
    Unret (insert s P) ((σ.dropThr s).putOut s x p) τ :=
  proof_ret h hs hsP ho

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A result leaves the outbox of `σ`, with the run token: its thread leaves `τ`. -/
theorem resume (h : Unret P σ τ) {s : 𝔸} (hs : s ∈ P) :
    Unret (P.erase s) ((σ.dropOut s).dropTok s) ((τ.dropThr s).dropTok s) :=
  proof_resume h hs

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- The relation is kept when the two pools change in the same way at an id that is not in `P`. -/
theorem carries (P : Finset 𝔸) :
    Carries (Unret (S := S) (W := W) (Fml := Fml) (X := X) P) (fun s => s ∉ P) :=
  proof_carries P

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- The threads of `τ` are the threads of `σ` and the ids in `P`. -/
theorem pool_dom (h : Unret P σ τ) : τ.pool.dom = σ.pool.dom ∪ P :=
  proof_pool_dom h

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- The results of `τ` are the results of `σ` but those of the ids in `P`. -/
theorem out_dom (h : Unret P σ τ) : τ.out.dom = σ.out.dom \ P :=
  proof_out_dom h

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem sub_out (h : Unret P σ τ) : P ⊆ σ.out.dom :=
  proof_sub_out h

/-- The product of the parts is the same. -/
theorem prod (h : Unret P σ τ) {g z : Part 𝔸 W Fml} (hx : BigJoin (σ.part g) σ.slots z) :
    BigJoin (τ.part g) τ.slots z :=
  proof_prod h hx

/-- The two pools fit the same parts, with the same whole. -/
theorem fitsAt (h : Unret P σ τ) {g z : Part 𝔸 W Fml} (hF : FitsAt sem σ g z) :
    FitsAt sem τ g z :=
  proof_fitsAt h hF

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- The ids of `τ` are ids of `σ`. -/
theorem ids (h : Unret P σ τ) : τ.pool.dom ∪ τ.out.dom ⊆ σ.pool.dom ∪ σ.out.dom :=
  proof_ids h

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A thread of `σ` at `⊥` is one of `τ`. -/
theorem atBot (h : Unret P σ τ) (hb : σ.AtBot) : τ.AtBot :=
  proof_atBot h hb

end Unret

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A step that is not a `ret` keeps the outbox. -/
theorem Step.out_eq {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g s B N σ') (hnr : ∀ x p, σ.pool.val s ≠ some (Tree.ret x, p)) :
    σ'.out = σ.out :=
  Step.proof_out_eq h hnr

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- A move that takes no result keeps the outbox. -/
theorem Move.out_eq {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (h : Move sem σ g l σ' g') (hl : ∀ t x p o, l ≠ .cont t x p o) : σ'.out = σ.out :=
  Move.proof_out_eq h hl

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **A step that is not a `ret`, before the results are returned.**  The pool `τ` has the step, and
the pools after are in the relation. -/
theorem Step.unret {σ σ' τ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g s B N σ') (hU : Unret σ.out.dom σ τ) (hF : FitsAt sem σ g z)
    (hnr : ∀ x p, σ.pool.val s ≠ some (Tree.ret x, p)) :
    ∃ τ', Step M sem τ g s B N τ' ∧ Unret σ'.out.dom σ' τ' :=
  Step.proof_unret h hU hF hnr

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- **A move that takes no result, before the results are returned.** -/
theorem Move.unret {σ σ' τ : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (h : Move sem σ g l σ' g') (hU : Unret σ.out.dom σ τ) (hl : ∀ t x p o, l ≠ .cont t x p o) :
    ∃ τ', Move sem τ g l τ' g' ∧ Unret σ'.out.dom σ' τ' :=
  Move.proof_unret h hU hl

end Unret

variable {Y Z : Type u}

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] in
/-- A tree that is not `⊥` and not a result has the root of the tree that goes on. -/
theorem head_cont (d : Z → Tree (thrSigF 𝔸 Fml S).R Y) {a : Tree (thrSigF 𝔸 Fml S).R Z}
    (ha : a ≠ ⊥) (hr : ∀ z, a ≠ Tree.ret z) : Head (Cont d) NoRes a (Tree.bind a d) :=
  proof_head_cont d ha hr

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A label that takes no result is one label of the other type. -/
theorem lrel_noRes_func {l : MvLbl 𝔸 W Fml Z} {l₀ l₁ : MvLbl 𝔸 W Fml Y}
    (h : LRel NoRes l l₀) (h' : LRel NoRes l l₁) : l₀ = l₁ :=
  proof_lrel_noRes_func h h'

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem LRel.not_cont {l₀ : MvLbl 𝔸 W Fml Y} {t : 𝔸} {z : Z} {p : Part 𝔸 W Fml}
    {o : Option Fml} (h : LRel NoRes (.cont t z p o) l₀) : False :=
  LRel.proof_not_cont h

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- With the steps of the pool beside `E` as moves, it is the system of `σ₁` beside
`E.resume M sem d F`. -/
theorem sys_resume (E : Env 𝔸 W Fml Y) (d : Z → Tree (thrSigF 𝔸 Fml S).R Y) (F : E.Q → Prop) :
    sys M sem (E.resume M sem d F) = (W3r M sem E d).apart fun v => F v.2.2.2.2 :=
  proof_sys_resume E d F

/-! ## From the pool beside that environment to the pool that goes on -/

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
/-- The second reading knows more names. -/
theorem JRel.mono {E : Env 𝔸 W Fml Y} {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {D₁ D₁' : Finset 𝔸}
    {σ₁ : Cfg 𝔸 S W Fml Y} {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q}
    (h : JRel sem E u (D₁, σ₁, x)) (hD : D₁ ⊆ D₁') : JRel sem E u (D₁', σ₁, x) :=
  JRel.proof_mono h hD

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
/-- A result that is not in the outbox: to take it changes nothing. -/
theorem Cfg.dropOut_eq_self {σ : Cfg 𝔸 S W Fml Y} {s : 𝔸} (h : σ.out.val s = none) :
    σ.dropOut s = σ :=
  Cfg.proof_dropOut_eq_self h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
/-- A thread of the first of two pools side by side goes to the second, with its run token. -/
theorem Split.shift {σ σ₁ σ₂ : Cfg 𝔸 S W Fml Y} {s : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Y}
    {p : Part 𝔸 W Fml} (hsp : Split σ σ₁ σ₂) (hs : σ₁.pool.val s = some (c, p))
    (hso : σ₁.out.val s = none) :
    Split σ ((σ₁.dropThr s).dropTok s) ((σ₂.setThr s c p).putTok s (σ₁.tok.val s)) :=
  Split.proof_shift hsp hs hso

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
/-- A thread of the first pool goes to the pool beside `E`, with its run token. -/
theorem JRel.shift {E : Env 𝔸 W Fml Y} {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {D₁ D₁' : Finset 𝔸}
    {σ₁ σ₂ : Cfg 𝔸 S W Fml Y} {g₁ g₁' : Part 𝔸 W Fml} {q : E.Q} {s : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    (h : JRel sem E u (D₁, σ₁, (σ₂, g₁, q))) (hs : σ₁.pool.val s = some (c, p))
    (hside' : BigJoin (((σ₂.setThr s c p).putTok s (σ₁.tok.val s)).part (E.part q))
      ((σ₂.setThr s c p).putTok s (σ₁.tok.val s)).slots g₁')
    (hD : D₁ ⊆ D₁') (hsD : s ∈ D₁') :
    JRel sem E u (D₁', (σ₁.dropThr s).dropTok s,
      ((σ₂.setThr s c p).putTok s (σ₁.tok.val s), g₁', q)) :=
  JRel.proof_shift h hs hside' hD hsD

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- **From the pool beside the environment that goes on, to the pool that goes on.**  A step and
a move of the first are a step and a move of the second; but a `ret` of the first pool, and the
move that takes its result, are no step of the second. -/
theorem resume_merge (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) {E : Env 𝔸 W Fml Y}
    {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} :
    Sys.WSim (W3r M sem E d).joined (sys M sem E) (BRel sem E d) rmeas :=
  proof_resume_merge hW hM

/-! ## From the pool that goes on to the pool beside that environment -/

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- **A thread at `ret` returns, and its result goes on.**  The pool `ρ₁` is `σ₁` followed by `d`, beside `σ₂`.  The
thread `s` of `σ₁` is at `ret y`.  It returns, and the environment takes the result: the thread is then
a thread of the pool beside `E`, at `d y`. -/
theorem resume_norm {E : Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} (D₁ : Finset 𝔸)
    {σ : Cfg 𝔸 S W Fml Y} {q : E.Q} {σ₁ : Cfg 𝔸 S W Fml Z} {ρ₁ σ₂ : Cfg 𝔸 S W Fml Y}
    {g₁ z₀ : Part 𝔸 W Fml} {s : 𝔸} {y : Z} {p : Part 𝔸 W Fml}
    (hP : PRel (Cont d) NoRes σ₁ ρ₁) (hsp : Split σ ρ₁ σ₂)
    (hside : BigJoin (σ₂.part (E.part q)) σ₂.slots g₁) (hF : FitsAt sem σ (E.part q) z₀)
    (hs : σ₁.pool.val s = some (Tree.ret y, p)) :
    ∃ g₁', (W3r M sem E d).a (D₁, σ₁, (σ₂, g₁, q))
        (D₁ ∪ ∅ ∪ supp z₀.1, (σ₁.dropThr s).putOut s y p, (σ₂, g₁, q)) ∧
      (W3r M sem E d).b (D₁ ∪ ∅ ∪ supp z₀.1, (σ₁.dropThr s).putOut s y p, (σ₂, g₁, q))
        (D₁ ∪ ∅ ∪ supp z₀.1 ∪ ∅ ∪ supp z₀.1, (σ₁.dropThr s).dropTok s,
          ((σ₂.setThr s (d y) p).putTok s (σ₁.tok.val s), g₁', q)) ∧
      PRel (Cont d) NoRes ((σ₁.dropThr s).dropTok s) ((ρ₁.dropThr s).dropTok s) ∧
      Split σ ((ρ₁.dropThr s).dropTok s) ((σ₂.setThr s (d y) p).putTok s (σ₁.tok.val s)) ∧
      BigJoin (((σ₂.setThr s (d y) p).putTok s (σ₁.tok.val s)).part (E.part q))
        ((σ₂.setThr s (d y) p).putTok s (σ₁.tok.val s)).slots g₁' :=
  proof_resume_norm D₁ hP hsp hside hF hs

omit [Nominal 𝔸 Z] in
/-- **A step of a thread of the pool beside `E`.**  It is a move of the environment that goes on. -/
theorem resume_split_b (hW : NomSepAlg.W1 𝔸 W) {E : Env 𝔸 W Fml Y}
    {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {D₁ : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Y} {q : E.Q}
    {σ₁ : Cfg 𝔸 S W Fml Z} {ρ₁ σ₂ : Cfg 𝔸 S W Fml Y} {g₁ z : Part 𝔸 W Fml} {s : 𝔸}
    {B N : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    {Q : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D₀ : Finset 𝔸}
    (hP : PRel (Cont d) NoRes σ₁ ρ₁) (hsp : Split σ ρ₁ σ₂)
    (hside : BigJoin (σ₂.part (E.part q)) σ₂.slots g₁) (hF : FitsAt sem σ (E.part q) z)
    (hs : Step M sem σ (E.part q) s B N σ') (hs₂ : σ₂.pool.val s = some (c, p))
    (hsafe : M.SafeD sem Q Sp D₀ c p) (hdB : Disjoint B D₀) (hd₁ : Disjoint B (D₁ ∪ supp z.1)) :
    ∃ σ₁' ρ₁' σ₂' g₁', (W3r M sem E d).b (D₁, σ₁, (σ₂, g₁, q))
        (D₁ ∪ N ∪ supp z.1, σ₁', (σ₂', g₁', q)) ∧
      PRel (Cont d) NoRes σ₁' ρ₁' ∧ Split σ' ρ₁' σ₂' ∧
      BigJoin (σ₂'.part (E.part q)) σ₂'.slots g₁' ∧
      σ₂'.pool.dom ∪ σ₂'.out.dom ⊆ σ₂.pool.dom ∪ σ₂.out.dom ∪ N ∧
      σ₁'.pool.dom ∪ σ₁'.out.dom ⊆ σ₁.pool.dom ∪ σ₁.out.dom :=
  proof_resume_split_b hW hP hsp hside hF hs hs₂ hsafe hdB hd₁

omit [Nominal 𝔸 Z] in
/-- **From the pool that goes on, to the pool beside the environment that goes on.**  A step of a
thread of the first is a step of the second; before it, a thread that has come to `ret` returns
and its result goes on. -/
theorem resume_split (hW : NomSepAlg.W1 𝔸 W) {E : Env 𝔸 W Fml Y}
    {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} :
    Sys.WSim (sys M sem E) (W3r M sem E d).joined (FRel M sem E d) (fun _ => 0) :=
  proof_resume_split hW

section Named

omit [DecidableEq 𝔸] [Infinite 𝔸] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
/-- Two labels that are the same, permuted. -/
theorem LRel.smul_noRes (π : FinPerm 𝔸) {l : MvLbl 𝔸 W Fml Z} {l₀ : MvLbl 𝔸 W Fml Y}
    (h : LRel NoRes l l₀) : LRel NoRes (π • l) (π • l₀) :=
  LRel.proof_smul_noRes π h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
/-- Two labels that are the same have the same names. -/
theorem LRel.names_noRes {l : MvLbl 𝔸 W Fml Z} {l₀ : MvLbl 𝔸 W Fml Y} (h : LRel NoRes l l₀) :
    l.given = l₀.given ∧ l.names = l₀.names :=
  LRel.proof_names_noRes h

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] in
/-- Two labels that are the same make the same names. -/
theorem LRel.made_noRes {l : MvLbl 𝔸 W Fml Z} {l₀ : MvLbl 𝔸 W Fml Y} (h : LRel NoRes l l₀) :
    l.made = l₀.made :=
  LRel.proof_made_noRes h

/-- **The environment that goes on has names**, if `E` has, they support `d`, and the permutations
that fix them keep `F`. -/
theorem Env.Named.resume (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G sd : Finset 𝔸} {F : E.Q → Prop}
    {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ G)
    (hN : E.Named G) (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q)) :
    (E.resume M sem d F).Named G :=
  Env.Named.proof_resume hW hM hE hI hsem hd hsd hN hF

end Named

end Pool

end SSA
