module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppyEnd.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Thread.PoolSloppyEnd

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSloppyEnd.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- Along the first segment of the thread `t`, the thread stays and its run token stays. -/
theorem seg_tok {E : Env 𝔸 W Fml X} {t : 𝔸} {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : (segSys M sem E t).Reach u u') (ht : t ∈ u.2.1.pool.dom) :
    t ∈ u'.2.1.pool.dom ∧ u'.2.1.tok.val t = u.2.1.tok.val t :=
  proof_seg_tok h ht

end Pool

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D₀ D : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
  {E : Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {q : E.Q} {t : 𝔸} {T : Pool.Tbl 𝔸 W Fml}
  {o : Option Fml}

open Pool in
/-- **(P7), at the end of the first segment, with a link.**  Where the thread of the pool of `c`
is at an end of its first segment, the pool of `c'` comes, renamed, with its thread in its first
segment, to the same pool with its thread at the same exit, or at a thread node in `≈_T` with
that of the first, knowing some names.  The renaming fixes the names known at the start. -/
theorem TEqRev.pool_end_link (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hSpm : Monotone Sp) (hl : M.TEqRev sem (fun _ => Set.univ) Sp D₀ c c' p) (hD : D₀ ⊆ D)
    (hS : Start E D T t p o q) (hSp : StopOk sem Sp o)
    (hfit : Fits sem (Cfg.one T t c p o) (E.part q))
    {D₁ : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml X} {q₁ : E.Q}
    (hr : (segSys M sem E t).Reach (D, Cfg.one T t c p o, q) (D₁, σ₁, q₁))
    {c₁ : Tree (thrSigF 𝔸 Fml S).R X} {p₁ : Part 𝔸 W Fml} {e : Tree.End 𝔸 Fml S X}
    (ht₁ : σ₁.pool.val t = some (c₁, p₁)) (hce : Tree.cut c₁ = Tree.ret e) :
    ∃ (c₁' : Tree (thrSigF 𝔸 Fml S).R X) (π : FinPerm 𝔸) (Dp G : Finset 𝔸),
      (∀ a ∈ D, π a = a) ∧
      (segSys M sem E t).Reach (D, Cfg.one T t c' p o, q)
        (Dp, π • σ₁.setThr t c₁' p₁, π • q₁) ∧
      (c₁' = c₁ ∨ (IsThr c₁ ∧ IsThr c₁' ∧ M.TEqRev sem (fun _ => Set.univ) Sp G c₁ c₁' p₁)) :=
  TEqRev.proof_pool_end_link hW hE hI hsem hSpm hl hD hS hSp hfit hr ht₁ hce

end Machine

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}

/-! ## The budget at a state of `F` -/

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  [MulAction (FinPerm 𝔸) E.Q] in
/-- A move of `E` with a pool beside it has a move of `E`. -/
theorem BsEnv.env_move {x x' : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q} {B N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml X} {acc : Bool} (h : BsEnv sem E x B N l acc x') :
    ∃ l', E.move x.2.2 B N l' acc x'.2.2 :=
  BsEnv.proof_env_move h

/-- The moves of `E.sloppy` keep `F`. -/
theorem SlMove.keeps {G : Finset 𝔸} (hFm : E.Marks F G) {x x' : (E.sloppy M sem F).Q}
    {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} {acc : Bool} (hm : SlMove M sem E F x B N l acc x')
    (hx : F x.2.2.2.2) : F x'.2.2.2.2 :=
  SlMove.proof_keeps hFm hm hx

/-- **At a state of `F` the budget does not matter, and a move may be marked.**  A move of
`E.sloppy` from a state of `F` is a move from the state with any budget, marked or as it was, to
the same state but for the budget. -/
theorem SlMove.at_marks {G : Finset 𝔸} (hFm : E.Marks F G) {x x' : (E.sloppy M sem F).Q}
    {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} {acc : Bool} (hm : SlMove M sem E F x B N l acc x')
    (hx : F x.2.2.2.2) (b₀ : Option ℕ) (acc₀ : Bool) (hacc₀ : acc₀ = acc ∨ acc₀ = true) :
    ∃ x'' : (E.sloppy M sem F).Q, SlMove M sem E F (b₀, x.2) B N l acc₀ x'' ∧ x''.2 = x'.2 :=
  SlMove.proof_at_marks hFm hm hx b₀ acc₀ hacc₀

/-- A move beside `E.sloppy` from a state of `F`, from the state with any budget, marked or as
it was. -/
theorem sloppy_move_at_marks {G : Finset 𝔸} (hFm : E.Marks F G)
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.sloppy M sem F).Q} {acc : Bool}
    (hm : (sys M sem (E.sloppy M sem F)).move v acc v') (hv : F v.2.2.2.2.2.2)
    (b₀ : Option ℕ) (acc₀ : Bool) (hacc₀ : acc₀ = acc ∨ acc₀ = true) :
    ∃ v'', (sys M sem (E.sloppy M sem F)).move (v.1, v.2.1, ((b₀, v.2.2.2) :
        (E.sloppy M sem F).Q)) acc₀ v'' ∧ BudUp M sem E F v' v'' :=
  proof_sloppy_move_at_marks hFm hm hv b₀ acc₀ hacc₀

/-- The steps and the moves of the first segment of a thread beside `E.sloppy` keep `F`. -/
theorem seg_keeps_marks {G : Finset 𝔸} (hFm : E.Marks F G) {s : 𝔸}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.sloppy M sem F).Q} (hv : F v.2.2.2.2.2.2)
    (ht : (segSys M sem (E.sloppy M sem F) s).tr v v') : F v'.2.2.2.2.2.2 :=
  proof_seg_keeps_marks hFm hv ht

/-- **At a state of `F` the budget does not matter**: the first segment of a thread beside
`E.sloppy`, with its steps as moves, has the same runs from the state with another budget. -/
theorem budUp_sim {G : Finset 𝔸} (hFm : E.Marks F G) (s : 𝔸) :
    Sys.Sim (segMark M sem E F s) (segMark M sem E F s) (BudUp M sem E F) :=
  proof_budUp_sim hFm s

/-- **The cases of an infinite run of the first segment of a thread beside `E.sloppy`, with its
steps as moves.**  It is an infinite run of the segment, or it comes to a state of `F` at which
the segment diverges. -/
theorem seg_marks_cases {G : Finset 𝔸} (hFm : E.Marks F G) {s : 𝔸}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.sloppy M sem F).Q}
    (h : (segMark M sem E F s).Inf v) :
    (segSys M sem (E.sloppy M sem F) s).Inf v ∨
      ∃ w, (segSys M sem (E.sloppy M sem F) s).Reach v w ∧ F w.2.2.2.2.2.2 ∧
        (segSys M sem (E.sloppy M sem F) s).Div w :=
  proof_seg_marks_cases hFm h

/-! ## The names of a thread along a run -/

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- Along a run of the pool with exchanges the names of a thread grow. -/
theorem gsys_get_mono {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.ghost.Q}
    (hr : (gsys M sem E F).Reach u u') (t : 𝔸) : u.2.2.2.1.get t ⊆ u'.2.2.2.1.get t :=
  proof_gsys_get_mono hr t

end Pool

end SSA
