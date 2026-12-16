module

public import Silmaril.SSA.PoolTraces.Comparison.Choice.Defs
import Silmaril.Proofs.SSA.PoolTraces.Comparison.Choice

/-! Transfer runs up to a choice and continue at a related result.

Adapted from **Neel Krishnaswami**, *ssa-v2*,
`lean/SSA/Thread/PoolGuess.lean` at
`a71b579832bf8f7b353cd4e1b8583e1b9f59672a`. See `docs/projects/ssa-pool-comparison.md`. -/

public section

universe u

namespace SSA

namespace Sys

variable {St : Type*}

namespace AgreeM

variable {U V : Sys St} {Tk : St → Bool → St → Prop}

/-- A finite run of `U` is a run of `V`, or it has a first move in `Tk`, after a run of `V`. -/
theorem reach (h : AgreeM U V Tk) {u u' : St} (hr : U.Reach u u') :
    V.Reach u u' ∨ ∃ w₁ b w₂, V.Reach u w₁ ∧ U.move w₁ b w₂ ∧ Tk w₁ b w₂ ∧ U.Reach w₂ u' :=
  proof_reach h hr

/-- A divergence of `U` is one of `V`. -/
theorem div (h : AgreeM U V Tk) {u : St} (hd : U.Div u) : V.Div u :=
  proof_div h hd

/-- An infinite run of `U` is one of `V`, or it has a first move in `Tk`, after a run of `V`, and `U`
has an infinite run after it. -/
theorem inf (h : AgreeM U V Tk) {u : St} (hi : U.Inf u) :
    V.Inf u ∨ ∃ w₁ b w₂, V.Reach u w₁ ∧ U.move w₁ b w₂ ∧ Tk w₁ b w₂ ∧ U.Inf w₂ :=
  proof_inf h hi

/-- From the states in `I`, which the steps and the moves keep and from which no move is in `Tk`, the
runs of `U` are runs of `V`. -/
theorem sim_of_inv (h : AgreeM U V Tk) {I : St → Prop}
    (hstep : ∀ u u', I u → U.step u u' → I u') (hmove : ∀ u b u', I u → U.move u b u' → I u')
    (hno : ∀ u b u', I u → ¬ Tk u b u') : Sim U V (fun u v => v = u ∧ I u) :=
  proof_sim_of_inv h hstep hmove hno

end AgreeM

section XLe

variable {𝔻 P P' P'' Q : Type*}

/-- A simulation that keeps the state of the environment. -/
theorem XLe.of_sim {U : Sys (𝔻 × P × Q)} {V : Sys (𝔻 × P' × Q)}
    {R : 𝔻 × P × Q → 𝔻 × P' × Q → Prop} (hS : Sim U V R) (hq : ∀ u v, R u v → v.2.2 = u.2.2)
    {u : 𝔻 × P × Q} {v : 𝔻 × P' × Q} (hR : R u v) : XLe U V u v :=
  XLe.proof_of_sim hS hq hR

theorem XLe.trans {U : Sys (𝔻 × P × Q)} {V : Sys (𝔻 × P' × Q)} {W : Sys (𝔻 × P'' × Q)}
    {u : 𝔻 × P × Q} {v : 𝔻 × P' × Q} {w : 𝔻 × P'' × Q} (h : XLe U V u v) (h' : XLe V W v w) :
    XLe U W u w :=
  XLe.proof_trans h h'

end XLe

end Sys

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' X X' Y Z Z' : Type u}

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A label that takes no result, and the label that it is at another type. -/
theorem lrel_noRes_of {Rx : Z → Z' → Prop} {l : MvLbl 𝔸 W Fml Z} {l' : MvLbl 𝔸 W Fml Z'}
    {l₀ : MvLbl 𝔸 W Fml Y} (h : LRel NoRes l l₀) (hl : LRel Rx l l') : LRel NoRes l' l₀ :=
  proof_lrel_noRes_of h hl

omit [Infinite 𝔸] in
/-- A map with a name put in and taken out is the map, if it did not have the name. -/
theorem fmap_erase_insert {β : Type*} {m : FMap 𝔸 β} {a : 𝔸} (h : m.val a = none) (b : β) :
    (m.insert a b).erase a = m :=
  proof_fmap_erase_insert h b

omit [Infinite 𝔸] in
/-- A map with a name taken out and put in is the map with the name put in. -/
theorem fmap_insert_erase {β : Type*} (m : FMap 𝔸 β) (a : 𝔸) (b : β) :
    (m.erase a).insert a b = m.insert a b :=
  proof_fmap_insert_erase m a b

omit [Infinite 𝔸] in
/-- A map with a name taken out is the map, if it did not have the name. -/
theorem fmap_erase_eq_self {β : Type*} {m : FMap 𝔸 β} {a : 𝔸} (h : m.val a = none) :
    m.erase a = m :=
  proof_fmap_erase_eq_self h

omit [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Infinite 𝔸] in
/-- A thread that leaves with its run token and comes back with it, with another tree. -/
theorem Cfg.setThr_putTok_drop (σ : Cfg 𝔸 S W Fml X) (t : 𝔸)
    (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) :
    (((σ.dropThr t).dropTok t).setThr t c p).putTok t (σ.tok.val t) = σ.setThr t c p :=
  Cfg.proof_setThr_putTok_drop σ t c p

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] in
/-- A tree that is not `⊥` has the root of its image. -/
theorem head_img (μ : A → A') {w : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} (hw : w ≠ ⊥) :
    Head (Img μ) (ImgX μ) w (Tree.bind w (Tree.rmap μ)) :=
  proof_head_img μ hw

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] in
/-- A tree whose image is `⊥` is `⊥`. -/
theorem img_bot {μ : A → A'} {w : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    (h : Tree.bind w (Tree.rmap μ) = (⊥ : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))) : w = ⊥ :=
  proof_img_bot h

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 A']
  [Nominal 𝔸 X] [Nominal 𝔸 X'] [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Z'] {M : Machine 𝔸 S W}

/-- A pool whose thread `t` is gone, with no result: its threads do not return. -/
theorem Kept.gone {t : 𝔸} {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} (h : Kept M sem t Q D σ g)
    (hp : σ.pool.val t = none) (ho : ∀ s, σ.out.val s = none) :
    Kept M sem t (fun _ => ∅) D σ g :=
  Kept.proof_gone h hp ho

section Moves

variable {E : Env 𝔸 W Fml Y} {F : E.Q → Prop}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {x x' : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {B N : Finset 𝔸} {acc : Bool}

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- A move of the environment that goes on with `d` is a move of the one that chooses, if it may
choose `d z` at the result `z` of the move. -/
theorem resume_guess {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {l : MvLbl 𝔸 W Fml Z}
    (h : (E.resume M sem d F).move x B N l acc x')
    (hl : ∀ s z r o, l = MvLbl.cont s z r o → Rs z r (d z)) :
    (E.guess M sem Rs F).move x B N l acc x' :=
  proof_resume_guess h hl

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- A move of the environment that chooses is a move of the one that goes on with `d`, if it chooses
`d z` at the result `z` of the move. -/
theorem guess_resume {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {l : MvLbl 𝔸 W Fml Z}
    (h : (E.guess M sem Rs F).move x B N l acc x')
    (hl : ∀ s z r o u, l = MvLbl.cont s z r o → Rs z r u → u = d z) :
    (E.resume M sem d F).move x B N l acc x' :=
  proof_guess_resume h hl

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Z'] in
/-- A move of the environment that chooses, at a result of another type: what it may choose at a
result, it may choose at the results in `Rx`. -/
theorem guess_map {Rs' : Z' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {Rx : Z → Z' → Prop} {l : MvLbl 𝔸 W Fml Z} {l' : MvLbl 𝔸 W Fml Z'}
    (h : (E.guess M sem Rs F).move x B N l acc x') (hl : LRel Rx l l')
    (hR : ∀ s z z' r o u, l = MvLbl.cont s z r o → Rx z z' → Rs z r u → Rs' z' r u) :
    (E.guess M sem Rs' F).move x B N l' acc x' :=
  proof_guess_map h hl hR

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- A move of the environment that chooses, which takes a result: the tree that it chooses is a new
thread of the pool beside `E`. -/
theorem guess_cont_inv {s : 𝔸} {z : Z} {r : Part 𝔸 W Fml} {o : Option Fml}
    (h : (E.guess M sem Rs F).move x B N (.cont s z r o) acc x') :
    ∃ (u : Tree (thrSigF 𝔸 Fml S).R Y) (g₁' : Part 𝔸 W Fml), Rs z r u ∧ s ∉ x.1.pool.dom ∧
      s ∉ x.1.out.dom ∧
      BigJoin (((x.1.setThr s u r).putTok s o).part (E.part x.2.2))
        ((x.1.setThr s u r).putTok s o).slots g₁' ∧
      x' = ((x.1.setThr s u r).putTok s o, g₁', x.2.2) :=
  proof_guess_cont_inv h

end Moves

/-- **The environment that chooses has names**, if `E` has, the permutations that fix them keep `Rs` and
`F`, and a tree that it may choose at a result has the names of the result, those of its part, and those
that `E` has for good. -/
theorem Env.Named.guess (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {F : E.Q → Prop}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    (hRs : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z r u, Rs z r u → Rs (π • z) (π • r) (π • u))
    (hRs' : ∀ z r u, Rs z r u → ∀ s : Finset 𝔸, G ⊆ s → supp z ⊆ s → supp r ⊆ s →
      Supports (↑s : Set 𝔸) u)
    (hN : E.Named G) (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q)) :
    (E.guess M sem Rs F).Named G :=
  Env.Named.proof_guess hW hM hE hI hsem hRs hRs' hN hF

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [Nominal 𝔸 X'] in
/-- **Two pools with the same parts, beside two environments whose moves correspond.**  The trees
of the threads are in `Rt`, which keeps the roots; the states of the environments are in `Rq`; and a
move of the first environment, from a state in the invariant `I`, with a result that is in the outbox, is
a move of the second with the label at the other type.  Then a step is a step and a move is a
move. -/
theorem sim_rel {E₁ : Env 𝔸 W Fml X} {E₂ : Env 𝔸 W Fml X'}
    {Rt : Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R X' → Prop} {Rx : X → X' → Prop}
    {Rq : E₁.Q → E₂.Q → Prop} {I : Finset 𝔸 × Cfg 𝔸 S W Fml X × E₁.Q → Prop}
    (hhead : ∀ c c', Rt c c' → c ≠ ⊥ → Head Rt Rx c c')
    (hbot : ∀ c', Rt ⊥ c' → c' = ⊥)
    (hpart : ∀ q q', Rq q q' → E₂.part q' = E₁.part q)
    (hIs : ∀ u u', I u → (sys M sem E₁).step u u' → I u')
    (hIm : ∀ u acc u', I u → (sys M sem E₁).move u acc u' → I u')
    (hmove : ∀ u q' B N l l' acc q₁, I u → Rq u.2.2 q' → LRel Rx l l' →
      (∀ s z r o, l = MvLbl.cont s z r o → u.2.1.out.val s = some (z, r)) →
      E₁.move u.2.2 B N l acc q₁ → ∃ q₁', E₂.move q' B N l' acc q₁' ∧ Rq q₁ q₁') :
    Sys.Sim (sys M sem E₁) (sys M sem E₂)
      (fun u v => v.1 = u.1 ∧ PRel Rt Rx u.2.1 v.2.1 ∧ Rq u.2.2 v.2.2 ∧ I u) :=
  proof_sim_rel hhead hbot hpart hIs hIm hmove

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y] in
/-- **Two pools with the same parts, beside two gates.**  As `sim_rel`, for two environments with a
gate: the results on the right are results on the right at the other type, and the states of the
environments are in `Rq₀`, which keeps `ok`, with the same flag. -/
theorem gate_sim_rel {E₁ : Env 𝔸 W Fml (Y ⊕ A)} {E₂ : Env 𝔸 W Fml (Y ⊕ A')}
    {ok₁ : E₁.Q → Prop} {ok₂ : E₂.Q → Prop}
    {Rt : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A) → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A') → Prop}
    {Rx : Y ⊕ A → Y ⊕ A' → Prop} {Rq₀ : E₁.Q → E₂.Q → Prop}
    {I : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (E₁.gate ok₁).Q → Prop}
    (hhead : ∀ c c', Rt c c' → c ≠ ⊥ → Head Rt Rx c c')
    (hbot : ∀ c', Rt ⊥ c' → c' = ⊥)
    (hinr : ∀ z a', Rx z (Sum.inr a') → ∃ a, z = Sum.inr a)
    (hpart : ∀ q q', Rq₀ q q' → E₂.part q' = E₁.part q)
    (hok : ∀ q q', Rq₀ q q' → ok₁ q → ok₂ q')
    (hIs : ∀ u u', I u → (sys M sem (E₁.gate ok₁)).step u u' → I u')
    (hIm : ∀ u acc u', I u → (sys M sem (E₁.gate ok₁)).move u acc u' → I u')
    (hmove : ∀ u q' B N l l' acc q₁, I u → Rq₀ u.2.2.1 q' → LRel Rx l l' →
      (∀ s z r o, l = MvLbl.cont s z r o → u.2.1.out.val s = some (z, r)) →
      E₁.move u.2.2.1 B N l acc q₁ → ∃ q₁', E₂.move q' B N l' acc q₁' ∧ Rq₀ q₁ q₁') :
    Sys.Sim (sys M sem (E₁.gate ok₁)) (sys M sem (E₂.gate ok₂))
      (fun u v => v.1 = u.1 ∧ PRel Rt Rx u.2.1 v.2.1 ∧
        (Rq₀ u.2.2.1 v.2.2.1 ∧ v.2.2.2 = u.2.2.2) ∧ I u) :=
  proof_gate_sim_rel hhead hbot hinr hpart hok hIs hIm hmove

section Take

variable {E : Env 𝔸 W Fml Y}

omit [Nominal 𝔸 A] [Nominal 𝔸 Y] in
/-- **Beside a gate, the environment that chooses and the one that goes on with `d` agree**, but at
the moves that take a result on the right, if the first chooses `d` at the results on the left. -/
theorem guess_agree {Rs : Y ⊕ A → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {d : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R Y}
    (hd : ∀ y r u, Rs (Sum.inl y) r u → u = d (Sum.inl y)) (F : E.Q → Prop)
    (ok : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q → Prop) :
    Sys.AgreeM
      (sys M sem ((E.guess M sem Rs F).gate ok) :
        Sys (Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
          ((Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) × Bool)))
      (sys M sem ((E.resume M sem d F).gate ok)) (Take E Rs ok) :=
  proof_guess_agree hd F ok

/-- **Where no result is in the outbox and none comes, the environment that chooses is the one that
goes on with `d`.** -/
theorem guess_sim_gone {Rs : Y ⊕ A → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {d : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R Y}
    (hd : ∀ y r u, Rs (Sum.inl y) r u → u = d (Sum.inl y)) (F : E.Q → Prop)
    (ok : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q → Prop) (t : 𝔸) :
    Sys.Sim
      (sys M sem ((E.guess M sem Rs F).gate ok) :
        Sys (Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
          ((Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) × Bool)))
      (sys M sem ((E.resume M sem d F).gate ok))
      (fun u v => v = u ∧ Kept M sem t (fun _ => ∅) u.1 u.2.1 u.2.2.1.2.1) :=
  proof_guess_sim_gone hd F ok t

end Take

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- **The reading of a first pool whose one result is taken, with a tree `u`.**  The first pool has
the one result `z` of `t`, and is the pool `σ_R` that goes on, in which `t` is at `d z`.  Where the result
leaves the outbox and `u` is a new thread of the pool beside `E`, the first pool is the pool `σ_R` with `u`
for `t`. -/
theorem BRel.take {E : Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {Dw D₂ D_R D_L : Finset 𝔸}
    {σw : Cfg 𝔸 S W Fml Z} {σ₂ σ_R : Cfg 𝔸 S W Fml Y} {g₁ g₁' : Part 𝔸 W Fml} {q q_R : E.Q}
    {t : 𝔸} {z : Z} {r : Part 𝔸 W Fml} {u : Tree (thrSigF 𝔸 Fml S).R Y}
    (hB : BRel sem E d (Dw, σw, (σ₂, g₁, q)) (D_R, σ_R, q_R))
    (ho : σw.out.val t = some (z, r)) (hp : σw.pool.val t = none)
    (hdom : ∀ s, s ∈ σw.out.dom → s = t)
    (hside : BigJoin (((σ₂.setThr t u r).putTok t (σw.tok.val t)).part (E.part q))
      ((σ₂.setThr t u r).putTok t (σw.tok.val t)).slots g₁') :
    σ_R.pool.val t = some (d z, r) ∧ q_R = q ∧
      (Fits sem (σ_R.setThr t u r) (E.part q) → Dw ⊆ D₂ → D_L ⊆ D₂ →
        BRel sem E d (D₂, (σw.dropOut t).dropTok t,
          ((σ₂.setThr t u r).putTok t (σw.tok.val t), g₁', q)) (D_L, σ_R.setThr t u r, q)) :=
  BRel.proof_take hB ho hp hdom hside

end Pool

end SSA
