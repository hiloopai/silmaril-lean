module

public import Silmaril.SSA.KrishnaswamiPoolColours.Thread.PoolColours.Defs
import Silmaril.Proofs.SSA.KrishnaswamiPoolColours.Thread.PoolColours

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolColours.lean
   Revision e274cab7fdcc7258dbd1e2fc2fb546ba56e51269. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.SC.Pool

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W}

/-! ## Lists side by side -/

/-- A relation that each element of a list has with some element gives a list beside it. -/
theorem forall₂_of_mem {α β : Type*} {R : α → β → Prop} :
    ∀ L : List α, (∀ e ∈ L, ∃ e', R e e') → ∃ L' : List β, List.Forall₂ R L L' :=
  proof_forall₂_of_mem

/-- Each element of the left list has a partner in the right list. -/
theorem forall₂_exists_left {α β : Type*} {R : α → β → Prop} {L : List α} {L' : List β}
    (h : List.Forall₂ R L L') {e : α} (he : e ∈ L) : ∃ e' ∈ L', R e e' :=
  proof_forall₂_exists_left h he

/-- Each element of the right list has a partner in the left list. -/
theorem forall₂_exists_right {α β : Type*} {R : α → β → Prop} {L : List α} {L' : List β}
    (h : List.Forall₂ R L L') {e' : β} (he : e' ∈ L') : ∃ e ∈ L, R e e' :=
  proof_forall₂_exists_right h he

/-- Two lists side by side without their last elements are side by side. -/
theorem forall₂_dropLast {α β : Type*} {R : α → β → Prop} {L : List α} {L' : List β}
    (h : List.Forall₂ R L L') : List.Forall₂ R L.dropLast L'.dropLast :=
  proof_forall₂_dropLast h

/-- A relation of pairs carries along two lists side by side. -/
theorem forall₂_pairwise {α β : Type*} {R : α → β → Prop} {P : α → α → Prop}
    {P' : β → β → Prop} {L : List α} {L' : List β} (h : List.Forall₂ R L L') (hP : L.Pairwise P)
    (hR : ∀ a b a' b', a ∈ L → b ∈ L → R a a' → R b b' → P a b → P' a' b') : L'.Pairwise P' :=
  proof_forall₂_pairwise h hP hR

/-- An element of a list is in the list without its last element, or it is the last. -/
theorem mem_dropLast_or {α : Type*} {L : List α} {e : α} (he : e ∈ L) :
    e ∈ L.dropLast ∨ e ∈ L.getLast? :=
  proof_mem_dropLast_or he

/-! ## A step of a thread, and the other threads -/

section StepThr

variable {X : Type u} {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸}
  {B N : Finset 𝔸}

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
/-- A step of a thread at `ret` is its `ret`: it makes no name. -/
theorem Step.eq_ret (h : Step M sem σ g s B N σ') {x : X} {p : Part 𝔸 W Fml}
    (hs : σ.pool.val s = some (Tree.ret x, p)) : B = ∅ ∧ σ' = (σ.dropThr s).putOut s x p :=
  Step.proof_eq_ret h hs

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
/-- A step of a thread keeps another thread that it does not make. -/
theorem Step.pool_val_of_ne (h : Step M sem σ g s B N σ') {a : 𝔸} (ha : a ≠ s) (haB : a ∉ B) :
    σ'.pool.val a = σ.pool.val a :=
  Step.proof_pool_val_of_ne h ha haB

end StepThr

/-! ## One transition of a reading, with its data -/

section Data

variable {Z : Type u} {E : SSA.Pool.Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
  {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Y} {q q' : E.Q} {σ₁ : Cfg 𝔸 S W Fml Z}
  {ρ₁ σ₂ : Cfg 𝔸 S W Fml Y} {g₁ z : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}

/-- `rsplit_step`, with the data of the transition of the reading: the step of the thread in `σ₁`, or
the step of a thread of the pool beside `E` as a move. -/
theorem rsplit_step_data (hW : NomSepAlg.W1 𝔸 W)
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
      σ₁'.pool.dom ⊆ σ₁.pool.dom ∪ B ∧
      σ₁'.pool.dom ∪ σ₁'.out.dom ⊆ σ₁.pool.dom ∪ σ₁.out.dom ∪ N ∧
      FitsAt sem σ₁ g₁ z ∧
      ((s ∈ σ₁.pool.dom ∧ σ₂' = σ₂ ∧ g₁' = g₁ ∧ Step M sem σ₁ g₁ s B N σ₁') ∨
        (s ∉ σ₁.pool.dom ∧ σ₁'.pool = σ₁.pool ∧
          ∃ (l : MvLbl 𝔸 W Fml Z) (l₀ : MvLbl 𝔸 W Fml Y), LRel NoRes l l₀ ∧
            BsThr M sem E (σ₂, g₁, q) B N l₀ (σ₂', g₁', q) ∧ Move sem σ₁ g₁ l σ₁' g₁')) :=
  proof_rsplit_step_data hW hP hsp hside hids hF hs hd hret hthr

omit [Nominal 𝔸 Y] in
/-- `rsplit_move`, with the data of the transition of the reading: the move of `E` with the pool
beside it, with the same label or quiet, and the move of the environment of `σ₁`. -/
theorem rsplit_move_data {l : MvLbl 𝔸 W Fml Y} {acc : Bool}
    (hP : PRel (Cont d) NoRes σ₁ ρ₁) (hsp : Split σ ρ₁ σ₂)
    (hside : BigJoin (σ₂.part (E.part q)) σ₂.slots g₁)
    (hids : σ₂.pool.dom ∪ σ₂.out.dom ⊆ D) (hF : FitsAt sem σ (E.part q) z)
    (hmE : E.move q B N l acc q') (hmv : Move sem σ (E.part q) l σ' (E.part q'))
    (hfit' : Fits sem σ' (E.part q')) (hd : Disjoint B (D ∪ supp z.1)) :
    ∃ (σ₁' : Cfg 𝔸 S W Fml Z) (ρ₁' σ₂' : Cfg 𝔸 S W Fml Y) (g₁' : Part 𝔸 W Fml)
      (l₁ : MvLbl 𝔸 W Fml Z) (l₀ : MvLbl 𝔸 W Fml Y),
      (W3r M sem E d).joined.move (D, σ₁, (σ₂, g₁, q)) acc
        (D ∪ N ∪ supp z.1, σ₁', (σ₂', g₁', q')) ∧
      PRel (Cont d) NoRes σ₁' ρ₁' ∧
      JRel sem E (D ∪ N ∪ supp z.1, σ', q') (D ∪ N ∪ supp z.1, ρ₁', (σ₂', g₁', q')) ∧
      FitsAt sem σ₁ g₁ z ∧ LRel NoRes l₁ l₀ ∧
      (l₀ = l ∨ (l₀ = .quiet ∧ ∃ s x r o', l = .cont s x r o')) ∧
      BsEnv sem E (σ₂, g₁, q) B N l₀ acc (σ₂', g₁', q') ∧ Move sem σ₁ g₁ l₁ σ₁' g₁' :=
  proof_rsplit_move_data hP hsp hside hids hF hmE hmv hfit' hd

end Data

section Colours

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {F : E.Q → Prop}
  {Mid : Finset 𝔸 → Set ((Y ⊕ A) × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {t : 𝔸}
  {o : Option Fml} {D₀ : Finset 𝔸} {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
  {L : List (Rd 𝔸 S W Fml Y A E.Q)}

/-- A transition keeps the rounds begun, for any readings at the state after. -/
theorem Rounds.of_tr (hW : NomSepAlg.W1 𝔸 W) (h : Rounds M sem E c F Mid Sp t o D₀ u L)
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (ht : (sys M sem E).tr u u')
    {L' : List (Rd 𝔸 S W Fml Y A E.Q)} (hL' : ∀ e ∈ L', RoundAt M sem E c F Mid Sp t e.1 u' e.2) :
    Rounds M sem E c F Mid Sp t o D₀ u' L' :=
  Rounds.proof_of_tr hW h ht hL'

/-- A move keeps the rounds begun, for any readings at the state after. -/
theorem Rounds.of_move (h : Rounds M sem E c F Mid Sp t o D₀ u L)
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {acc : Bool} (hm : (sys M sem E).move u acc u')
    {L' : List (Rd 𝔸 S W Fml Y A E.Q)} (hL' : ∀ e ∈ L', RoundAt M sem E c F Mid Sp t e.1 u' e.2) :
    Rounds M sem E c F Mid Sp t o D₀ u' L' :=
  Rounds.proof_of_move h hm hL'

/-- **No thread of an earlier reading is at `ret`**: it would be `t` (`Valid.ret_id`). -/
theorem Colours.no_ret (hR : Rounds M sem E c F Mid Sp t o D₀ u L) (hC : Colours t u L)
    {e : Rd 𝔸 S W Fml Y A E.Q} (he : e ∈ L.dropLast) (s : 𝔸) (r : Y ⊕ A) (p : Part 𝔸 W Fml) :
    e.2.2.1.pool.val s ≠ some (Tree.ret r, p) :=
  Colours.proof_no_ret hR hC he s r p

/-- A thread of the pool of a reading is a thread of the state. -/
theorem Colours.mem_pool (hR : Rounds M sem E c F Mid Sp t o D₀ u L)
    {e : Rd 𝔸 S W Fml Y A E.Q} (he : e ∈ L) {s : 𝔸} (hs : s ∈ e.2.2.1.pool.dom) :
    s ∈ u.2.1.pool.dom :=
  Colours.proof_mem_pool hR he hs

/-- **A step of a thread of the pool of the loop**, which is not at `ret` in the last reading.  Each
reading takes one transition, and the starts stay.  In the reading that has the thread in its pool it is the
step of the thread, with the same names made and learnt and the same whole, and the state of the
environment that goes on stays.  In every other reading the pool of threads stays, and the step is a move
of the environment that goes on: a step of a thread of the pool beside `E` (`RsThr.thr`, `BsThr`), with the
same names. -/
theorem Colours.step (hW : NomSepAlg.W1 𝔸 W) {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Y} {q : E.Q}
    {s : 𝔸} {B N : Finset 𝔸} {z : Part 𝔸 W Fml}
    (hR : Rounds M sem E c F Mid Sp t o D₀ (D, σ, q) L) (hC : Colours t (D, σ, q) L)
    (hF : FitsAt sem σ (E.part q) z) (hst : Step M sem σ (E.part q) s B N σ')
    (hd : Disjoint B (D ∪ supp z.1))
    (hlast : ∀ e ∈ L.getLast?, ∀ r p, e.2.2.1.pool.val s ≠ some (Tree.ret r, p)) :
    ∃ L' : List (Rd 𝔸 S W Fml Y A E.Q),
      Rounds M sem E c F Mid Sp t o D₀ (D ∪ N ∪ supp z.1, σ', q) L' ∧
      Colours t (D ∪ N ∪ supp z.1, σ', q) L' ∧
      List.Forall₂ (fun e e' : Rd 𝔸 S W Fml Y A E.Q => e'.1 = e.1 ∧
        (s ∈ e.2.2.1.pool.dom → ∃ σ₁' : Cfg 𝔸 S W Fml (Y ⊕ A),
          e'.2 = (D ∪ N ∪ supp z.1, σ₁', e.2.2.2) ∧ e.2.1 = D ∧
          FitsAt sem e.2.2.1 e.2.2.2.2.1 z ∧ Step M sem e.2.2.1 e.2.2.2.2.1 s B N σ₁') ∧
        (s ∉ e.2.2.1.pool.dom → ∃ (σ₁' : Cfg 𝔸 S W Fml (Y ⊕ A))
            (x' : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) (l : MvLbl 𝔸 W Fml (Y ⊕ A))
            (l₀ : MvLbl 𝔸 W Fml Y),
          e'.2 = (D ∪ N ∪ supp z.1, σ₁', x') ∧ e.2.1 = D ∧ σ₁'.pool = e.2.2.1.pool ∧
          FitsAt sem e.2.2.1 e.2.2.2.2.1 z ∧ LRel NoRes l l₀ ∧
          BsThr M sem E e.2.2.2 B N l₀ x' ∧ Move sem e.2.2.1 e.2.2.2.2.1 l σ₁' x'.2.1)) L L' :=
  Colours.proof_step hW hR hC hF hst hd hlast

/-- **A move of `E` beside the pool of the loop.**  Each reading takes one transition, a move of the
environment that goes on, and the starts stay; the pool of threads of each reading stays.  The move of
the environment that goes on is the move of `E` with the pool beside it (`BsEnv`): with the same label, or
quiet when `E` takes a result of the pool beside it. -/
theorem Colours.move {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Y} {q q' : E.Q}
    {B N : Finset 𝔸} {z : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml Y} {acc : Bool}
    (hR : Rounds M sem E c F Mid Sp t o D₀ (D, σ, q) L) (hC : Colours t (D, σ, q) L)
    (hF : FitsAt sem σ (E.part q) z) (hmE : E.move q B N l acc q')
    (hmv : Move sem σ (E.part q) l σ' (E.part q')) (hfit' : Fits sem σ' (E.part q'))
    (hd : Disjoint B (D ∪ supp z.1)) :
    ∃ L' : List (Rd 𝔸 S W Fml Y A E.Q),
      Rounds M sem E c F Mid Sp t o D₀ (D ∪ N ∪ supp z.1, σ', q') L' ∧
      Colours t (D ∪ N ∪ supp z.1, σ', q') L' ∧
      List.Forall₂ (fun e e' : Rd 𝔸 S W Fml Y A E.Q => e'.1 = e.1 ∧
        ∃ (σ₁' : Cfg 𝔸 S W Fml (Y ⊕ A)) (x' : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)
            (l₁ : MvLbl 𝔸 W Fml (Y ⊕ A)) (l₀ : MvLbl 𝔸 W Fml Y),
          e'.2 = (D ∪ N ∪ supp z.1, σ₁', x') ∧ e.2.1 = D ∧ σ₁'.pool = e.2.2.1.pool ∧
          x'.2.2 = q' ∧ FitsAt sem e.2.2.1 e.2.2.2.2.1 z ∧ LRel NoRes l₁ l₀ ∧
          (l₀ = l ∨ (l₀ = .quiet ∧ ∃ s x r o', l = .cont s x r o')) ∧
          BsEnv sem E e.2.2.2 B N l₀ acc x' ∧ Move sem e.2.2.1 e.2.2.2.2.1 l₁ σ₁' x'.2.1) L L' :=
  Colours.proof_move hR hC hF hmE hmv hfit' hd

/-- **A reading does its `ret` and its `cont`**: the thread `t` at `ret r` in the reading leaves its pool
and is a thread of the pool beside `E`, at `Tree.go c r`; this is a reading at the same state, with the
same names.  In the state, `t` is at `Tree.go c r`. -/
theorem RoundAt.ret_cont {st : RStart 𝔸 S W Fml Y A E.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    (hK : Known E u.1 u.2.1 u.2.2) (htD : t ∈ u.1) (h : RoundAt M sem E c F Mid Sp t st u v)
    {r : Y ⊕ A} {p' : Part 𝔸 W Fml} (hs : v.2.1.pool.val t = some (Tree.ret r, p')) :
    ∃ g₁' : Part 𝔸 W Fml,
      (W3r M sem E (Tree.go c)).a v (v.1, (v.2.1.dropThr t).putOut t r p', v.2.2) ∧
      (W3r M sem E (Tree.go c)).b (v.1, (v.2.1.dropThr t).putOut t r p', v.2.2)
        (v.1, (v.2.1.dropThr t).dropTok t,
          ((v.2.2.1.setThr t (Tree.go c r) p').putTok t (v.2.1.tok.val t), g₁', v.2.2.2.2)) ∧
      RoundAt M sem E c F Mid Sp t st u (v.1, (v.2.1.dropThr t).dropTok t,
          ((v.2.2.1.setThr t (Tree.go c r) p').putTok t (v.2.1.tok.val t), g₁', v.2.2.2.2)) ∧
      u.2.1.pool.val t = some (Tree.go c r, p') :=
  RoundAt.proof_ret_cont hK htD h hs

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant) (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
  (hc : FunSupports (↑D₀ : Set 𝔸) c)
  (hFπ : ∀ π : FinPerm 𝔸, (∀ a ∈ D₀, π a = a) → ∀ q, F q → F (π • q))
  (hSp : StopOk sem Sp o)
  (hk : ∀ D x p, D₀ ⊆ D → Supports (↑D : Set 𝔸) x → (Sum.inr x, p) ∈ Mid D →
    ValidRuns M sem Mid Sp D (c x) p)

include hW hM hE hI hsem hc hFπ hSp hk

/-- **The next round begins.**  The thread `t` is at `ret (inr x')` in the last reading, with the part `p'`.
That reading does its `ret` and its `cont`: `t` leaves its pool and is a thread of the pool beside `E` there, at
the loop from `x'`.  The round of `x'` is one more entry of the list, at its start: the pool of the one thread
`c x'`, at the names known now.  The state `u` is the same. -/
theorem Colours.snoc {e : Rd 𝔸 S W Fml Y A E.Q}
    (hR : Rounds M sem E c F Mid Sp t o D₀ u (L ++ [e])) (hC : Colours t u (L ++ [e]))
    {x' : A} {p' : Part 𝔸 W Fml}
    (hs : e.2.2.1.pool.val t = some (Tree.ret (Sum.inr x'), p')) :
    ∃ (g₁' g₂ : Part 𝔸 W Fml),
      let v₁ : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) :=
        (e.2.1, (e.2.2.1.dropThr t).putOut t (Sum.inr x') p', e.2.2.2)
      let v' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) :=
        (e.2.1, (e.2.2.1.dropThr t).dropTok t,
          ((e.2.2.2.1.setThr t (Tree.go c (Sum.inr x')) p').putTok t (e.2.2.1.tok.val t), g₁',
            e.2.2.2.2.2))
      let e' : Rd 𝔸 S W Fml Y A E.Q :=
        (⟨u.1, u.2.1.toTbl, x', p', u.2.1.tok.val t, (u.2.1.sansD16 t, g₂, u.2.2)⟩,
          (u.1, Cfg.one u.2.1.toTbl t (c x') p' (u.2.1.tok.val t), (u.2.1.sansD16 t, g₂, u.2.2)))
      (W3r M sem E (Tree.go c)).a e.2 v₁ ∧ (W3r M sem E (Tree.go c)).b v₁ v' ∧
      Rounds M sem E c F Mid Sp t o D₀ u (L ++ [(e.1, v'), e']) ∧
      Colours t u (L ++ [(e.1, v'), e']) :=
  Colours.proof_snoc hW hM hE hI hsem hc hFπ hSp hk hR hC hs

omit hW hM hE hI hsem hc hFπ hSp hk in
/-- **The loop ends.**  The thread `t` is at `ret (inl y)` in the last reading.  That reading does its `ret`
and its `cont`: `t` leaves its pool and is a thread of the pool beside `E` there, at `ret y`.  The state `u` is the
same, and in it `t` is at `ret y`. -/
theorem Colours.fin {e : Rd 𝔸 S W Fml Y A E.Q}
    (hR : Rounds M sem E c F Mid Sp t o D₀ u (L ++ [e])) (hC : Colours t u (L ++ [e]))
    {y : Y} {p' : Part 𝔸 W Fml}
    (hs : e.2.2.1.pool.val t = some (Tree.ret (Sum.inl y), p')) :
    ∃ g₁' : Part 𝔸 W Fml,
      let v₁ : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) :=
        (e.2.1, (e.2.2.1.dropThr t).putOut t (Sum.inl y) p', e.2.2.2)
      let v' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) :=
        (e.2.1, (e.2.2.1.dropThr t).dropTok t,
          ((e.2.2.2.1.setThr t (Tree.go c (Sum.inl y)) p').putTok t (e.2.2.1.tok.val t), g₁',
            e.2.2.2.2.2))
      (W3r M sem E (Tree.go c)).a e.2 v₁ ∧ (W3r M sem E (Tree.go c)).b v₁ v' ∧
      u.2.1.pool.val t = some (Tree.ret y, p') ∧
      Rounds M sem E c F Mid Sp t o D₀ u (L ++ [(e.1, v')]) ∧
      Colours t u (L ++ [(e.1, v')]) :=
  Colours.proof_fin hR hC hs

omit hk in
/-- **The colours at the start of the loop**: the first round has begun, and its reading is at its start. -/
theorem Colours.init {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {p : Part 𝔸 W Fml} {q : E.Q} {a : A}
    (hD : D₀ ⊆ D) (hSt : Start E D T t p o q)
    (hG : Sound M sem E (D, Cfg.one T t (Tree.dagger c a) p o, q))
    (hv : ValidRuns M sem Mid Sp D (c a) p) :
    ∃ e : Rd 𝔸 S W Fml Y A E.Q,
      Rounds M sem E c F Mid Sp t o D₀ (D, Cfg.one T t (Tree.dagger c a) p o, q) [e] ∧
      Colours t (D, Cfg.one T t (Tree.dagger c a) p o, q) [e] ∧
      e.1.x = a ∧ e.1.p = p ∧ e.1.D = D ∧ e.2.1 = D ∧
      e.2.2.1 = Cfg.one T t (c a) p o ∧ e.2.2.2 = e.1.rest :=
  Colours.proof_init hW hM hE hI hsem hc hFπ hSp hD hSt hG hv

end Colours

end SSA.SC.Pool
