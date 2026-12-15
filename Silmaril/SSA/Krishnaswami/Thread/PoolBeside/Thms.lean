module

public import Silmaril.SSA.Krishnaswami.Thread.PoolBeside.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolBeside

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolBeside.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

theorem Sys.ext' {St : Type*} {U V : Sys St} (h₁ : U.step = V.step) (h₂ : U.move = V.move)
    (h₃ : U.bot = V.bot) : U = V :=
  Sys.proof_ext' h₁ h₂ h₃

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

theorem NodeOf.new_eq {c c' : Tree (thrSigF 𝔸 Fml S).R X} {l : Lbl 𝔸 W Fml} {B N : Finset 𝔸}
    (h : NodeOf c l B N c') : l.new = ∅ :=
  NodeOf.proof_new_eq h

theorem NodeOf.plain {c c' : Tree (thrSigF 𝔸 Fml S).R X} {l : Lbl 𝔸 W Fml} {B N : Finset 𝔸}
    (h : NodeOf c l B N c') : l.plain :=
  NodeOf.proof_plain h

/-- A move of the environment keeps the threads of the pool apart from the outbox. -/
theorem Move.out_disj {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (h : Move sem σ g l σ' g') (hd : Disjoint σ.pool.dom σ.out.dom) :
    Disjoint σ'.pool.dom σ'.out.dom :=
  Move.proof_out_disj h hd

/-- The parts of the thread `s` before and after, with the product of the other slots. -/
theorem side_setThr {σ₂ : Cfg 𝔸 S W Fml X} {s : 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    {p p' g g₁ g₁' : Part 𝔸 W Fml} (hside : BigJoin (σ₂.part g) σ₂.slots g₁)
    (hs₂ : σ₂.pool.val s = some (c, p))
    (hside' : BigJoin ((σ₂.setThr s c' p').part g) (σ₂.setThr s c' p').slots g₁') :
    ∃ R, Join p R g₁ ∧ Join p' R g₁' :=
  proof_side_setThr hside hs₂ hside'

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- The step of a node of the table. -/
theorem Step.of_nodeOf {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    {B N : Finset 𝔸} {T' : Tbl 𝔸 W Fml} (ht : σ.pool.val t = some (c, p))
    (hn : NodeOf c l B N c') (hact : TAct sem σ.toTbl p l T' p') :
    Step M sem σ g t B N ((σ.withTbl T').setThr t c' p') :=
  Step.proof_of_nodeOf ht hn hact

omit [Nominal 𝔸 X] in
/-- The ids of the pool after a step are those before, and the id that it has learnt. -/
theorem BStep.ids {σ₂ σ₂' : Cfg 𝔸 S W Fml X} {s : 𝔸} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    (h : BStep M sem σ₂ s B N l σ₂') :
    σ₂'.pool.dom ∪ σ₂'.out.dom ⊆ σ₂.pool.dom ∪ σ₂.out.dom ∪ N :=
  BStep.proof_ids h

omit [Nominal 𝔸 X] in
/-- With the steps of `σ₂` as moves, it is the system of `σ₁` beside `E.beside M sem F`. -/
theorem sys_beside (E : Env 𝔸 W Fml X) (F : E.Q → Prop) :
    sys M sem (E.beside M sem F) = (W3 M sem E).apart fun v => F v.2.2.2.2 :=
  proof_sys_beside E F

/-! ## A step of a thread of the first pool -/

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A step of a thread of `σ₁`, in `σ`, is its step in `σ₁` beside the product of `σ₂`. -/
theorem Step.split_left {σ σ' σ₁ σ₂ : Cfg 𝔸 S W Fml X} {g g₁ z : Part 𝔸 W Fml} {s : 𝔸}
    {B N : Finset 𝔸} (h : Step M sem σ g s B N σ') (hsp : Split σ σ₁ σ₂)
    (hside : BigJoin (σ₂.part g) σ₂.slots g₁) (hF : FitsAt sem σ g z)
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (hs₁ : σ₁.pool.val s = some (c, p)) :
    ∃ σ₁', Step M sem σ₁ g₁ s B N σ₁' ∧ Split σ' σ₁' σ₂ :=
  Step.proof_split_left h hsp hside hF hs₁

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A step of a thread of `σ₁`, beside the product of `σ₂`, is its step in `σ`.  The name that it makes
is not an id of `σ₂`. -/
theorem Step.merge_left {σ σ₁ σ₁' σ₂ : Cfg 𝔸 S W Fml X} {g g₁ z : Part 𝔸 W Fml} {s : 𝔸}
    {B N : Finset 𝔸} (h : Step M sem σ₁ g₁ s B N σ₁') (hsp : Split σ σ₁ σ₂)
    (hside : BigJoin (σ₂.part g) σ₂.slots g₁) (hF : FitsAt sem σ g z)
    (hids : Disjoint B (σ₂.pool.dom ∪ σ₂.out.dom)) :
    ∃ σ', Step M sem σ g s B N σ' ∧ Split σ' σ₁' σ₂ :=
  Step.proof_merge_left h hsp hside hF hids

/-! ## A step of a thread of the second pool -/

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- A node of a thread of `σ₂`, in `σ`, is the move of that node beside `σ₁`. -/
theorem split_right_node {σ σ₁ σ₂ : Cfg 𝔸 S W Fml X} {g g₁ : Part 𝔸 W Fml} {s : 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p p' : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    {B N : Finset 𝔸} {T' : Tbl 𝔸 W Fml} (hsp : Split σ σ₁ σ₂)
    (hside : BigJoin (σ₂.part g) σ₂.slots g₁) (hs₂ : σ₂.pool.val s = some (c, p))
    (hn : NodeOf c l B N c') (hact : TAct sem σ.toTbl p l T' p')
    (hfit' : Fits sem ((σ.withTbl T').setThr s c' p') g) :
    ∃ g₁', BigJoin ((σ₂.setThr s c' p').part g) (σ₂.setThr s c' p').slots g₁' ∧
      Move sem σ₁ g₁ (.node l) (σ₁.withTbl T') g₁' ∧
      Split ((σ.withTbl T').setThr s c' p') (σ₁.withTbl T') (σ₂.setThr s c' p') :=
  proof_split_right_node hsp hside hs₂ hn hact hfit'

/-- **(P2), a step of the second pool, apart.**  A step of a thread of `σ₂`, in `σ`, is a move beside
`σ₁`. -/
theorem Step.split_right (hW : NomSepAlg.W1 𝔸 W) {σ σ' σ₁ σ₂ : Cfg 𝔸 S W Fml X}
    {g g₁ z : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸} (h : Step M sem σ g s B N σ')
    (hsp : Split σ σ₁ σ₂) (hside : BigJoin (σ₂.part g) σ₂.slots g₁) (hF : FitsAt sem σ g z)
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (hsafe : M.SafeD sem Q Sp D c p)
    (hd : Disjoint B D) (hs₂ : σ₂.pool.val s = some (c, p)) :
    ∃ σ₂' g₁' l σ₁', BStep M sem σ₂ s B N l σ₂' ∧ BigJoin (σ₂'.part g) σ₂'.slots g₁' ∧
      Move sem σ₁ g₁ l σ₁' g₁' ∧ Split σ' σ₁' σ₂' :=
  Step.proof_split_right hW h hsp hside hF hsafe hd hs₂

omit [Nominal 𝔸 X] in
/-- **(P2), a step of the second pool, together.**  A move beside `σ₁` that is a step of a thread of
`σ₂` is a step of that thread in `σ`.  An action of the model steps from the whole state of `σ`, by
`PersAct.move`.  The names that the thread learns in `σ` are among those of the move and of the
state. -/
theorem BStep.merge (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    {σ σ₁ σ₁' σ₂ σ₂' : Cfg 𝔸 S W Fml X} {g g₁ g₁' z : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml X} (hb : BStep M sem σ₂ s B N l σ₂')
    (hside' : BigJoin (σ₂'.part g) σ₂'.slots g₁') (hmv : Move sem σ₁ g₁ l σ₁' g₁')
    (hfit₁ : Fits sem σ₁' g₁') (hsp : Split σ σ₁ σ₂) (hside : BigJoin (σ₂.part g) σ₂.slots g₁)
    (hF : FitsAt sem σ g z) (hdz : Disjoint B (supp z.1)) :
    ∃ σ' N', Step M sem σ g s B N' σ' ∧ Split σ' σ₁' σ₂' ∧ N' ⊆ N ∪ supp z.1 :=
  BStep.proof_merge hW hM hb hside' hmv hfit₁ hsp hside hF hdz

/-! ## A move of the environment -/

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- **(P2), a move, apart.**  A move of `E` beside `σ` is the move beside `σ₁`, or it takes a result of
`σ₂`. -/
theorem Move.split_env {σ σ' σ₁ σ₂ : Cfg 𝔸 S W Fml X} {g g' g₁ : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} (hmv : Move sem σ g l σ' g') (hfit' : Fits sem σ' g')
    (hsp : Split σ σ₁ σ₂) (hside : BigJoin (σ₂.part g) σ₂.slots g₁) :
    (∃ σ₁' g₁', Split σ' σ₁' σ₂ ∧ BigJoin (σ₂.part g') σ₂.slots g₁' ∧ Move sem σ₁ g₁ l σ₁' g₁' ∧
        ∀ l₀, l = .node l₀ → Disjoint l₀.new (σ₂.pool.dom ∪ σ₂.out.dom)) ∨
      ∃ s x r r', l = .cont s x r (σ₂.tok.val s) ∧ σ₂.out.val s = some (x, r) ∧
        Join r (σ₂.tokPart s) r' ∧ Join g r' g' ∧
        Split σ' σ₁ ((σ₂.dropOut s).dropTok s) ∧
        BigJoin (((σ₂.dropOut s).dropTok s).part g') ((σ₂.dropOut s).dropTok s).slots g₁ :=
  Move.proof_split_env hmv hfit' hsp hside

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- **(P2), a move, together.**  A move of `E` beside `σ₁`, whose label can be a move of `E` alone, is the
move beside `σ`. -/
theorem Move.merge_env {σ σ₁ σ₁' σ₂ : Cfg 𝔸 S W Fml X} {g g' g₁ g₁' : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} (hmv : Move sem σ₁ g₁ l σ₁' g₁') (hok : MvOk sem g l g')
    (hnew : ∀ l₀, l = .node l₀ → Disjoint l₀.new (σ₂.pool.dom ∪ σ₂.out.dom))
    (hsp : Split σ σ₁ σ₂) (hside : BigJoin (σ₂.part g) σ₂.slots g₁)
    (hside' : BigJoin (σ₂.part g') σ₂.slots g₁') :
    ∃ σ', Move sem σ g l σ' g' ∧ Split σ' σ₁' σ₂ :=
  Move.proof_merge_env hmv hok hnew hsp hside hside'

/-! ## The two simulations -/

section Sims

variable {E : Env 𝔸 W Fml X}

/-- **(P2), apart.**  A good pool `σ` beside `E` is simulated by `σ₁` beside `E` with `σ₂`: a step of a thread
of `σ₁` is its step, a step of a thread of `σ₂` is a move, and a move of `E` is a move.  The names known
are the same. -/
theorem split_sim (hW : NomSepAlg.W1 𝔸 W) :
    Sys.Sim (sys M sem E) (W3 M sem E).joined
      (fun u v => JRel sem E u v ∧ u.1 = v.1 ∧ Good M sem u.1 u.2.1 (E.part u.2.2)) :=
  proof_split_sim hW

omit [Nominal 𝔸 X] in
/-- **(P2), together.**  A pool `σ₁` beside `E` with `σ₂` is simulated by the pool `σ` beside `E`: the steps of
the threads of `σ₁` and of `σ₂` are steps, and a move of `E` is a move. -/
theorem merge_sim (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) :
    Sys.Sim (W3 M sem E).joined (sys M sem E) (fun v u => JRel sem E u v) :=
  proof_merge_sim hW hM

/-- **(P2), for runs, apart.**  A run of a good pool `σ` beside `E` is a run of `σ₁` beside `E` with `σ₂`. -/
theorem beside_split (hW : NomSepAlg.W1 𝔸 W) (F : E.Q → Prop)
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}
    (hJ : JRel sem E u v) (hD : u.1 = v.1) (hG : Good M sem u.1 u.2.1 (E.part u.2.2))
    (h : (sys M sem E).Reach u u') :
    ∃ v', (sys M sem (E.beside M sem F)).Reach v v' ∧ JRel sem E u' v' ∧ u'.1 = v'.1 := by
  obtain ⟨v', hr, hJ', hD', -⟩ := (split_sim hW).reach ⟨hJ, hD, hG⟩ h
  rw [sys_beside]
  exact ⟨v', Sys3.reach_apart_iff.2 hr, hJ', hD'⟩

omit [Nominal 𝔸 X] in
/-- **(P2), for runs, together.**  A run of `σ₁` beside `E` with `σ₂` is a run of the pool `σ` beside `E`. -/
theorem beside_merge (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (F : E.Q → Prop)
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}
    (hJ : JRel sem E u v) (h : (sys M sem (E.beside M sem F)).Reach v v') :
    ∃ u', (sys M sem E).Reach u u' ∧ JRel sem E u' v' := by
  rw [sys_beside] at h
  exact (merge_sim hW hM).reach (R := fun v u => JRel sem E u v) hJ (Sys3.reach_apart_iff.1 h)

end Sims

end Pool

end SSA
