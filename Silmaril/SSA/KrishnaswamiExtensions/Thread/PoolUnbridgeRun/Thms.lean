module

public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridgeRun.Defs
import Silmaril.Proofs.SSA.KrishnaswamiExtensions.Thread.PoolUnbridgeRun

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolUnbridgeRun.lean
   Adapted from revision dc2923236a7349a66e9b3a9670d6590f23c112b5.
   See NOTICES/KrishnaswamiSSA for attribution. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg Machine

open scoped Pointwise ProdAlg

namespace Tree

variable {𝔸 : Type u} {Fml : Type u} {S : ActSig.{u}} {X : Type u}

/-- The embedding of the trees of the model in the thread trees with formulas is injective. -/
theorem thrF_injective :
    Function.Injective (thrF : Tree S.R X → Tree (thrSigF 𝔸 Fml S).R X) :=
  proof_thrF_injective

theorem thrF_eq_bot {c : Tree S.R X} :
    (thrF c : Tree (thrSigF 𝔸 Fml S).R X) = ⊥ ↔ c = ⊥ :=
  proof_thrF_eq_bot

/-- A support of a tree of the model as a thread tree with formulas supports the tree. -/
theorem supports_of_thrF [DecidableEq 𝔸] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {s : Set 𝔸} {c : Tree S.R X}
    (hs : Supports s (thrF c : Tree (thrSigF 𝔸 Fml S).R X)) : Supports s c :=
  proof_supports_of_thrF hs

end Tree

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

/-! ## A run renamed -/

/-- From a state whose names are known, a run to a pool and a state of the environment renamed
by a permutation that fixes the names known is a run to them. -/
theorem reach_rename (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D D' : Finset 𝔸} {π : FinPerm 𝔸}
    {σ σ' : Cfg 𝔸 S W Fml X} {q q' : E.Q} (hK : Known E D σ q) (hπ : ∀ a ∈ D, π a = a)
    (h : (sys M sem E).Reach (D, σ, q) (D', π • σ', π • q')) :
    ∃ D'', (sys M sem E).Reach (D, σ, q) (D'', σ', q') :=
  proof_reach_rename hE hsem hK hπ h

/-! ## From the tree to the pool -/

section Forth

variable {E : SSA.Env 𝔸 W} {t : 𝔸} {o : Option Fml}

variable (sem t o) in
/-- **A run of `c` beside `E` is a run of `c ; ret ∘ inl` beside `E.pool.seg`.**  The state of
`E.pool.seg` has the pool of `t` with a hole, the state of `E`, and the frame with the run token of
`t`. -/
theorem along_poolSeg :
    Sys.Sim (M.asys (X := X) E)
      (M.asys (X := Tree.End 𝔸 Fml S X) ((E.pool Fml X).seg S sem))
      (fun v v' => v' = (v.1, Tree.bind v.2.1 (fun x => Tree.ret (.inl x)), v.2.2.1,
        ((Cfg.one Tbl.nil t ⊥ (((emp : W), emp) : Part 𝔸 W Fml) o : Cfg 𝔸 S W Fml X), v.2.2.2,
          ((E.frame v.2.2.2, (optTok W t o).2) : Part 𝔸 W Fml)))) :=
  proof_along_poolSeg sem t o

variable [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸} {c : Tree S.R X} {h : W} {q : E.Q}

/-- **A finite run of `c` beside `E` is one of the pool beside `E.pool`.** -/
theorem covers_of_along (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known (E.pool Fml X) D
      (Cfg.one Tbl.nil t (Tree.thrF c) ((h, emp) : Part 𝔸 W Fml) o) q)
    (hf : E.Fits h q) {q' : E.Q} (hx : M.ACovers E D c h q q') :
    Covers M sem (E.pool Fml X) D
      (Cfg.one Tbl.nil t (Tree.thrF c) ((h, emp) : Part 𝔸 W Fml) o) q q' :=
  proof_covers_of_along hW hE hI hsem hK hf hx

/-- **A divergence of `c` beside `E` is one of the pool beside `E.pool`.** -/
theorem divAt_of_along (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known (E.pool Fml X) D
      (Cfg.one Tbl.nil t (Tree.thrF c) ((h, emp) : Part 𝔸 W Fml) o) q)
    (hf : E.Fits h q) {q' : E.Q} (hx : M.ADivAt E D c h q q') :
    DivAt M sem (E.pool Fml X) D
      (Cfg.one Tbl.nil t (Tree.thrF c) ((h, emp) : Part 𝔸 W Fml) o) q q' :=
  proof_divAt_of_along hW hE hI hsem hK hf hx

/-- **A run of `c` beside `E` with infinitely many marked moves is one of the pool beside
`E.pool`.** -/
theorem infs_of_along (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known (E.pool Fml X) D
      (Cfg.one Tbl.nil t (Tree.thrF c) ((h, emp) : Part 𝔸 W Fml) o) q)
    (hf : E.Fits h q) (hx : M.AInfs E D c h q) :
    Infs M sem (E.pool Fml X) D
      (Cfg.one Tbl.nil t (Tree.thrF c) ((h, emp) : Part 𝔸 W Fml) o) q :=
  proof_infs_of_along hW hE hI hsem hK hf hx

/-- **A run of `c` beside `E` that exits is a run of the pool beside `E.pool` that ends**, with the
result and the state of the exit in the outbox, and with no token. -/
theorem ends_of_along (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known (E.pool Fml X) D
      (Cfg.one Tbl.nil t (Tree.thrF c) ((h, emp) : Part 𝔸 W Fml) o) q)
    (hf : E.Fits h q) {B N : Finset 𝔸} {x : X} {h' : W} {q'' : E.Q}
    (hx : M.AExits E D c h q B N x h' q'') :
    Ends M sem (E.pool Fml X) D
      (Cfg.one Tbl.nil t (Tree.thrF c) ((h, emp) : Part 𝔸 W Fml) o) q
      (Cfg.oneRet Tbl.nil t x ((h', emp) : Part 𝔸 W Fml) o) q'' :=
  proof_ends_of_along hW hE hI hsem hK hf hx

end Forth

section Back

variable {E : SSA.Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {o : Option Fml}
  {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.pool Fml X).Q} {v : Finset 𝔸 × Tree S.R X × W × E.Q}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- The pool of a thread that has returned has no step. -/
theorem not_step_oneRet {E : Env 𝔸 W Fml X} {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {x : X}
    {p : Part 𝔸 W Fml} {o : Option Fml} {q : E.Q} {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} :
    ¬ (sys M sem E).step (D, Cfg.oneRet T t x p o, q) u' :=
  proof_not_step_oneRet

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- The pool of a thread that has returned does not diverge. -/
theorem not_div_oneRet {E : Env 𝔸 W Fml X} {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {x : X}
    {p : Part 𝔸 W Fml} {o : Option Fml} {q : E.Q} :
    ¬ (sys M sem E).Div (D, Cfg.oneRet T t x p o, q) :=
  proof_not_div_oneRet

/-- **A step of the pool is a step of the tree, or the step of `ret x`**, after which the pool is
that of the thread returned. -/
theorem Back.step (hW : NomSepAlg.W1 𝔸 W) (hR : Back E t o u v)
    (hs : (sys M sem (E.pool Fml X)).step u u') :
    (∃ v', (M.asys E).step v v' ∧ Back E t o u' v') ∨
      ∃ (D' : Finset 𝔸) (x : X) (h : W) (q : E.Q),
        u' = (D', Cfg.oneRet Tbl.nil t x ((h, emp) : Part 𝔸 W Fml) o, q) ∧ Back E t o u' v :=
  Back.proof_step hW hR hs

/-- **A move of `E.pool` beside the pool is a move of `E` beside the tree.** -/
theorem Back.move (hW : NomSepAlg.W1 𝔸 W) {acc : Bool} (hR : Back E t o u v)
    (hm : (sys M sem (E.pool Fml X)).move u acc u') :
    ∃ v', (M.asys E).move v acc v' ∧ Back E t o u' v' :=
  Back.proof_move hW hR hm

/-- A pool with a thread at `⊥` is the tree `⊥`. -/
theorem Back.bot (hR : Back E t o u v) (hb : (sys M sem (E.pool Fml X)).bot u) :
    (M.asys E).bot v :=
  Back.proof_bot hR hb

/-- A finite run of the pool is one of the tree. -/
theorem Back.reach (hW : NomSepAlg.W1 𝔸 W) (hR : Back E t o u v)
    (h : (sys M sem (E.pool Fml X)).Reach u u') :
    ∃ v', (M.asys E).Reach v v' ∧ Back E t o u' v' :=
  Back.proof_reach hW hR h

/-- A divergence of the pool is one of the tree: after the step of `ret x` the pool has no step. -/
theorem Back.div (hW : NomSepAlg.W1 𝔸 W) (hR : Back E t o u v)
    (h : (sys M sem (E.pool Fml X)).Div u) : (M.asys E).Div v :=
  Back.proof_div hW hR h

/-- A run of the pool with infinitely many marked moves is one of the tree. -/
theorem Back.inf (hW : NomSepAlg.W1 𝔸 W) (hR : Back E t o u v)
    (h : (sys M sem (E.pool Fml X)).Inf u) : (M.asys E).Inf v :=
  Sys.inf_of (R := Back E t o) (fun _ _ _ hR hr => hR.reach hW hr) (fun u v u' hR hm => by
    obtain ⟨v', hv', hR'⟩ := hR.move hW hm
    exact ⟨v, v', Sys.Reach.refl v, hv', hR'⟩) hR h

variable {D : Finset 𝔸} {c : Tree S.R X} {h : W} {q : E.Q}

/-- **A finite run of the pool beside `E.pool` is one of `c` beside `E`.** -/
theorem along_of_covers (hW : NomSepAlg.W1 𝔸 W)
    (hK : Known (E.pool Fml X) D
      (Cfg.one Tbl.nil t (Tree.thrF c) ((h, emp) : Part 𝔸 W Fml) o : Cfg 𝔸 S W Fml X) q)
    {q' : E.Q}
    (hx : Covers M sem (E.pool Fml X) D
      (Cfg.one Tbl.nil t (Tree.thrF c) ((h, emp) : Part 𝔸 W Fml) o) q q') :
    M.ACovers E D c h q q' := by
  obtain ⟨D', σ', hr⟩ := hx
  obtain ⟨⟨Da, c₁, h₁, q₁⟩, hv, hR'⟩ := (Back.run subset_rfl hK).reach hW hr
  cases hR' <;> exact ⟨_, _, _, hv⟩

/-- **A divergence of the pool beside `E.pool` is one of `c` beside `E`.** -/
theorem along_of_divAt (hW : NomSepAlg.W1 𝔸 W)
    (hK : Known (E.pool Fml X) D
      (Cfg.one Tbl.nil t (Tree.thrF c) ((h, emp) : Part 𝔸 W Fml) o : Cfg 𝔸 S W Fml X) q)
    {q' : E.Q}
    (hx : DivAt M sem (E.pool Fml X) D
      (Cfg.one Tbl.nil t (Tree.thrF c) ((h, emp) : Part 𝔸 W Fml) o) q q') :
    M.ADivAt E D c h q q' :=
  proof_along_of_divAt hW hK hx

/-- **A run of the pool beside `E.pool` with infinitely many marked moves is one of `c` beside
`E`.** -/
theorem along_of_infs (hW : NomSepAlg.W1 𝔸 W)
    (hK : Known (E.pool Fml X) D
      (Cfg.one Tbl.nil t (Tree.thrF c) ((h, emp) : Part 𝔸 W Fml) o : Cfg 𝔸 S W Fml X) q)
    (hx : Infs M sem (E.pool Fml X) D
      (Cfg.one Tbl.nil t (Tree.thrF c) ((h, emp) : Part 𝔸 W Fml) o) q) :
    M.AInfs E D c h q :=
  (Back.run subset_rfl hK).inf hW hx

/-- **A run of the pool beside `E.pool` that ends is a run of `c` beside `E` that exits**: the pool
at the end is that of the thread returned, with the result and the state of the exit. -/
theorem along_of_ends (hW : NomSepAlg.W1 𝔸 W)
    (hK : Known (E.pool Fml X) D
      (Cfg.one Tbl.nil t (Tree.thrF c) ((h, emp) : Part 𝔸 W Fml) o : Cfg 𝔸 S W Fml X) q)
    {σ' : Cfg 𝔸 S W Fml X} {q'' : E.Q}
    (hx : Ends M sem (E.pool Fml X) D
      (Cfg.one Tbl.nil t (Tree.thrF c) ((h, emp) : Part 𝔸 W Fml) o) q σ' q'') :
    ∃ (B N : Finset 𝔸) (x : X) (h' : W), M.AExits E D c h q B N x h' q'' ∧
      σ' = Cfg.oneRet Tbl.nil t x ((h', emp) : Part 𝔸 W Fml) o :=
  proof_along_of_ends hW hK hx

end Back

end Pool

end SSA
