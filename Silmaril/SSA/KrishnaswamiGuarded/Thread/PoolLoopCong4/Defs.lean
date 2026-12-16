module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLoopCong4.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolGuess.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolForget.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolInvBack.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolLoopCong3.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLoopCong4.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' C X Y Z : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 A']
  [Nominal 𝔸 C] [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

/-! ## The two readings -/

section Readings

variable {E : Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] in
/-- The ids of the first pool are known. -/
theorem FRelOf.ids {I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Prop}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {D₁ : Finset 𝔸}
    {σ₁ : Cfg 𝔸 S W Fml Z} {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q}
    (h : FRelOf sem E I d u (D₁, σ₁, x)) : σ₁.pool.dom ∪ σ₁.out.dom ⊆ D₁ := by
  obtain ⟨ρ₁, -, -, -, -, -, hids⟩ := h
  exact hids

omit [Nominal 𝔸 Z] in
/-- The ids of the first pool are known. -/
theorem FRelRev.ids_via_sound {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {D₁ : Finset 𝔸}
    {σ₁ : Cfg 𝔸 S W Fml Z} {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q}
    (h : FRelGood M sem E d u (D₁, σ₁, x)) : σ₁.pool.dom ∪ σ₁.out.dom ⊆ D₁ :=
  FRelOf.ids h

end Readings

/-! ## The hypotheses -/

/-- **The hypotheses for two loops with states related by maps into a common type.**  The bodies
`c` and `c'` are safe from each part of their invariants `JL` and `JR`, for the invariants again where
they do not exit.  A state `a` of the first and a state `b` of the second are related if
`lam a = rho b`, and at related states, each with the part in its invariant, the rounds of `c` are below
the rounds of `c'`, seen at the common type (`hle`).  The set `K₀` has the invariant of `c`, without the
names known (`hJK`); it is where a state of the first loop has no names but those of its image and of
the part (`hN`), and a state of `K₀` related to a state in the invariant of `c'` is in the invariant
of `c` (`hKJ`). -/
structure LoopHypFin (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (JL : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (JR : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
    (K₀ : Set (A × Part 𝔸 W Fml)) (sd : Finset 𝔸)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))
    (lam : A → C) (rho : A' → C) : Prop where
  /-- (W1) -/
  hW : NomSepAlg.W1 𝔸 W
  /-- the actions keep what persists -/
  hM : ∀ a, M.PersAct a
  /-- the machine is equivariant -/
  hE : M.Equivariant
  /-- the machine invents no name -/
  hI : M.NoInvent
  /-- the formulas are equivariant -/
  hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ)
  /-- more names known keep the invariant of `c` -/
  hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → JL D₁ ⊆ JL D₂
  /-- more names known keep the invariant of `c'` -/
  hJ' : ∀ D₁ D₂, D₁ ⊆ D₂ → JR D₁ ⊆ JR D₂
  /-- the names of `c` -/
  hcs : FunSupports (↑sd : Set 𝔸) c
  /-- the names of `c'` -/
  hcs' : FunSupports (↑sd : Set 𝔸) c'
  /-- the names of `lam` -/
  hlam : FunSupports (↑sd : Set 𝔸) lam
  /-- the names of `rho` -/
  hrho : FunSupports (↑sd : Set 𝔸) rho
  /-- `c` is safe -/
  hc : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ JL D →
    M.SafeDRev sem (fun D => sumPost Set.univ (JL D)) (fun _ => ∅) D (c a) p
  /-- `c'` is safe -/
  hc' : ∀ D b p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R A') → (b, p) ∈ JR D →
    M.SafeDRev sem (fun D => sumPost Set.univ (JR D)) (fun _ => ∅) D (c' b) p
  /-- the names of `K₀` -/
  hK : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ K₀ → (π • a, π • p) ∈ K₀
  /-- the invariant of `c` is in `K₀` -/
  hJK : ∀ D, JL D ⊆ K₀
  /-- in `K₀`, a state has the names of its image and of the part -/
  hN : ∀ a p, (a, p) ∈ K₀ → supp a ⊆ sd ∪ supp (lam a) ∪ supp p
  /-- a state of `K₀` related to a state in the invariant of `c'` is in the invariant of `c` -/
  hKJ : ∀ D a b p, sd ⊆ D → (a, p) ∈ K₀ → (b, p) ∈ JR D → lam a = rho b →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → supp p ⊆ D →
    (a, p) ∈ JL D
  /-- the rounds are in the order, at related states -/
  hle : ∀ (n : ℕ) D a b p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
    Supports (↑D : Set 𝔸) (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R A') → lam a = rho b →
    (a, p) ∈ JL D → (b, p) ∈ JR D →
    LeRev M sem D (Tree.bind (Tree.rounds c n a) (Tree.rmap lam))
      (Tree.bind (Tree.rounds c' n b) (Tree.rmap rho)) p
  /-- the finite half: on finite runs the loop of `c'` shows what the loop of `c` shows, at related
  states -/
  hfin : ∀ D a b p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
    Supports (↑D : Set 𝔸) (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R A') → lam a = rho b →
    (a, p) ∈ JL D → (b, p) ∈ JR D →
    ShowsFinS M sem (fun _ => ∅) D (Tree.dagger c a) (Tree.dagger c' b) p

/-! ## A pool whose thread is about to start a round -/

/-- **A pool whose thread `t` is about to start a round of `c'`, at `b`, with a state `a` of the first
loop related to `b`.**  No run of the pool `σ` beside `E` from `q` comes to a fault (`Sound`), its names `D_R`
are known, and `t` is at the loop of `c'` at `b`, with the part `p`.  With the names `D`, which are more, `p` is in both invariants, at
`a` and at `b`.  The pool of the first loop is `σ` with the loop of `c` at `a` for `t`, with the names
`D`. -/
structure BdrySound (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (JL : Finset 𝔸 → Set (A × Part 𝔸 W Fml))
    (JR : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)) (sd : Finset 𝔸)
    (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (lam : A → C) (rho : A' → C) (t : 𝔸)
    (D_R D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml Y) (q : E.Q) (a : A) (b : A')
    (p : Part 𝔸 W Fml) : Prop where
  /-- the names of the pool are among those known for the first loop -/
  sub : D_R ⊆ D
  /-- the names of the loops are known -/
  base : sd ⊆ D
  /-- the thread -/
  thr : σ.pool.val t = some (Tree.dagger c' b, p)
  /-- the names of the pool are known -/
  known : Known E D_R σ q
  /-- the pool has the invariant: none of its runs comes to a fault -/
  sound : Sound M sem E (D_R, σ, q)
  /-- the states are related -/
  eq : lam a = rho b
  /-- the invariant of `c` -/
  memL : (a, p) ∈ JL D
  /-- the invariant of `c'` -/
  memR : (b, p) ∈ JR D
  /-- the names of the state of the first loop -/
  supL : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)
  /-- the names of the state of the second loop -/
  supR : Supports (↑D : Set 𝔸) (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R A')

end Pool

end SSA
