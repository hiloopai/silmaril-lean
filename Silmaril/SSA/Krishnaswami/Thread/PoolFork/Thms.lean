module

public import Silmaril.SSA.Krishnaswami.Thread.PoolFork.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolFork

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolFork.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- A finite map is in a reflexive relation with itself. -/
theorem MRel.refl {β : Type*} {r : β → β → Prop} (hr : ∀ x, r x x) (m : FMap 𝔸 β) :
    MRel r m m :=
  MRel.proof_refl hr m

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **A step of a thread at `fork[P, Q]`** is the step of `fork`: a part in `P` goes to a child with a new
id, with the run token, and the parent gets the handle.  The id is not that of a run token of the
whole. -/
theorem Step.fork_inv {σ σ₁ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    {P Q : Fml} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Q)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (h : Step M sem σ g s B N σ₁)
    (hs : σ.pool.val s = some (Tree.node ⟨.inr .fork, (P, Q)⟩ κ, p)) :
    ∃ (pc pp pp' z : Part 𝔸 W Fml) (a : 𝔸) (T' : Tbl 𝔸 W Fml), B = {a} ∧ N = {a} ∧
      Precise sem P ∧ pc ∈ sem P ∧ Join pc pp p ∧ a ∉ σ.pool.dom ∧ a ∉ σ.out.dom ∧
      TAct sem σ.toTbl pp (.fork a Q) T' pp' ∧ BigJoin (σ.part g) σ.slots z ∧
      a ∉ z.2.2.2.dom ∧
      σ₁ = (((σ.setThr a (κ (Sum.inr PUnit.unit)) pc).withTbl T').setThr s (κ (Sum.inl a))
        pp').setTok a Q :=
  Step.proof_fork_inv h hs

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- A move beside the pool of one thread is a move beside the pool with another tree for the
thread.  The pool after has the same thread, with its run token if it has no result. -/
theorem Move.one {T : Tbl 𝔸 W Fml} {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {tk : FMap 𝔸 Fml} {out : FMap 𝔸 (X × Part 𝔸 W Fml)}
    {rest g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X} {σ₁ : Cfg 𝔸 S W Fml X}
    (h : Move sem (⟨T, FMap.single t (c, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) g l σ₁ g')
    (c' : Tree (thrSigF 𝔸 Fml S).R X) :
    ∃ (T₁ : Tbl 𝔸 W Fml) (tk₁ : FMap 𝔸 Fml) (out₁ : FMap 𝔸 (X × Part 𝔸 W Fml)),
      σ₁ = ⟨T₁, FMap.single t (c, p), tk₁, out₁, rest⟩ ∧ (t ∉ out.dom → tk₁.val t = tk.val t) ∧
      Move sem (⟨T, FMap.single t (c', p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) g l
        ⟨T₁, FMap.single t (c', p), tk₁, out₁, rest⟩ g' :=
  Move.proof_one h c'

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]

/-- **(P3), for two threads.**  If `c₁ ≤ c₁'` and `c₂ ≤ c₂'`, a good pool with the thread `t₁` at `c₁` and the
thread `t₂` at `c₂` is below the pool with `t₁` at `c₁'` and `t₂` at `c₂'`. -/
theorem LeS.poolLe₂ (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp₁ Sp₂ : Finset 𝔸 → Set (Part 𝔸 W Fml)} {s₁ s₂ D : Finset 𝔸}
    {c₁ c₁' c₂ c₂' : Tree (thrSigF 𝔸 Fml S).R X} {p₁ p₂ : Part 𝔸 W Fml}
    (h₁ : LeS M sem Sp₁ s₁ c₁ c₁' p₁) (h₂ : LeS M sem Sp₂ s₂ c₂ c₂' p₂)
    (hs₁ : s₁ ⊆ D) (hs₂ : s₂ ⊆ D) {σ : Cfg 𝔸 S W Fml X} {t₁ t₂ : 𝔸} (hne : t₂ ≠ t₁)
    (ht₁ : σ.pool.val t₁ = some (c₁, p₁)) (ht₂ : σ.pool.val t₂ = some (c₂, p₂)) {q : E.Q}
    (hK : Known E D σ q) (hG : Good M sem D σ (E.part q))
    (hSp₁ : StopOk sem Sp₁ (σ.tok.val t₁)) (hSp₂ : StopOk sem Sp₂ (σ.tok.val t₂)) :
    PoolLe M sem E D σ ((σ.setThr t₁ c₁' p₁).setThr t₂ c₂' p₂) q :=
  LeS.proof_poolLe₂ hW hM hE hI hsem h₁ h₂ hs₁ hs₂ hne ht₁ ht₂ hK hG hSp₁ hSp₂

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- The pools of one thread with the same part, and the same table, run tokens, outbox and rest,
have the same parts. -/
theorem prel_one (T : Tbl 𝔸 W Fml) (t : 𝔸) (c c' : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) (tk : FMap 𝔸 Fml) (out : FMap 𝔸 (X × Part 𝔸 W Fml))
    (rest : Part 𝔸 W Fml) :
    PRel (fun _ _ => True) Eq (⟨T, FMap.single t (c, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X)
      ⟨T, FMap.single t (c', p), tk, out, rest⟩ :=
  proof_prel_one T t c c' p tk out rest

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D₀ : Finset 𝔸} {P Qf : Fml}
  {κ κ' : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {t : 𝔸} {p : Part 𝔸 W Fml}

/-- **Until the thread forks**, the two pools take the same moves.  The step of `fork` is the same in
both, and after it the pools are in the order, by (P3) for the child and for the parent. -/
theorem fork_until (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hchild : ∀ a ∉ D₀, ∀ pc pp, pc ∈ sem P → Join pc pp p →
      LeS M sem (fun _ => sem Qf) (insert a D₀) (κ (Sum.inr PUnit.unit))
        (κ' (Sum.inr PUnit.unit)) pc)
    (hparent : ∀ a ∉ D₀, ∀ pc pp pp', pc ∈ sem P → Join pc pp p → Join pp (hdl W a Qf) pp' →
      LeS M sem Sp (insert a D₀) (κ (Sum.inl a)) (κ' (Sum.inl a)) pp') :
    (sys M sem E).Until (sys M sem E)
      (ForkSt M sem E Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ)
        (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ') t p)
      (fun u v => v.1 = u.1 ∧ v.2.2 = u.2.2 ∧ PoolLe M sem E u.1 u.2.1 v.2.1 u.2.2) :=
  proof_fork_until hW hM hE hI hsem hchild hparent

/-- **(P4), `fork`.**  Let the two trees be safe.  Let the child of `κ` be below the child of `κ'`, at each
part in `P` that the part has, for a thread that stops with a part of `Qf`.  Let the parent of `κ` be
below the parent of `κ'`, at the other part with the handle of the child.  Both are asked knowing
the id of the child, which is new.  Then `fork[P, Qf]` followed by `κ` is below `fork[P, Qf]` followed
by `κ'`. -/
theorem LeS.fork (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hs : M.SafeD sem (fun _ => Set.univ) Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) p)
    (hs' : M.SafeD sem (fun _ => Set.univ) Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ') p)
    (hchild : ∀ a ∉ D₀, ∀ pc pp, pc ∈ sem P → Join pc pp p →
      LeS M sem (fun _ => sem Qf) (insert a D₀) (κ (Sum.inr PUnit.unit))
        (κ' (Sum.inr PUnit.unit)) pc)
    (hparent : ∀ a ∉ D₀, ∀ pc pp pp', pc ∈ sem P → Join pc pp p → Join pp (hdl W a Qf) pp' →
      LeS M sem Sp (insert a D₀) (κ (Sum.inl a)) (κ' (Sum.inl a)) pp') :
    LeS M sem Sp D₀ (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ) (Tree.node ⟨.inr .fork, (P, Qf)⟩ κ') p :=
  LeS.proof_fork hW hM hE hI hsem hs hs' hchild hparent

end Pool

end SSA
