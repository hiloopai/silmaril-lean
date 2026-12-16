module

public import Silmaril.SSA.PoolBisim.Defs
public import Silmaril.SSA.Krishnaswami.Thread.TEqSmul.Thms

/-!
# Inverting the two tree embeddings for typed refinement

New proofs for Neel Krishnaswami’s *ssa-v2*, concurrent notes P7 and P8.
-/

public section

universe u

namespace SSA.PoolBisim.Proofs
open Machine Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {p : Part 𝔸 W Fml} {c c' : Tree (thrSigF 𝔸 Fml S).R X}

/-- Observe the immediate exit beside a stationary empty frame. -/
private theorem pair_of_ret {ρ : Finset 𝔸 → X → X → W → Prop} {x y : X} {h : W}
    (hr : M.RelHalf ρ D (Tree.ret x) (Tree.ret y) h) {G : Finset 𝔸} (hG : D ⊆ G) :
    ρ G x y h := by
  obtain ⟨B, z, e, _, r⟩ := hr.exits (Env.triv 𝔸 W) G PUnit.unit hG
    (Env.triv_named G) (Env.triv_supports _ _) (Env.triv_fits _ _) ∅ ∅ x h PUnit.unit
    (.ret _ _ _ _) ∅
  obtain ⟨rfl, rfl, _⟩ := e.of_ret
  simpa only [Finset.union_empty] using r

theorem ref_node_inv {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ κ' : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X}
    (hr : M.TRef sem Q Sp D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ)
      (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') p)
    {G : Finset 𝔸} (hG : D ⊆ G) : NodeRel sem (M.TRef sem) Q Sp G k v κ κ' p := by
  have hh := hr.unfold.seg
  rw [Tree.cut_thr, Tree.cut_thr] at hh
  rcases pair_of_ret hh hG with ⟨_, ex, _⟩ | ⟨f, g, l, w, d, d', ef, eg, hx, hy, rel⟩
  · cases ex
  · obtain rfl := Sum.inr.inj ef
    obtain rfl := Sum.inr.inj eg
    rw [Tree.fs_val hr.unfold.safe.supports] at hx
    rw [Tree.fs_val hr.unfold.safe'.supports] at hy
    cases Tree.node_act_inj hx
    obtain rfl := Tree.node_inj hx
    obtain rfl := Tree.node_inj hy
    exact rel

/-- Project each cut back to its machine tree. Thread ends map to bottom. -/
theorem ref_nom (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {c c' : Tree S.R X} (hr : M.TRef sem Q Sp D (Tree.thrF c) (Tree.thrF c') p) :
    M.RefNom D c c' p.1 := by
  let f : Tree.End 𝔸 Fml S X → Tree S.R X := Sum.elim Tree.ret fun _ => ⊥
  have hf : FunSupports (↑D : Set 𝔸) f := by
    intro π _ e
    cases e with
    | inl x => exact Tree.smul_ret π x
    | inr _ => exact Tree.smul_bot π
  have undo (b : Tree S.R X) :
      Tree.bind (Tree.cut (Tree.thrF b : Tree (thrSigF 𝔸 Fml S).R X)) f = b := by
    rw [Tree.cut_thrF, Tree.bind_assoc]
    simp only [Tree.ret_bind, f, Sum.elim_inl, Tree.bind_ret]
  have u := hr.unfold
  have hp := supp_fst_sub u.part
  have hc := Tree.supports_cut u.safe.supports
  have hc' := Tree.supports_cut u.safe'.supports
  have h₁ := Tree.supports_bind hc hf
  have h₂ := Tree.supports_bind hc' hf
  rw [undo, Set.union_self] at h₁ h₂
  apply RelHalf.refNom hI hW h₁ h₂ hp
  rw [← undo c, ← undo c']
  apply RelHalf.bind hE hI hW hc hc' hp hf hf u.seg
  intro E _ D' q _ _ _ _ B N x w q' B' x' _ _ he
  have heq : f x = f x' := by
    rcases he with ⟨_, rfl, rfl⟩ | ⟨_, _, _, _, _, _, rfl, rfl, _⟩ <;> rfl
  rw [heq]
  exact RelHalf.id fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl

end SSA.PoolBisim.Proofs
