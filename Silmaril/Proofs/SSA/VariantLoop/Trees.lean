module

public import Silmaril.SSA.VariantLoop.Defs
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidLoop.Thms

/-! # Uniform loop witnesses from decreasing ghost variants

Independent results for **Neel Krishnaswami**'s *ssa-v2*,
`notes/concurrent/total-runs.md` (O1) at
`d074be4b2ee66ad5192b7889c8ffc0100a9e300d`.
See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.Pool.VariantLoop.Proofs
open Designated Designated.Ref Designated.SC Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {l k : S.LTy} {ι : Type}

variable (p : Plan T l k ι)

theorem unfold_tree (n : ι) (x : I.lab k) :
    p.tree n x = (p.body n x).bind (Sum.elim Tree.ret (p.follow n)) := by
  unfold Plan.tree
  rw [WellFounded.fix_eq]
  rfl

variable {p} {s : Finset A}

private theorem follow_at (hs : p.Supported s) (n : ι)
    (rec : ∀ m, p.less m n → FunSupports (↑s : Set A) (p.tree m)) :
    FunSupports (↑s : Set A) (p.follow n) := by
  intro π hp x
  unfold Plan.follow
  rw [hs.next π hp n x]
  split
  · next h => exact rec _ h π hp x
  · exact Tree.smul_bot π

theorem supports_tree (hs : p.Supported s) (n : ι) : FunSupports (↑s : Set A) (p.tree n) := by
  induction n using p.wf.induction with
  | h n rec =>
    have b := (hs.body n).bind (funSupports_elim_ret (follow_at hs n rec))
    rw [Set.union_self] at b
    exact (funext (unfold_tree p n)).symm ▸ b

theorem supports_follow (hs : p.Supported s) (n : ι) : FunSupports (↑s : Set A) (p.follow n) :=
  follow_at hs n fun m _ => supports_tree hs m

end SSA.Pool.VariantLoop.Proofs
