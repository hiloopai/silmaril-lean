module

public import Silmaril.SSA.KrishnaswamiPoolLazyBack13.Thread.PoolLazyProph.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPoolLazyBack13.Thread.PoolLazyBackBind

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackBind.lean
   Revision 35c1ddb8d54016a819c931eaf954b576c48e3f1d. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V35c1ddb8.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

omit [Infinite 𝔸] in
/-- The permutation of a list of bindings with one more binding last. -/
theorem bdPerm_append_one (pre : List (𝔸 × 𝔸)) (w u : 𝔸) :
    bdPerm (pre ++ [(w, u)]) = bdPerm pre * FinPerm.swap w u :=
  proof_bdPerm_append_one pre w u

omit [Infinite 𝔸] in
/-- A swap fixes a set that has neither of its names. -/
theorem map_swap_of_fixes {A : Finset 𝔸} {w u : 𝔸} (h : ∀ a ∈ A, a ≠ w ∧ a ≠ u) :
    A.map (FinPerm.swap w u).toEmbedding = A :=
  proof_map_swap_of_fixes h

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- A permuted finite map at a name that the permutation fixes. -/
theorem FMap.smul_val_of_fix {β : Type*} [SMul (FinPerm 𝔸) β] {π : FinPerm 𝔸} {m : FMap 𝔸 β}
    {a : 𝔸} (h : π a = a) : (π • m).val a = (m.val a).map fun b => π • b :=
  FMap.proof_smul_val_of_fix h

omit [Infinite 𝔸] in
/-- A set apart from the stand-ins before a binding, renamed by the swap, is apart from the stand-ins
after it. -/
theorem LzSt.disjoint_bind_wait {Q : Type u} [MulAction (FinPerm 𝔸) Q] {x : LzSt 𝔸 S W Fml Y Q}
    {w u : 𝔸} {A : Finset 𝔸} (h : Disjoint A x.wait) :
    Disjoint (A.map (FinPerm.swap w u).toEmbedding) (x.bind w u).wait :=
  LzSt.proof_disjoint_bind_wait h

omit [Infinite 𝔸] in
/-- The names of the tokens of a permuted part. -/
theorem tkn_smul (π : FinPerm 𝔸) (p : Part 𝔸 W Fml) :
    tkn (π • p) = (tkn p).map π.toEmbedding :=
  proof_tkn_smul π p

/-- A support of a part has the names of its tokens. -/
theorem tkn_subset_of_supports {p : Part 𝔸 W Fml} {s : Finset 𝔸}
    (h : Supports (↑s : Set 𝔸) p) : tkn p ⊆ s :=
  proof_tkn_subset_of_supports h

/-- **Case 6, one binding.** -/
theorem LzBack.bind_one
    (hownE : ∀ (π : FinPerm 𝔸) (h : W), own (π • h) = (own h).map π.toEmbedding)
    {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {g : Part 𝔸 W Fml}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y}
    {x' : LibSt 𝔸 S W Fml Y E.Q} {w u : 𝔸}
    (hB : LzBack M sem E fz own G bs gh D σ g x D' σ' x')
    (hw : w ∈ x.wait) (hu : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x ∧ u ∉ s₀) (huD : u ∈ D)
    (hpr : PrAt bs (x.bind w u)) :
    LzBack M sem E fz own G bs gh D σ g (x.bind w u) D' σ' x' :=
  LzBack.proof_bind_one hownE hB hw hu huD hpr

/-- **Case 6: the bindings at a label, on the relation alone.** -/
theorem LzBack.bind
    (hownE : ∀ (π : FinPerm 𝔸) (h : W), own (π • h) = (own h).map π.toEmbedding)
    {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {g : Part 𝔸 W Fml}
    {x y₀ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {l : MvLbl 𝔸 W Fml Z}
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (hB : LzBack M sem E fz own G bs gh D σ g x D' σ' x')
    (hbd : LzBd x l y₀) (hgiven : l.given ⊆ D) (hpr : PrAt bs y₀) :
    LzBack M sem E fz own G bs gh D σ g y₀ D' σ' x' :=
  LzBack.proof_bind hownE hB hbd hgiven hpr

end SSA.V35c1ddb8.SC.Pool
