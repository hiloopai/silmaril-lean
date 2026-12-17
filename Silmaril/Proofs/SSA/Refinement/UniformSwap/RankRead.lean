module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankQuiet
public import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankContext

/-!
# Normalizing read-only prefixes in mark tests

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6
and refinement §4.14. Uses the run calculus of
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap

open Sys.MarkRank Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {Y Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

variable {sd : Finset 𝔸} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

namespace Proofs

open Sys.MarkRank.Proofs

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸}
  {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q} {p g : Part 𝔸 W Fml}
  {a b : Tree (thrSigF 𝔸 Fml S).R Z} {d e : Z → Tree (thrSigF 𝔸 Fml S).R Y}

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
  (hE : M.Equivariant) (hI : M.NoInvent) (hsem : ∀ (π : FinPerm 𝔸) φ, ∀ p ∈ sem φ, π • p ∈ sem (π • φ))

variable (branch : ∀ (X : Type u) [Nominal 𝔸 X], LocalDivergence.FiniteBranching M sem X)
  (localAct : ∀ a, M.LocalAct a) (nb : ∀ a w, M.step a w ≠ some ∅)

abbrev ReturnsEq (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (D : Finset 𝔸) (a b : Tree (thrSigF 𝔸 Fml S).R Z) (p : Part 𝔸 W Fml) :=
  MarkEq M sem (fun _ => Set.univ) (fun _ => ∅) D a b p

include hW hM hE hI hsem in
theorem same_tail (ds : FunSupports (↑D : Set 𝔸) d)
    (sa : SafeRetRev M sem D (Tree.bind a d) p) (sb : SafeRetRev M sem D (Tree.bind b d) p)
    (m : ReturnsEq M sem D a b p) : ReturnsEq M sem D (Tree.bind a d) (Tree.bind b d) p := by
  have go {a b : Tree (thrSigF 𝔸 Fml S).R Z} (sa : SafeRetRev M sem D (Tree.bind a d) p)
      (cmp : Demands M sem (fun _ => ∅) D a b p) :
      Demands M sem (fun _ => ∅) D (Tree.bind a d) (Tree.bind b d) p := by
    intro U sub k E act T t o q st stop fit yes
    let σ := Cfg.one T t (Tree.bind a d) p o
    have ht : σ.pool.val t = some (Tree.bind a d, p) := FMap.val_single_self ..
    have step := rank_bind_left hW hM hE hI hsem k (cmp U sub k) (stopOk_empty _) ds sub ht
      (st.known (sa.supports.mono (Finset.coe_subset.mpr sub))) fit
    dsimp only [σ] at step
    rw [Cfg.setThr_oneD16, Cfg.setThr_oneD16] at step
    exact step (good_one_of_safeDRev sa sub stop fit) yes
  exact ⟨sa, sb, go sa m.forward, go sb m.backward⟩

include hW hM hE hI hsem branch localAct nb in
theorem mark_ends (s : SafeRetRev M sem D a p) (s' : SafeRetRev M sem D b p)
    (eq : M.AgreeNom D (Tree.cut a) (Tree.cut b) p.1)
    (nd : ∀ (F : SSA.Env 𝔸 W) [MulAction (FinPerm 𝔸) F.Q] U q, D ⊆ U →
      F.Named U → Supports (↑U : Set 𝔸) q → F.Fits p.1 q → ∀ x, ¬ M.ADivAt F U (Tree.cut b) p.1 q x) :
    ReturnsEq M sem D a b p := by
  refine ⟨s, s', demands_of_end hW hM hE hI hsem (branch Z) localAct nb s s' eq ?_,
    demands_of_end hW hM hE hI hsem (branch Z) localAct nb s' s eq.symm nd⟩
  exact fun F _ U q sub named state fit x div =>
    nd F U q sub named state fit x ((eq.divAt F U q sub named state fit x).mp div)

/-- Normal form of an isolated read-only region at one entry. -/
inductive ReadForm (M : Machine 𝔸 S W) (D : Finset 𝔸) (a : Tree (thrSigF 𝔸 Fml S).R Z)
    (p : Part 𝔸 W Fml) : Option Z → Prop
  | bot (h : M.AgreeNom D (Tree.cut a) ⊥ p.1) : ReadForm M D a p none
  | ret {x} (sx : Supports (↑D : Set 𝔸) x) (h : M.AgreeNom D (Tree.cut a) (Tree.ret (Sum.inl x)) p.1) :
      ReadForm M D a p (some x)

include hW hM hE hI in
theorem read_form (s : SafeRetRev M sem D a p) (hp : supp p ⊆ D) (ro : M.RoSeg D a p.1) :
    ∃ v, ReadForm M D a p v := by
  have hh := Machine.supp_fst_sub hp
  rcases ro.cases hE hW hM s.supports hh with bot | ⟨x, ret⟩
  · exact ⟨_, .bot bot⟩
  · exact ⟨_, .ret (Machine.supports_of_agree_inl hI hW s.supports hh ret) ret⟩

include hW hM hE hI hsem branch localAct nb in
theorem read_bind (s : SafeRetRev M sem D a p) (hp : supp p ⊆ D) (ro : M.RoSeg D a p.1)
    {v} (form : ReadForm M D a p v) (ds : FunSupports (↑D : Set 𝔸) d)
    (both : SafeRetRev M sem D (Tree.bind a d) p) :
    ReturnsEq M sem D (Tree.bind a d) (v.elim ⊥ d) p := by
  cases form with
  | bot h =>
    change ReturnsEq M sem D (Tree.bind a d) ⊥ p
    have eq := Machine.cut_bind_bot hE hI hW s.supports (Machine.supp_fst_sub hp) ds h
    have bot : SafeRetRev M sem D (⊥ : Tree (thrSigF 𝔸 Fml S).R Y) p := Machine.safeD_botRev ..
    exact ⟨both, bot, demands_bot hW hE hI hsem both.supports bot.supports eq,
      demands_bot hW hE hI hsem bot.supports both.supports (by rw [Tree.cut_bot]; exact .refl ..)⟩
  | @ret x sx h =>
    have sb : SafeRetRev M sem D (Tree.ret x) p :=
      Machine.safeD_retRev (supports_ret_selfD16 sx) (Set.mem_univ _)
    have post : SafeRetRev M sem D (d x) p :=
      Machine.SafeDRev.of_bind_ret hE hI hW hM hsem (by intro π _; simp) (by intro π _; simp)
        hp s.supports ds (Machine.psiRo_safe ro.psi) h both
    have head := mark_ends hW hM hE hI hsem branch localAct nb s sb (by rwa [Tree.cut_ret])
      (by intro F act U q sub named state fit y; rw [Tree.cut_ret]; exact ret_no_div _ fit y)
    have cmp := same_tail hW hM hE hI hsem ds both (by rw [Tree.ret_bind]; exact post) head
    rwa [Tree.ret_bind] at cmp

include hW hM hE hI hsem branch localAct nb in
theorem read_pair {X : Type u} [Nominal 𝔸 X] {c : Tree (thrSigF 𝔸 Fml S).R X}
    {r : Z → X → Tree (thrSigF 𝔸 Fml S).R Y}
    (hp : supp p ⊆ D) (sa : SafeRetRev M sem D a p) (sc : SafeRetRev M sem D c p)
    (ra : M.RoSeg D a p.1) (rc : M.RoSeg D c p.1)
    {v w} (av : ReadForm M D a p v) (cw : ReadForm M D c p w)
    (rs : FunSupports (↑D : Set 𝔸) fun z : Z × X => r z.1 z.2)
    (s : SafeRetRev M sem D (Tree.bind a fun z => Tree.bind c (r z)) p) :
    ReturnsEq M sem D (Tree.bind a fun z => Tree.bind c (r z)) (v.elim ⊥ fun z => w.elim ⊥ (r z)) p := by
  have m := read_bind hW hM hE hI hsem branch localAct nb sa hp ra av (Machine.funSupports_bind_snd sc.supports rs) s
  cases av with
  | bot => exact m
  | @ret x sx _ =>
    have fs : FunSupports (↑D : Set 𝔸) (r x) := fun π fix y => by
      have h : π • r x y = r (π • x) (π • y) := rs π fix (x, y)
      rwa [sx π fix] at h
    exact mark_trans m (read_bind hW hM hE hI hsem branch localAct nb sc hp rc cw fs m.safe')

end Proofs

end SSA.Pool.UniformSwap
