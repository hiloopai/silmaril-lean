module

public import Silmaril.SSA.VariantLoop.Defs
public import Silmaril.SSA.KrishnaswamiDesignations.Std.Thr.Thms
import Silmaril.Proofs.SSA.VariantLoop.Cover
import Silmaril.Proofs.SSA.VariantLoop.Standard

/-! # Uniform loop witnesses from decreasing ghost variants

Independent results for **Neel Krishnaswami**'s *ssa-v2*,
`notes/concurrent/total-runs.md` (O1) at
`d074be4b2ee66ad5192b7889c8ffc0100a9e300d`.
See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.Pool.VariantLoop
open Designated Designated.Ref Designated.SC Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {l k : S.LTy} {ι : Type}

variable {p : Plan T l k ι} {s : Finset A}

/-- One round of the constructed witness, including its feedback dispatch. -/
theorem Plan.tree_eq (p : Plan T l k ι) (n : ι) (x : I.lab k) :
    p.tree n x = (p.body n x).bind (Sum.elim Tree.ret (p.follow n)) :=
  Proofs.unfold_tree p n x

/-- Renaming does not change the selected bound. The entire tree family
at each index has the same nominal support as the plan. -/
theorem Plan.Supported.tree (hs : p.Supported s) (n : ι) : FunSupports (↑s : Set A) (p.tree n) :=
  Proofs.supports_tree hs n

/-- A countdown covers all smaller slices of any nested family. -/
theorem countdown_covers (d : ℕ → I.lab k → T.Tr (I.lab (.prod l k))) {J : ℕ → PostL T k}
    (mono : ∀ i j, i ≤ j → ∀ x, J i x ⊆ J j x) : (countdown d).Covers J :=
  Proofs.countdown_covers d mono

/-- It suffices to support all individual slices. The loop theorem
only requires support of their unions over smaller indices. -/
theorem post_supported (r : ι → ι → Prop) {K : PostL T l} {J : ι → PostL T k}
    (hK : PostSupp s K) (hJ : ∀ m, PostSupp s (J m)) (n : ι) : PostSupp s (post r K J n) :=
  Proofs.post_supported r hK hJ n

variable (hW : NomSepAlg.W1 A W) (hE : I.mach.Equivariant)
  (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a)
  {K : PostL T l} {J : ι → PostL T k} {c : I.lab k → T.Tr (I.lab (.prod l k))}

include hW hE hI hL in
/-- The same constructed tree bounds every holding of slice `n`, at every
supporting reservation. The total triple quantifies over all allowed ceilings and locksets. -/
theorem Plan.bound (hs : p.Supported s) (hc : FunSupports (↑s : Set A) c)
    (hm : ∀ n, PostSupp s (post p.less K J n)) (cov : p.Covers J) (rd : p.Rounds s c K J) (n : ι)
    (x : I.lab k) (q : LPart A W T.Fml) (h : q ∈ J n x) (D : Finset A)
    (hd : s ⊆ D) (hx : supp x ⊆ D) (hq : supp q.1 ⊆ D) :
    TotalBounds.Bounds K D (Tree.dagger c x) (p.tree n x) q :=
  Proofs.bound hW hE hI hL hs hc hm cov rd n x q h D hd hx hq

include hW hE hI hL in
/-- Hide the initial index. One slice must cover the entire set of input
holdings for the given argument. No index is needed on an empty domain. -/
theorem Plan.uniform (hs : p.Supported s) (hc : FunSupports (↑s : Set A) c)
    (hm : ∀ n, PostSupp s (post p.less K J n)) (cov : p.Covers J) (rd : p.Rounds s c K J)
    (x : I.lab k) (P : Set (LPart A W T.Fml)) (en : P.Nonempty → ∃ n, P ⊆ J n x) :
    TotalBounds.Uniform K (s ∪ supp x) (Tree.dagger c x) P :=
  Proofs.uniform hW hE hI hL hs hc hm cov rd x P en

/-! ## Label terms and the ghost binder -/

variable {Γ : Ctx S} {ξ : Comp Γ} {j : S.LTy} {B : S.Ty}
  {F : LTyR T.parts Γ j} {H : LTyR T.parts Γ l} {V : LTyR T.parts (B :: Γ) k}
  {a : CTm T Γ ξ j (.lab l)} {b : CTm T Γ ξ (.prod l k) (.lab k)}

/-- Supply the bounding trees at the actual weakened body and lower
record of the total loop rule. The ghost names may enlarge the reservation. -/
theorem Plan.rounds_of_lower (γ : I.env Γ) (g : Plan T l k (T.parts.ty B))
    (hr : ∀ (π : FinPerm A) m n, g.less m n → g.less (π • m) (π • n))
    (upper : ∀ n x q, q ∈ V.at (γ, n) x → ∀ D, supp (𝔸 := A) ((γ, n) : I.env (B :: Γ)) ∪ supp x ⊆ D →
      supp q.1 ⊆ D → TotalBounds.Bounds ((LTyR.prod H.wk (V.lower g.less hr)).at (γ, n)) D
        (b.wkG.den (γ, n) x) (g.body n x) q) :
    g.Rounds (supp γ) (b.den γ) (H.at γ) (fun n => V.at (γ, n)) :=
  Proofs.rounds_of_lower γ g hr upper

include hW hE hI hL in
/-- The semantic total bound for the actual fixed label at its existential
entry. Both exit and round witnesses are chosen before the holding. -/
theorem fixLab
    (exit : ∀ γ : I.env Γ, ∃ d : I.lab l → T.Tr (I.lab j), FunSupports (↑(supp (𝔸 := A) γ) : Set A) d ∧
      ∀ x q, q ∈ H.at γ x → ∀ D, supp γ ∪ supp x ⊆ D → supp q.1 ⊆ D →
        TotalBounds.Bounds (F.at γ) D (a.den γ x) (d x) q)
    (body : ∀ γ, ∃ g : Plan T l k (T.parts.ty B), g.Supported (supp γ) ∧
      (∀ n, PostSupp (supp γ) (post g.less (H.at γ) (fun m => V.at (γ, m)) n)) ∧
      g.Covers (fun n => V.at (γ, n)) ∧ g.Rounds (supp γ) (b.den γ) (H.at γ) (fun n => V.at (γ, n)))
    (entry : ∀ γ x, (V.ex.at γ x).Nonempty → ∃ n, V.ex.at γ x ⊆ V.at (γ, n) x) :
    TotalBounds.Lab F (.fix a b) V.ex :=
  Proofs.fixLab hW hE hI hL exit body entry

/-! ## Recovering witnesses from the semantic rule premises -/

open TotalBounds

variable {r : T.parts.ty B → T.parts.ty B → Prop}
  {hr : ∀ (π : FinPerm A) m n, r m n → r (π • m) (π • n)}

/-- For a supported, inhabited entry the upper tree of a uniform bound
needs only the public names and those of the argument. -/
theorem supports_upper {J : PostL T k} (hj : PostSupp s J) {x : I.lab k} (hx : (J x).Nonempty)
    {c b : T.Tr (I.lab l)}
    (hb : ∀ q ∈ J x, ∀ D, s ∪ supp x ⊆ D → supp q.1 ⊆ D → Bounds K D c b q) :
    Supports (↑(s ∪ supp x) : Set A) b :=
  Proofs.supports_upper hj hx hb

/-- Choose one supported family of upper trees from per-argument
uniform bounds. Only the input type needs rigidity. -/
theorem family {J : PostL T k} (he : I.mach.Equivariant) (hk : PostSupp s K) (hj : PostSupp s J)
    {c : I.lab k → T.Tr (I.lab l)} (hc : FunSupports (↑s : Set A) c)
    (rigid : Rigid A (I.lab k))
    (h : ∀ x, Uniform K (s ∪ supp x) (c x) (J x)) :
    ∃ d : I.lab k → T.Tr (I.lab l), FunSupports (↑s : Set A) d ∧
      ∀ x q, q ∈ J x → ∀ D, s ∪ supp x ⊆ D → supp q.1 ⊆ D → Bounds K D (c x) (d x) q :=
  Proofs.family he hk hj hc rigid h

/-- Uniform O1 under initial and feedback coverage. The only tree
premises are the uniform handler and weakened-body triples. -/
theorem fix_covered (hW : NomSepAlg.W1 A W) (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a)
    (rl : Rigid A (I.lab l)) (rk : Rigid A (I.lab k)) (wf : WellFounded r)
    (exit : Lab F a H) (body : Lab (LTyR.prod H.wk (V.lower r hr)) b.wkG V)
    (cover : ∀ γ, ∃ C, Cover V r γ C) :
    Lab F (.fix a b) V.ex :=
  Proofs.fix_covered hW hE hI hL rl rk wf exit body cover

/-- The same construction works for any input set covered by one
usable index, even if the entire hidden entry is too large. -/
theorem fix_on (hW : NomSepAlg.W1 A W) (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a)
    (rl : Rigid A (I.lab l)) (rk : Rigid A (I.lab k)) (wf : WellFounded r)
    (exit : Lab F a H) (body : Lab (LTyR.prod H.wk (V.lower r hr)) b.wkG V)
    {γ : I.env Γ} {C : Set (T.parts.ty B)} (cover : Feedback V r γ C)
    (x : I.lab k) (P : Set (LPart A W T.Fml)) (entry : P.Nonempty → ∃ n ∈ C, P ⊆ V.at (γ, n) x) :
    Uniform (F.at γ) (supp γ ∪ supp x) ((CTm.fix a b).den γ x) P :=
  Proofs.fix_on hW hE hI hL rl rk wf exit body cover x P entry

/-- If the initial index may depend on the holding, the conclusion
is pointwise. The handler and body premises remain uniform. -/
theorem fix_pointwise (hW : NomSepAlg.W1 A W) (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a)
    (rl : Rigid A (I.lab l)) (rk : Rigid A (I.lab k)) (wf : WellFounded r)
    (exit : Lab F a H) (body : Lab (LTyR.prod H.wk (V.lower r hr)) b.wkG V)
    {γ : I.env Γ} {C : Set (T.parts.ty B)} (cover : Feedback V r γ C) (x : I.lab k)
    (entry : ∀ q ∈ V.ex.at γ x, ∃ n ∈ C, q ∈ V.at (γ, n) x) :
    Pointwise (F.at γ) (supp γ ∪ supp x) ((CTm.fix a b).den γ x) (V.ex.at γ x) :=
  Proofs.fix_pointwise hW hE hI hL rl rk wf exit body cover x entry

/-! ## Standard SC heap and locks -/

open Designated.SC.Std

/-- Standard data retain every name at an ordered position. -/
theorem rigid_std_ty (t : SSA.Std.sigD16.Ty) : Rigid A ((model A).ty t) :=
  Proofs.rigid_std_ty t

/-- Every standard label type has rigid arguments. -/
theorem rigid_std_lab (l : SSA.Std.sigD16.LTy) : Rigid A ((model A).lab l) :=
  Proofs.rigid_std_lab l

/-- Standard SC uniform total loop rule. Cover the entry and the lower
unions at known indices. No witness functions or support proofs for
them are additional premises. -/
theorem fix_std {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {j l k : SSA.Std.sigD16.LTy} {B : SSA.Std.sigD16.Ty}
    {F : LTyR (thr A).parts Γ j} {H : LTyR (thr A).parts Γ l} {V : LTyR (thr A).parts (B :: Γ) k}
    {a : CTm (thr A) Γ ξ j (.lab l)} {b : CTm (thr A) Γ ξ (.prod l k) (.lab k)}
    {r : (thr A).parts.ty B → (thr A).parts.ty B → Prop}
    {hr : ∀ (π : FinPerm A) m n, r m n → r (π • m) (π • n)}
    (wf : WellFounded r) (exit : Lab F a H) (body : Lab (LTyR.prod H.wk (V.lower r hr)) b.wkG V)
    (cover : ∀ γ, ∃ C, Cover V r γ C) :
    Lab F (.fix a b) V.ex :=
  fix_covered Heap.w1 SSA.Std.equivariantD16 SSA.Std.noInventD16 SSA.Std.localActD16
    (rigid_std_lab l) (rigid_std_lab k) wf exit body cover

end SSA.Pool.VariantLoop
