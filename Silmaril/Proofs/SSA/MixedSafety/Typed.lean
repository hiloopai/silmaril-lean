module

public import Silmaril.SSA.MixedSafety.Typed.Defs
public import Silmaril.SSA.MixedSafety.Family.Thms
public import Silmaril.SSA.MixedSafety.Reply.Thms

public section
namespace Silmaril.Proofs.SSA.MixedSafety

open Silmaril.SSA.MixedSafety
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg SSA.Ref
open scoped ProdAlg

variable {𝔸 W M : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [NomSepAlg 𝔸 M]
  {S : Sig} {I : ModelD16 𝔸 S W} (T : ThrModelD16 I)

/-- The concrete representatives of an outcome with no private name. -/
theorem singleton_step {A : ActSig.{0}} [∀ k, Nominal 𝔸 (A.Ret k)] {N : Machine 𝔸 A M}
    {a : A.Act} {x y : A.Ret a.kind} {m n : M} {B : Finset 𝔸}
    (hs : N.step a m = some {Res.mk ∅ (x, m)}) :
    N.ActStep a m B y n ↔ B = ∅ ∧ y = x ∧ n = m := by
  constructor
  · rintro ⟨_, h, hb, hB, _⟩
    cases Option.some.inj (hs.symm.trans h)
    obtain ⟨e, hB⟩ := res_eq_empty (Set.mem_singleton_iff.mp hb) hB
    exact ⟨hB, Prod.mk.inj e⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨_, hs, rfl, Finset.empty_subset _, Finset.disjoint_empty_left _⟩

/-- The calculus denotation uses one ghost action, with exactly this continuation. -/
theorem observe_node {A : S.Ty} {l : S.LTy} (P : Fam 𝔸 (I.ty A) W) (d : I.ty A → T.Tr (I.lab l)) :
    (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.observe A P)).bind d =
      SSA.Tree.node (⟨.inl (.inr (.observe A)), P⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) d := by
  change (Tree.thrF (SSA.Tree.node (⟨.inr (.observe A), P⟩ : I.sig.Act) Tree.ret)).bind d = _
  erw [Tree.thrF_node_mk, Tree.bind_node]
  congr 1
  funext b
  erw [Tree.thrF_ret, Tree.ret_bind]

variable {N : Machine 𝔸 (I.sig.withView 𝔸) M} {sem : RSem 𝔸 M T.Fml}
  {E : XFam 𝔸 I.sig M T.Fml} {erase see : M → W} {cur : RA.View 𝔸 → M → Prop}

/-- Direct typed observation proof. The machine may see less than the
logic if it still sees every admissible witness. No SC simulation,
assumption on other actions, or restriction on the continuation is used. -/
theorem observeWhen {ok : ∀ A, Fam 𝔸 (I.ty A) W → Prop}
    (hJoin : ∀ m g z, Join m g z → Join (erase m) (erase g) (erase z))
    (hClauses : ∀ A, E (.inr (.observe A)) = none)
    (hRead : ∀ A P, ok A P → ∀ m b, Reads P (erase m) b → Reads P (see m) b)
    (hStep : ∀ A (P : Fam 𝔸 (I.ty A) W) V m,
      N.step ⟨.inr (.observe A), (P, V)⟩ m =
        (read P (see m)).map fun b => {Res.mk ∅ ((b, V), m)}) :
    ObserveWhen (partRel T N sem E erase cur) ok := by
  intro Γ l Post A P F e γ d hok hf hd hk ρ hρ D hD hK
  have hfun := hf ⟨_, hρ⟩
  have hp : Reads (P.fam γ) (erase ρ.2.1.1) (I.val e γ) := by
    obtain ⟨p, f, hp, _, hj⟩ := hρ
    exact ⟨f.1.1, p.1.1, join_comm hj.1.1, hp.1⟩
  have ht := Tree.supports_bind (Tree.thrF_supports (Fml := T.Fml) (supports_observeD16 P γ)) hd
  rw [Set.union_self, observe_node] at ht
  rw [observe_node]
  apply (base_iff (hClauses A)).mpr
  refine ⟨supports_mono hD ht, hK.2.1, ?_⟩
  intro g m hj
  have hb := read_some.mpr ⟨hfun, hRead A _ (hok ⟨_, hρ⟩) m _ (reads_frame hp (hJoin _ _ _ hj))⟩
  have he := hStep A (P.fam γ) ρ.1 m
  rw [hb] at he
  refine ⟨(fun hn => by cases he.symm.trans hn), ?_⟩
  intro B b V' m' hs _
  obtain ⟨_, eq, rfl⟩ := (singleton_step he).mp hs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  refine ⟨ρ.2.1.1, hj, ?_⟩
  apply hk (I.val e γ) ρ ⟨hρ, (T.val_eq e γ).symm⟩
  · rw [supp_cons_valD16]
    exact (hD.trans Finset.subset_union_left).trans Finset.subset_union_left
  · exact ⟨hK.1, (hK.2.1.trans Finset.subset_union_left).trans Finset.subset_union_left,
      (hK.2.2.trans Finset.subset_union_left).trans Finset.subset_union_left⟩

end Silmaril.Proofs.SSA.MixedSafety
