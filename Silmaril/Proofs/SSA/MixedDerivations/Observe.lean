module

public import Silmaril.SSA.MixedDerivations.Relation.Defs
public import Silmaril.SSA.MixedSafety.Typed.Thms
public import Silmaril.SSA.MixedSafety.Machine.Thms

public section
namespace Silmaril.Proofs.SSA.MixedDerivations
open Silmaril.SSA.MixedDerivations
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg Silmaril.SSA.MixedSafety
open SSA.Guarded.Ref
open scoped ProdAlg Pointwise

variable {𝔸 F : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F]
  {S : Sig} {I : Interpretation 𝔸 S (State 𝔸 F)} (T : ThrModel I)
  (f : ActSig.Hom 𝔸 (SSA.Ref.actSigOf S I.base) (Atomic.asig 𝔸)) (app : F → Val 𝔸 → T.Fml)

/-- Functional visible families suffice for the typed rule, even
when the assertion frame owns protocol cells. -/
theorem observe (hobs : Observations I) : (relation T f app).Observe := by
  rintro Γ l A Y P R e γ d hf hv hd h ⟨V, p, o⟩ hp D hD hk
  have hfun := hf ⟨_, hp⟩
  have hvisible := hobs _ _ (hv ⟨_, hp⟩) hfun
  have hw : Reads (P.fam γ) (logical p.1) (I.val e γ) := by
    obtain ⟨q, r, hq, _, hj⟩ := hp
    exact ⟨_, _, join_comm hj.1.1, hq.1⟩
  have hsup : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (I.observe Y (P.fam γ)) := by
    intro π hπ
    rw [I.smul_observe, P.fam_smul, smul_eq_of_fixes_supp hπ]
  have hs := Tree.supports_bind (Tree.thrF_supports (Fml := T.Fml) hsup) hd
  have enode : (Tree.thrF (Fml := T.Fml) (I.observe Y (P.fam γ))).bind d =
      SSA.Tree.node (⟨.inl (.inr (.observe Y)), P.fam γ⟩ : (thrSigF 𝔸 T.Fml I.sig).Act) d := by
    change (Tree.thrF (SSA.Tree.node (⟨.inr (.observe Y), P.fam γ⟩ : I.sig.Act) Tree.ret)).bind d = _
    erw [Tree.thrF_node_mk, Tree.bind_node]
    congr 1
    funext b
    erw [Tree.thrF_ret, Tree.ret_bind]
  rw [Set.union_self, enode] at hs
  rw [enode]
  apply (base_iff (E := clauses T f app) (k := .inr (.observe Y)) rfl).mpr
  refine ⟨supports_mono hD hs, hk.2.1, ?_⟩
  intro g m hj
  have hb : read (P.fam γ) (physical F m.1) = some (I.val e γ) :=
    read_some.mpr ⟨hfun, hvisible _ _ _ (reads_frame hw (logical_join hj))⟩
  have he : (machine f).step ⟨.inr (.observe Y), (P.fam γ, V)⟩ m =
      some {Res.mk ∅ ((I.val e γ, V), m)} := by
    unfold machine parts
    rw [ghostMach_restrict]
    erw [ghost_reply I.ty _ _ _ state_w1, reply, Function.comp_apply, hb]
    rfl
  refine ⟨(fun hn => by cases he.symm.trans hn), ?_⟩
  intro B b U n hstep _
  obtain ⟨_, eq, rfl⟩ := (singleton_step he).mp hstep
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  refine ⟨p.1, hj, ?_⟩
  have hsub : D ⊆ D ∪ supp n ∪ supp ((I.val e γ, U), n) :=
    Finset.subset_union_left.trans Finset.subset_union_left
  apply h (I.val e γ) (U, p, o) ⟨hp, (T.val_eq e γ).symm⟩ _ _ (Known.grow hk hsub)
  rw [supp_cons_val]
  exact hD.trans hsub

end Silmaril.Proofs.SSA.MixedDerivations
