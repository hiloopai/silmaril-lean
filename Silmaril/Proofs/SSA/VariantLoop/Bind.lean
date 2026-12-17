module

public import Silmaril.SSA.VariantLoop.Defs
public import Silmaril.SSA.KrishnaswamiBindRuns.Thread.PoolLeRCongRuns.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeRSeq.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidForget.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLeRFrame.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValidSafe.Thms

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

variable (hW : NomSepAlg.W1 A W) (hE : I.mach.Equivariant)
  (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a)
  {s D : Finset A} {M : PostL T k} {K : PostL T l}
  {c b : T.Tr (I.lab k)} {q : LPart A W T.Fml}

include hW hE in
/-- Forget the round proof's extra reservation. In particular it may
have contained the names of an erased variant. -/
theorem forget (hM : PostSupp D M) (hq : supp q.1 ⊆ D)
    (hc : Supports (↑D : Set A) c) (hb : Supports (↑D : Set A) b) {E : Finset A}
    (le : LeRet I.Mt T.sem (D ∪ E) c b q.1) (tot : (scTot T).safe M (D ∪ E) b q) :
    LeRet I.Mt T.sem D c b q.1 ∧ (scTot T).safe M D b q := by
  have hE' := Model.mt_equivariant hE
  have all : Supports (↑D : Set A) (Set.univ : Set (I.lab k × Part A W T.Fml)) :=
    fun _ _ => Set.smul_set_univ
  have v := le.valid.forget_const hW hE' T.sem_smul hc all (supports_emptyParts _)
  have v' := le.valid'.forget_const hW hE' T.sem_smul hb all (supports_emptyParts _)
  exact ⟨LeR.forget hW hE' T.sem_smul v v' le,
    scTot_forget_names hE hW hM hb Finset.subset_union_left hq tot⟩

include hW hE hI hL in
/-- Use one ceiling and lockset to transport the return post through the
order. For the total triple of the composite keep every allowed pair. -/
theorem bind {d e : I.lab k → T.Tr (I.lab l)}
    (hd : FunSupports (↑s : Set A) d) (he : FunSupports (↑s : Set A) e)
    (hM : PostSupp s M) (hs : s ⊆ D) (hq : supp q.1 ⊆ D)
    (le : LeRet I.Mt T.sem D c b q.1) (tot : (scTot T).safe M D b q)
    (hk : ∀ x u D', D ⊆ D' → supp x ⊆ D' → supp u.1 ⊆ D' → u ∈ M x →
      LeRet I.Mt T.sem D' (d x) (e x) u.1 ∧ (scTot T).safe K D' (e x) u) :
    LeRet I.Mt T.sem D (c.bind d) (b.bind e) q.1 ∧ (scTot T).safe K D (b.bind e) q := by
  refine ⟨?_, scTot_seq hE hW he hM hs hq tot (fun x u D' ha hx hu hi => (hk x u D' ha hx hu hi).2)⟩
  obtain ⟨m, O, ha⟩ := SSA.Ref.exists_allows q.2
  have named := SafePT.names hE hW hM hs hq (tot m O ha)
  let Mid (B : Finset A) : Set (I.lab k × Part A W T.Fml) :=
    {y | ∃ O', y ∈ Machine.namesPostT (postPT M q.2 O) O' B}
  have grows : ∀ B B', B ⊆ B' → Mid B ⊆ Mid B' :=
    fun _ _ h _ ⟨O', u, v⟩ => ⟨O', u, v.trans h⟩
  have v : ValidRuns I.Mt T.sem Mid (fun _ => ∅) D b q.1 :=
    Machine.SafeDRev.validRuns grows (fun _ _ _ => Set.Subset.rfl)
      (named.safeD.conseq (fun _ => Set.Subset.rfl) (fun _ _ ⟨_, hi⟩ => hi))
  have v' := le.validRuns hW (Post := Mid) (by
    rintro _ _ ⟨x, u⟩ _ _ hk ⟨O', out, _⟩
    rw [supp_prod] at hk
    exact ⟨O', out, Finset.subset_union_right.trans hk⟩) v
  have kont : ∀ B x p, D ⊆ B → Supports (↑B : Set A) (Tree.ret x : T.Tr (I.lab k)) →
      (x, p) ∈ Mid B → LeRet I.Mt T.sem B (d x) (e x) p := by
    rintro B x p h hx ⟨O', ⟨hi, _⟩, hp⟩
    exact (hk x (p, q.2.set O') B h (SSA.Ref.supp_of_supports_ret hx) hp hi).1
  have hm := Model.mt_persAct hL hW
  have heq := Model.mt_equivariant hE
  have hi := Model.mt_noInvent hI hW
  have upper := LeR.bind_right_runs hW hm heq hi T.sem_smul hd he hs v kont
  have lower := ValidRuns.bind hW hm heq hi T.sem_smul hd hs v'
    (fun B x p h hx hu => (kont B x p h hx hu).valid)
  exact (LeRet.bind_left hW hm heq hi T.sem_smul hd hs le lower upper.valid).trans upper

end SSA.Pool.VariantLoop.Proofs
