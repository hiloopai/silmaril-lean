module

public import Silmaril.SSA.OuterSoundness.Defs
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridgeOrder.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong7.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EqTEqEff.Thms
public import Silmaril.SSA.PoolBisim.Thms

/-!
# When pool equality preserves effects

New T4 result using Neel Krishnaswami's P9b converse at token-free
parts and the unbounded Silmaril P7 theorem. The empty-token test
is also used in `DeterministicRule`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.OuterSoundness.Proofs

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

variable {Γ : Ctx S} {l k : S.LTy} {L : LTyR T.parts Γ l}
  (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 𝔸 W)
  (hl : ∀ a, I.mach.LocalAct a) (hp : ∀ p : Part 𝔸 W T.Fml, LocksPrecise T.sem p)

private theorem compareAt {γ : I.env Γ} {D : Finset 𝔸} {a b : T.Tr (I.lab l)}
    (ha : Supports (↑D : Set 𝔸) a) (hb : Supports (↑D : Set 𝔸) b)
    (ea : ∃ c : I.T (I.lab l), a = Tree.thrF c) (eb : ∃ d : I.T (I.lab l), b = Tree.thrF d)
    {U : Set (LPart 𝔸 W T.Fml)} (empty : AdmitsEmptyTokens T U)
    (eq : ∀ q ∈ U, supp q.1 ⊆ D → RelAt (EqSem.pool T he hi hw hl) L γ D a b q)
    {q : LPart 𝔸 W T.Fml} (hq : q ∈ U) (hd : supp q.1 ⊆ D) :
    RelAt (EqSem.ofTEq T he hi hw hp) L γ D a b q := by
  obtain ⟨c, rfl⟩ := ea
  obtain ⟨d, rfl⟩ := eb
  have sc := Tree.supports_of_thrF ha
  have sd := Tree.supports_of_thrF hb
  have hh := Machine.supp_fst_sub hd
  obtain ⟨o, ho⟩ := empty q hq
  have hd' : supp ((q.1.1, emp) : Part 𝔸 W T.Fml) ⊆ D := by
    rw [supp_prod, supp_emp, Finset.union_empty]
    exact hh
  have et := Model.mt_equivariant (I := I) he
  have it := Model.mt_noInvent (I := I) hi hw
  have agree := Pool.Equiv.agreeNom hw et it T.sem_smul sc sd hh (eq _ ho hd').2.2
  -- Recover the post and safety at the original tokens, not the test tokens.
  have orig := eq q hq hd
  exact ⟨monotone_namesPost _, monotone_const,
    Machine.TEq.thrF et it hw hd sc sd orig.1 orig.2.1 agree⟩

private theorem toPool {γ : I.env Γ} {D : Finset 𝔸} {a b : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (eq : RelAt (EqSem.ofTEq T he hi hw hp) L γ D a b q) :
    RelAt (EqSem.pool T he hi hw hl) L γ D a b q := by
  have ht := eq.2.2
  exact ⟨ht.unfold.safe, ht.symm.unfold.safe, ht.equivS hw (Model.mt_persAct hl hw)
    (Model.mt_equivariant he) (Model.mt_noInvent hi hw) T.sem_smul⟩

theorem region_iff {a b : CTm T Γ l .reg} {P : CAssn T Γ}
    (ha : DeterministicRule.Sequential a) (hb : DeterministicRule.Sequential b)
    (empty : ∀ γ, AdmitsEmptyTokens T (P.sat γ)) :
    CEqReg (EqSem.pool T he hi hw hl) L a b P ↔ CEqReg (EqSem.ofTEq T he hi hw hp) L a b P := by
  constructor
  · intro eq γ q hq D hD hd
    exact compareAt he hi hw hl hp (supports_mono hD (a.supports_den γ))
      (supports_mono hD (b.supports_den γ)) (ha γ) (hb γ) (empty γ)
      (fun q' hq' hd' => eq γ q' hq' D hD hd') hq hd
  · exact fun eq γ q hq D hD hd => toPool he hi hw hl hp (eq γ q hq D hD hd)

theorem label_iff {a b : CTm T Γ l (.lab k)} {P : LTyR T.parts Γ k}
    (ha : SequentialLabel a) (hb : SequentialLabel b)
    (empty : ∀ γ e, AdmitsEmptyTokens T (P.at γ e)) :
    CEqLab (EqSem.pool T he hi hw hl) L a b P ↔ CEqLab (EqSem.ofTEq T he hi hw hp) L a b P := by
  constructor
  · intro eq γ e q hq D hD hd
    exact compareAt he hi hw hl hp (supports_mono hD ((a.funSupports_den γ).apply e))
      (supports_mono hD ((b.funSupports_den γ).apply e)) (ha γ e) (hb γ e) (empty γ e)
      (fun q' hq' hd' => eq γ e q' hq' D hD hd') hq hd
  · exact fun eq γ e q hq D hD hd => toPool he hi hw hl hp (eq γ e q hq D hD hd)

end SSA.OuterSoundness.Proofs
