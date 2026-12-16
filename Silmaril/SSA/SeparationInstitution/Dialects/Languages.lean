module

public import Silmaril.SSA.SeparationInstitution.Dialects.Thms

/-!
# From Krishnaswami’s concurrent typings to whole-cell dialect contracts

The program can be a concurrent term, a λ_lab label or region, or an
SSA region lowered through the compiler links. Total progress refers
only to the original source pool.
-/

public section

namespace Silmaril.SSA.SeparationInstitution.Dialects

open _root_.SSA _root_.SSA.Ref
open MemoryDialects MemoryDialects.Typed
open scoped ProdAlg

local instance ownedSepAlg : SepAlg (Concurrent.Owned T) := NomSepAlg.toSepAlg (𝔸 := Nat)

variable {Γ K : Ctx Std.sig} {l k : Std.sig.LTy} {L : LTyR T.parts Γ l}
  {P : CAssn T Γ} {B : LTyR T.parts Γ k} {N : Type}
  {b : Base} {p : Option RacePolicy} {μ : Mode}

/-- Standard effect predicates and both effect-transfer rules, using the
source's equality at a type. For equations this concludes safety. -/
theorem standard_valid {j : CJudg T (Std.eff Nat)}
    (d : CDer (Std.specs Nat) (Std.eff Nat) (Std.ax Nat) j) :
    Concurrent.Valid (EffSem.std Std.equivariant Std.noInvent SSA.Heap.w1 Std.localAct) j :=
  (Concurrent.valid_iff ..).mpr (d.valid_std Std.equivariant Std.noInvent SSA.Heap.w1 Std.w2
    Std.localAct Std.specs_valid (Std.teqEq Nat) Std.sat_teqEq_inner Std.keepsEff_teqEq)

theorem region {r : CTm T Γ l .reg} (hr : Concurrent.Region μ L r P) :
    Contract b p regionPool r (fun γ => entry (P.sat γ)) (post L) := by
  cases μ
  · exact contract_iff.mpr fun _ _ h => Typed.valid_region (Concurrent.region_part.mp hr) h
  · exact contract_iff.mpr fun _ _ h => Typed.valid_region (Concurrent.region_tot.mp hr).forget h

theorem label {t : CTm T Γ l (.lab k)} (ht : Concurrent.Label μ L t B) :
    Contract b p labelPool t (fun i => entry (B.at i.1 i.2)) (fun i => post L i.1) := by
  cases μ
  · exact contract_iff.mpr fun _ _ h => Typed.valid_label (Concurrent.label_part.mp ht) h
  · exact contract_iff.mpr fun _ _ h => Typed.valid_label (Concurrent.label_tot.mp ht).forget h

theorem compiled_region (f : N → CTm T Γ l .reg) (r : N)
    (hr : (Native.room (Concurrent.regions (.safety μ)) (Native.codeLink f)).Entails ∅
      (Native.contract P.sat r L.at)) :
    Contract b p (regionPool ∘ f) r (fun γ => entry (P.sat γ)) (post L) :=
  (contract_comp f r).mpr (region ((Native.implemented_iff ..).mp hr))

theorem compiled_label (f : N → CTm T Γ l (.lab k)) (t : N)
    (ht : (Native.room (Concurrent.labels (.safety μ)) (Native.codeLink f)).Entails ∅
      (Native.contract (fun g => B.at g.1 g.2) t (fun g => L.at g.1))) :
    Contract b p (labelPool ∘ f) t (fun i => entry (B.at i.1 i.2)) (fun i => post L i.1) :=
  (contract_comp f t).mpr (label ((Native.implemented_iff ..).mp ht))

theorem ordinary {F : Ord.Iface Std.sig Γ K} {keep : Ord.Lab F.N → Prop}
    {par : F.KLab keep → Option (F.KLab keep)}
    (d : F.Der keep par Γ F.inpName K F.exitName none) (g : Ord.Prog F)
    {M : LTyR T.parts Γ (lty K)}
    (hg : (Native.room (Concurrent.regions (.safety μ)) (Concurrent.ordinary T d)).Entails ∅
      (Native.contract P.sat g M.at)) :
    Contract b p (fun t => regionPool ((d.reg t).tr.emb T)) g (fun γ => entry (P.sat γ)) (post M) :=
  (contract_comp (fun t => (d.reg t).tr.emb T) g).mpr (region ((Concurrent.ordinary_iff d g μ M P).mp hg))

/-- With an obligation-free exit, recover the precise final post and
the source's separate progress assertion. Dialect observations are finite. -/
theorem total {A : Std.sig.Ty} {Q : CAssn T [A]} {φ : Fx} {U : CAssn T []}
    {r : CTm T [] (.arr A) .reg}
    (hr : Concurrent.Region .tot (.arr A ((obsA T [A] ⊤ ∅).star Q) φ) r U) :
    Contract b p regionPool r (fun γ => entry (U.sat γ)) (fun _ => Machine.plus (exitPostT Q)) ∧
      ∀ h ∈ entry (U.sat PUnit.unit), ∀ g w, SepAlg.Join h g w →
        ¬ I.M.PoolDiverges (regionPool r PUnit.unit) w ∧ ¬ I.M.PoolDeadlocks (regionPool r PUnit.unit) w :=
  ⟨contract_iff.mpr fun _ _ hh => (Typed.valid_total (Concurrent.region_tot.mp hr) hh).1,
    fun _ hh => (Typed.valid_total (Concurrent.region_tot.mp hr) hh).2⟩

end Silmaril.SSA.SeparationInstitution.Dialects
