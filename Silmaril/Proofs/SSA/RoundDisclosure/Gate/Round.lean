module

public import Silmaril.SSA.RoundDisclosure.Gate.Defs
import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDLaws.Thms
import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValidSafe.Thms
import Silmaril.Proofs.SSA.RoundDisclosure.Gate.Names
import Silmaril.Proofs.SSA.RoundDisclosure.Gate.Parts

namespace SSA.Pool.RoundDisclosure.Gate.Proofs
open _root_.SSA Nom SepAlg Pool RoundNames RoundNames.Receipt
open scoped Pointwise ProdAlg

local instance : SepAlg (Resource Nat) := NomSepAlg.toSepAlg Nat

variable {X : Type} [Nominal Nat X]

private theorem invariant : Supports (↑parameters : Set Nat) (inv X) := by
  apply supports_set
  intro π fix v hv
  change π • v.2 = holder
  rw [show v.2 = holder from hv, supports_iff_supp.mpr holder_names π fix]

private theorem cycle_names : FunSupports (↑parameters : Set Nat) (cycle (X := X)) := by
  intro π fix x
  simp only [cycle, releaseN, acquireN, Tree.smul_node, Tree.smul_ret]
  change (releaseN (π 3) (acquireN (π 3) (Tree.ret (.inr (π • x)))) : Code Nat (PUnit ⊕ X)) = _
  rw [fix 3 (by simp [parameters])]

public theorem projected (x : Val Nat) : mapped cycle erase x = cycle PUnit.unit := by
  simp only [mapped, cycle, releaseN, acquireN, Tree.bind_node, Tree.ret_bind, Sum.elim_inr, erase]

private def post (X : Type) (D : Finset Nat) :=
  sumPost (Machine.namesPost (Set.univ : Set (PUnit × Resource Nat)) D) (Machine.namesPost (inv X) D)

omit [Nominal Nat X] in
private theorem grows {D D' : Finset Nat} (le : D ⊆ D') : post X D ⊆ post X D' := by
  rintro ⟨(_ | _), _⟩ h <;> exact ⟨h.1, h.2.trans le⟩

private theorem valid {D : Finset Nat} {x : X} {p : Resource Nat}
    (bound : parameters ⊆ D) (hx : Supports (↑D : Set Nat) (Tree.ret x : Code Nat X))
    (hp : (x, p) ∈ Machine.namesPost (inv X) D) :
    ValidRuns (machine Nat) Std.Fml.sem (post X) (fun _ => ∅) D (cycle x) p := by
  have eq : p = holder := hp.1
  subst p
  have state := Tree.supports_ret_iff.mp hx
  have ret : Supports (↑D : Set Nat) (Tree.ret (.inr x) : Code Nat (PUnit ⊕ X)) := by
    intro π fix
    rw [Tree.smul_ret]
    exact congrArg (fun z => Tree.ret (Sum.inr z)) (state π fix)
  have acq : Supports (↑D : Set Nat) (acquireN 3 (Tree.ret (.inr x)) : Code Nat (PUnit ⊕ X)) := by
    intro π fix
    rw [Tree.smul_node]
    change acquireN (π 3) (π • (Tree.ret (.inr x) : Code Nat (PUnit ⊕ X))) = _
    rw [fix 3 (bound (by decide)), ret π fix]
  have rel : Supports (↑D : Set Nat) (cycle x) := fun π fix => by
    rw [cycle_names π (fun a ha => fix a (bound ha)), state π fix]
  apply Machine.SafeDRev.validRuns (fun _ _ le => grows le) (fun _ _ _ => subset_rfl)
  refine Machine.safeD_releaseRev (cl := halfCell true guard) rel rfl (Std.precise guard)
    combine (show handle ∈ Std.Fml.sem guard from rfl) (join_emp _) ?_
  intro r j
  have hr : r = share false := join_func j (join_comm (join_emp _))
  subst r
  refine Machine.safeD_acquireRev (cl := halfCell false guard) acq rfl (join_comm (join_emp _)) ?_
  intro h hh p₁ p' held add
  change h = handle at hh
  subst h
  have back : p₁ = share true := join_func held (join_comm (join_emp _))
  subst p₁
  rw [join_func add (join_comm combine)]
  exact Machine.safeD_retRev (ret.mono (Finset.coe_subset.mpr Finset.subset_union_left))
    ⟨rfl, hp.2.trans Finset.subset_union_left⟩

public theorem square : Square parameters Set.univ (inv (Val Nat)) (inv PUnit) cycle cycle erase := by
  refine ⟨supports_set (fun _ _ _ _ => Set.mem_univ _), invariant, invariant, cycle_names, cycle_names,
    fun _ _ _ => rfl, fun _ _ h _ => h, fun _ _ _ => valid, fun _ _ _ => valid, ?_⟩
  intro D x p sub _ hp
  rw [projected]
  have hz : Supports (↑D : Set Nat) (Tree.ret PUnit.unit : Code Nat PUnit) := fun π _ => Tree.smul_ret π _
  have v := valid (p := p) sub hz ⟨hp.1, hp.2⟩
  exact ⟨v, v, EquivR.refl (v.conseq (fun _ => Set.subset_univ _) (fun _ => subset_rfl))⟩

end SSA.Pool.RoundDisclosure.Gate.Proofs
