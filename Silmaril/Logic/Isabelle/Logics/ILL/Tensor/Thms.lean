module

public import Silmaril.Logic.Isabelle.Logics.ILL.Tensor.Defs
import Silmaril.Proofs.Logic.Isabelle.Logics.ILL.Tensor.Proofs
import Silmaril.Proofs.Logic.Isabelle.Logics.ILL.Tensor.Tally

/-! # Exact tensor-fragment comparison with native separation entailment -/

public section

namespace Silmaril.Logic.Isabelle.Logics.ILL.Restricted

variable {g : Context} {p : Formula}

/-- Permutation is provable in the directed context calculus for arbitrary formulas. -/
theorem perm_context {f : Context} (h : f.Perm g) : restricted.derives [] (.ctx f g) :=
  Proofs.Logic.Isabelle.Logics.ILL.Tensor.perm_context h

variable (hg : ∀ a ∈ g, Tensor a) (hp : Tensor p)

include hg hp

theorem of_perm (h : (g.flatMap factors).Perm (factors p)) : restricted.derives [] (.seq g p) :=
  Proofs.Logic.Isabelle.Logics.ILL.Tensor.of_perm hg hp h

/-- An atom with unequal counts supplies a concrete countermodel. -/
theorem tally_iff (a : Formula) :
    sat (tally a) (.seq g p) ↔ (g.flatMap factors).count a = (factors p).count a :=
  Proofs.Logic.Isabelle.Logics.ILL.Tensor.tally_iff a hg hp

theorem perm_of_valid (h : ∀ m, sat m (.seq g p)) : (g.flatMap factors).Perm (factors p) :=
  List.perm_iff_count.mpr fun a => (tally_iff hg hp a).mp (h (tally a))

/-- The restriction is on the end sequent. Intermediate rules may use cut,
promotion and the other connectives. -/
theorem tensor_iff_valid : restricted.derives [] (.seq g p) ↔ ∀ m, sat m (.seq g p) :=
  ⟨fun d m => Consequence.DerivationSystem.derives_soundFor locallySound _ _ d m
      (fun _ h => (List.not_mem_nil h).elim),
    fun h => of_perm hg hp (perm_of_valid hg hp h)⟩

theorem tensor_iff_perm : restricted.derives [] (.seq g p) ↔ (g.flatMap factors).Perm (factors p) :=
  ⟨fun d => perm_of_valid hg hp ((tensor_iff_valid hg hp).mp d), of_perm hg hp⟩

theorem pure_iff_perm :
    (logic.{0} axioms).Derives Ground.signature ∅ (sentence (.seq g p)) ↔
      (g.flatMap factors).Perm (factors p) :=
  (Ground.derives_empty_iff restricted code _).symm.trans (tensor_iff_perm hg hp)

theorem pure_iff_separation :
    (logic.{0} axioms).Derives Ground.signature ∅ (sentence (.seq g p)) ↔
      ∀ m : Model, (Separation.baseInstitution.obj signature).Sat m
        ⟨antecedent g, assertion p⟩ :=
  ((Ground.derives_empty_iff restricted code _).symm.trans (tensor_iff_valid hg hp)).trans
    (forall_congr' fun m => (sat_iff m _).trans List.forall_mem_singleton)

end Silmaril.Logic.Isabelle.Logics.ILL.Restricted
