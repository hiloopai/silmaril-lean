module

public import Silmaril.SSA.MixedDerivations.Allocation.Defs
public import Silmaril.SSA.MixedDerivations.Instruction.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Rules.Thms

public section
namespace Silmaril.Proofs.SSA.MixedDerivations
open Silmaril.SSA.MixedDerivations
namespace Allocation
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg Silmaril.SSA.MixedSafety
open Silmaril.SSA.MixedDerivations.Allocation
open SSA.Guarded.Ref
open scoped ProdAlg

/-- Instantiate the isolated test by the released atomic allocation
rule. No cell needs to be in the allocating thread's initial part. -/
theorem alloc_fits : Fits threads actions app allocSpec False := by
  intro a b D V p ha _ hk hp
  apply (instruction_iff threads actions app replies injective _ a _ D V p).mpr
  have hp' : p ∈ meaning threads.sem (app () a) V :=
    ⟨Prod.ext hp.1 hp.2.1, hk.1⟩
  have hprec : ∀ y, RPrecise (meaning threads.sem) (app () y) :=
    fun _ => precise fun _ _ _ e₁ e₂ _ _ => e₁.trans e₂.symm
  have h := Atomic.Protocols.ATriple.allocAt meaning_mono hprec ha D V p
    (Finset.Subset.refl _) hk.2.1 hp'
  refine h.conseq ?_ fun _ => subset_rfl
  rintro _ ⟨l, U, q⟩ ⟨c, hc, _, ht, he⟩
  change q = Atomic.acell (𝔸 := ℕ) threads.Fml l c at he
  subst q
  exact ⟨⟨∅, ⟨⟨c, hc, rfl⟩, False.elim⟩, rfl, rfl⟩, cur_emp U,
    (seen_single (𝔸 := ℕ) l c).mpr ht⟩

theorem specs_fit : ∀ k, Fits threads actions app (specs.sp k) (specs.fresh k) := by
  have h : ∀ k, Fits threads actions app (unspecified k) False :=
    fun _ _ _ _ _ _ _ _ _ hp => hp.1.elim
  rintro (k | k)
  · exact h _
  · cases k <;> first | exact alloc_fits | exact h _

end Allocation

end Silmaril.Proofs.SSA.MixedDerivations
