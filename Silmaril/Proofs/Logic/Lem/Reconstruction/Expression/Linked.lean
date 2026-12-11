module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Thms
public import Silmaril.Logic.Lem.Reconstruction.Meaning.Thms

public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Proofs
open Core Elaboration

private theorem library {w : World} {D : TypeModel} (eq : w.types = D) (on : w.rules.isSome) :
    letI := D
    (w.runtimeAt eq).reduct w.data = Data.model ∧ (w.runtimeAt eq).reduct w.lists = Lists.model := by
  cases eq
  exact ⟨w.dataLaw on, w.listsLaw on⟩

theorem ordinary_denotation {t reg w fs key ns spec rhs path} (a : Build t reg w fs)
    (on : w.rules.isSome) (defined : Defines a.world key ns spec rhs)
    (pub : (publicNames a.exports).Resolves path key) :
    letI := w.types
    let M := a.world.runtimeAt a.files.extension.types_eq
    ∃ (sig : Elaboration.Signature) (v : Shallow.Value a path sig.scheme)
        (u : Derivation a.world ns sig.params [] Fin.elim0 rhs.val sig.result),
      Shallow.value? a path sig.scheme = some v ∧ v.key = key ∧ u.Valid ∧
      ∀ δ (m : Handler (Installed a.world ns sig.params) (Site.Value δ)),
        Realizes M δ Installed.code Installed.matches m →
        v.apply δ = u.denote M δ m (fun i => i.elim0) := by
  let _ := w.types
  obtain ⟨sig, v, body, hv, hk, hl, he⟩ := ordinary_value a defined pub
  obtain ⟨u, hu, hbody⟩ := lowers_iff.mp hl
  have eq := Term.erase_injective hbody
  obtain ⟨data, lists⟩ := library a.files.extension.types_eq (a.files.extension.rules_eq.symm ▸ on)
  refine ⟨sig, v, u, hv, hk, hu, ?_⟩
  intro δ m hm
  rw [he, ← eq]
  exact congrFun (u.eval_emit data lists hm hu) _

end Silmaril.Logic.Lem.Reconstruction.Expression.Proofs
