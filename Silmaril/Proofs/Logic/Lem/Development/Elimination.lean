module

public import Silmaril.Logic.Lem.Development.Elimination.Defs
public import Silmaril.Logic.Lem.Development.Source.Thms
public import Silmaril.Logic.Lem.Development.Primitives.Reinterpret

public section

namespace Silmaril.Logic.Lem.Development.Proofs

open Core
open Elaboration (World Extension)

variable {u v : World} (P : InstallPolicy) (e : Extension u v) (C : Contract u.frag)
  (h : installs e = false)

theorem eliminate_iff (N : (Signature.mk v (follow P e C)).Model) (p : Sentence v.frag) :
    (eliminate e h p).holds ((inclusion P e C).reduct N).val ↔ p.holds N.val := by
  induction e with
  | id | note | replace => rfl
  | install => cases h
  | add w k s t _ =>
    exact (Directives.Inline.holds_eliminate (Elaboration.define t) _ p).trans
      (iff_of_eq (congrArg p.holds ((define_iff _ C _).mp N.property).2.symm))
  | comp a b ia ib =>
    obtain ⟨ha, hb⟩ := Bool.or_eq_false_iff.mp h
    exact (ia C ha ((inclusion P b _).reduct N) _).trans (ib _ hb N p)

variable {t : Surface.Target} {fs : List Surface.File} {reg : Elaboration.Registry}
  {a : Elaboration.Build t reg u fs} {k : Elaboration.Key}

theorem native_valid (n : Shallow.NamedClaim a k) (C : Contract u.frag)
    (ok : installs a.files.extension = false) (mem : runtime u ∈ C.admitted)
    (cover : ∀ M ∈ C.admitted,
      CoversInstances (eliminate a.files.extension ok (assertion n.claim)) (runtime u) M) :
    n.Holds → (plain.room (linked a pinned C)).Entails ∅ (assertion n.claim) := by
  let e := a.files.extension
  have valid : runtime a.world ∈ (follow pinned e C).admitted := (runtime_admitted e C).mpr mem
  let N : (linked a pinned C).Model := ⟨_, valid⟩
  have eq : ((inclusion pinned e C).reduct N).val = runtime u := by
    change (runtime a.world).reduct (inclusion pinned e C).hom = _
    rw [inclusion_hom, runtime_reduct]
  intro hn
  have hp := (eliminate_iff pinned e C ok N _).mpr ((assertion_iff n.claim _).mpr hn)
  rw [eq] at hp
  intro K _
  let M := (inclusion pinned e C).reduct K
  exact (eliminate_iff pinned e C ok K _).mp ((cover M.val M.property).holds hp)

end Silmaril.Logic.Lem.Development.Proofs
