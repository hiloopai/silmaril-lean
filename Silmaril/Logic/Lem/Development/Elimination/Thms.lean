module

public import Silmaril.Logic.Lem.Development.Elimination.Defs
public import Silmaril.Logic.Lem.Development.Coverage.Thms
public import Silmaril.Logic.Lem.Development.Primitives.Reinterpret
import Silmaril.Proofs.Logic.Lem.Development.Elimination

/-! # Reducing consequences of checked definitions to consequences on imports -/

@[expose] public section

namespace Silmaril.Logic.Lem.Development

open Core
open Elaboration (World Extension)

variable {u v : World} (P : InstallPolicy) (e : Extension u v) (C : Contract u.frag)
  (h : installs e = false)

/-- A single primitive installation is crossed exactly for sentences
in the syntactic image of the old fragment. -/
theorem eliminate?_install {w : World} (batch : Elaboration.Primitives w) (enabled : w.rules.isSome)
    (p : Sentence (w.install batch).frag) (r : Sentence w.frag) :
    eliminate? (.install w batch enabled) p = some r ↔ r.map Hom.left = p :=
  Proofs.eliminate?_install batch enabled p r

theorem eliminate?_eq (p : Sentence v.frag) :
    eliminate? e p = some (eliminate e h p) :=
  Proofs.eliminate?_eq e h p

/-- One successful projection works for every admitted implementation. -/
theorem eliminate?_iff (N : (Signature.mk v (follow P e C)).Model)
    {p : Sentence v.frag} {r : Sentence u.frag} (ok : eliminate? e p = some r) :
    r.holds ((inclusion P e C).reduct N).val ↔ p.holds N.val :=
  Proofs.eliminate?_iff P e C N ok

/-- Every premise must project, and the resulting set must be exactly
`rs`. Through a partial installation use only reachable imports. -/
theorem entails_eliminate? {ps : Set (Sentence v.frag)} {rs : Set (Sentence u.frag)}
    {p : Sentence v.frag} {r : Sentence u.frag}
    (premises : eliminate? e '' ps = some '' rs) (ok : eliminate? e p = some r) :
    (plain.room ⟨v, follow P e C⟩).Entails ps p ↔
      (plain.room ⟨u, reachable P e C⟩).Entails rs r :=
  Proofs.entails_eliminate? P e C premises ok

theorem valid_iff_eliminate? {p : Sentence v.frag} {r : Sentence u.frag}
    (ok : eliminate? e p = some r) :
    (plain.room ⟨v, follow P e C⟩).Entails ∅ p ↔ (plain.room ⟨u, reachable P e C⟩).Entails ∅ r :=
  entails_eliminate? P e C ((Set.image_empty _).trans (Set.image_empty _).symm) ok

theorem eliminate_iff (N : (Signature.mk v (follow P e C)).Model) (p : Sentence v.frag) :
    (eliminate e h p).holds ((inclusion P e C).reduct N).val ↔ p.holds N.val :=
  eliminate?_iff P e C N (eliminate?_eq e h p)

/-- A corridor in the reverse direction of the declaration embedding.
The inverse on models chooses the unique admitted expansion. The
sentence map is executable and independent of this choice. -/
noncomputable def elimination :
    Institution.Corridor (plain.room ⟨v, follow P e C⟩) (plain.room ⟨u, C⟩) :=
  let f := Equiv.ofBijective (inclusion P e C).reduct (no_install_bijective P e C h)
  ⟨eliminate e h, Silmaril.Inst.Disc.functor f.symm,
   fun (M : (Signature.mk u C).Model) (p : Sentence v.frag) => by
    have eq := eliminate_iff P e C h (f.symm M) p
    change (eliminate e h p).holds (f (f.symm M)).val ↔ _ at eq
    rwa [f.apply_symm_apply] at eq⟩

theorem elimination_expansive : (elimination P e C h).ModelExpansive :=
  (Equiv.ofBijective (inclusion P e C).reduct (no_install_bijective P e C h)).symm.surjective

theorem entails_eliminate (ps : Set (Sentence v.frag)) (q : Sentence v.frag) :
    (plain.room ⟨v, follow P e C⟩).Entails ps q ↔
      (plain.room ⟨u, C⟩).Entails (eliminate e h '' ps) (eliminate e h q) :=
  (elimination P e C h).entails_map_iff (elimination_expansive P e C h) ps q

/-- One reference import must work for all premises of each candidate.
Only primitive instances remaining after substitution need comparison. -/
theorem entails_of_imports (B : Contract u.frag) (ps : Set (Sentence v.frag)) (q : Sentence v.frag)
    (cover : ∀ N ∈ B.admitted, ∃ M ∈ C.admitted,
      (∀ p ∈ ps, CoversInstances (eliminate e h p) N M) ∧ CoversInstances (eliminate e h q) M N)
    (proof : (plain.room ⟨v, follow P e C⟩).Entails ps q) :
    (plain.room ⟨v, follow P e B⟩).Entails ps q :=
  (entails_eliminate P e B h ps q).mpr (entails_of_represented u C B _ _
    (fun N hn => (cover N hn).imp fun _ hm => ⟨hm.1, Set.forall_mem_image.mpr hm.2.1, hm.2.2⟩)
    ((entails_eliminate P e C h ps q).mp proof))

variable {t : Surface.Target} {fs : List Surface.File} {reg : Elaboration.Registry}
  {a : Elaboration.Build t reg u fs} {k : Elaboration.Key}

theorem eliminate?_append {gs : List Surface.File} (a : Elaboration.Build t reg u fs)
    (b : Elaboration.Build t a.exports a.world gs) (p : Sentence b.world.frag) :
    eliminate? (a.append b).files.extension p =
      (eliminate? b.files.extension p).bind (eliminate? a.files.extension) :=
  Proofs.eliminate?_append a.files b.files p

/-- The exact residual of this named assertion at the original runtime. -/
theorem native_eliminate? (n : Shallow.NamedClaim a k) {r : Sentence u.frag}
    (ok : eliminate? a.files.extension (assertion n.claim) = some r) :
    n.Holds ↔ r.holds (runtime u) :=
  Proofs.native_eliminate? n ok

/-- Compare only the import instances in the residual. No further
comparison at the installed symbols is needed. -/
theorem valid_of_eliminate? (n : Shallow.NamedClaim a k) {r : Sentence u.frag}
    (ok : eliminate? a.files.extension (assertion n.claim) = some r)
    (cover : ∀ M ∈ (reachable P a.files.extension C).admitted, CoversInstances r (runtime u) M)
    (proof : n.Holds) : (plain.room (linked a P C)).Entails ∅ (assertion n.claim) :=
  (valid_iff_eliminate? P a.files.extension C ok).mpr
    (fun M _ => (cover M.val M.property).holds ((native_eliminate? n ok).mp proof))

/-- For reflection, the initial runtime may expand to *any* admitted
implementation. The final runtime itself need not be admitted. -/
theorem native_of_eliminate? (n : Shallow.NamedClaim a k) {r : Sentence u.frag}
    (ok : eliminate? a.files.extension (assertion n.claim) = some r)
    (mem : runtime u ∈ (reachable P a.files.extension C).admitted)
    (valid : (plain.room (linked a P C)).Entails ∅ (assertion n.claim)) : n.Holds :=
  (native_eliminate? n ok).mpr
    ((valid_iff_eliminate? P a.files.extension C ok).mp valid ⟨_, mem⟩ (fun _ hp => hp.elim))

/-- A native refutation always refutes validity if the imports admit
the runtime, even in the presence of pinned installations. -/
theorem native_of_valid (n : Shallow.NamedClaim a k) (C : Contract u.frag)
    (mem : runtime u ∈ C.admitted)
    (valid : (plain.room (linked a pinned C)).Entails ∅ (assertion n.claim)) : n.Holds :=
  (assertion_iff n.claim _).mp
    (valid ⟨_, (runtime_admitted a.files.extension C).mpr mem⟩ (fun _ he => he.elim))

/-- For a history of definitions, local representation checks suffice
to lift a native proof to validity over a larger class of imports. -/
theorem native_open_iff (n : Shallow.NamedClaim a k) (C : Contract u.frag)
    (ok : installs a.files.extension = false) (mem : runtime u ∈ C.admitted)
    (cover : ∀ M ∈ C.admitted,
      CoversInstances (eliminate a.files.extension ok (assertion n.claim)) (runtime u) M) :
    n.Holds ↔ (plain.room (linked a pinned C)).Entails ∅ (assertion n.claim) :=
  ⟨valid_of_eliminate? pinned C n (eliminate?_eq _ ok _) (fun M hm => cover M (reachable_subset _ _ _ hm)),
   native_of_valid n C mem⟩

end Silmaril.Logic.Lem.Development
