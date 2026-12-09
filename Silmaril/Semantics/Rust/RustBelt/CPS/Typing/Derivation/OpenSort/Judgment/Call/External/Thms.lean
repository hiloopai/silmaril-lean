module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Call.External.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortCallExternal
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSortCallExternalSubst

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort

open Iris Lifetime Packed

variable {Γ Δ : List VarSort} {m n : Nat}
variable {GF : BundledGFunctors} [TypeG GF]

theorem ExternalSat.interp {E : Edges Γ} {L : LocalLifetimes Γ} {target : Edges Γ}
    (derivation : ExternalSat E L target) (env : Env GF Γ) :
    ExternalCtxSat (GF := GF) (E.interp env) (L.interp env) (target.interp env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.external_sat_interp derivation env

theorem ExternalSat.subst {E : Edges Γ} {L : LocalLifetimes Γ} {target : Edges Γ}
    (derivation : ExternalSat E L target) (σ : Substitution Γ Δ) :
    ExternalSat (E.replace σ) (L.replace σ) (target.replace σ) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.external_sat_subst derivation σ

theorem CallRequirements.interp_subst (requirements : CallRequirements Γ)
    (σ : Substitution Γ Δ) (env : Env GF Δ) :
    (requirements.subst σ).interp env = requirements.interp (σ.environment env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.requirements_interp_subst requirements σ env

theorem SlotRequirements.empty_valid (env : Env GF Γ) : (SlotRequirements.empty : SlotRequirements Γ).Valid env :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.slots_valid_empty env

theorem SlotRequirements.Valid.weaken {slots : SlotRequirements Γ} {env : Env GF Γ}
    (valid : slots.Valid env) {b : VarSort} (value : b.denote GF) :
    (slots.weaken b).Valid (env.extend value) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.slots_valid_weaken valid value

theorem SlotRequirements.weaken_compatible (slots : SlotRequirements Γ) (b : VarSort) :
    slots.Compatible (fun {s} i => Term.var s (.there i)) (slots.weaken b) := by
  intro i required defined
  change (slots i).map (CallRequirements.subst (fun {s} j => Term.var s (.there j))) = _
  rw [defined, Option.map_some]

theorem Ty.callRequirements_interp_of_slots (ty : Ty Γ) {slots : SlotRequirements Γ} (env : Env GF Γ)
    (valid : slots.Valid env) {required : CallRequirements Γ}
    (reified : ty.callRequirements slots = some required) :
    required.interp env = (ty.interp env).requirements :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.ty_call_requirements_interp ty slots env valid reified

/-- Reifying after a compatible substitution transports both passes of
recursive metadata. The bound self and outer parameter slots are distinct. -/
theorem Ty.callRequirements_subst_of_slots (ty : Ty Γ)
    {source : SlotRequirements Γ} (σ : Substitution Γ Δ) {target : SlotRequirements Δ}
    (compatible : source.Compatible σ target) {required : CallRequirements Γ}
    (reified : ty.callRequirements source = some required) :
    (ty.subst σ).callRequirements target = some (required.subst σ) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.ty_call_requirements_subst ty σ compatible reified

/-- Interpreting a compatible substitution preserves the slot metadata
relation for the induced valuation. -/
theorem SlotRequirements.Compatible.valid_environment {source : SlotRequirements Γ}
    {target : SlotRequirements Δ} {σ : Substitution Γ Δ} (compatible : source.Compatible σ target)
    {env : Env GF Δ} (valid : target.Valid env) : source.Valid (σ.environment env) := by
  intro i req declared
  rw [← CallRequirements.interp_subst]
  exact Ty.callRequirements_interp_of_slots (σ i) env valid (compatible i req declared)

theorem Ty.callRequirements_interp (ty : Ty Γ) (env : Env GF Γ) {required : CallRequirements Γ}
    (reified : ty.callRequirements = some required) :
    required.interp env = (ty.interp env).requirements :=
  ty.callRequirements_interp_of_slots env
    (Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.slots_valid_empty env) reified

theorem CallSignature.externalSyntax_interp_of_slots (sig : CallSignature Γ m n)
    (selected : Vector (LftTerm Γ) m) {slots : SlotRequirements Γ} {target : Edges (.lft :: Γ)}
    (reified : sig.externalSyntax selected slots = some target)
    (env : Env GF Γ) (valid : slots.Valid env) (fresh : Lft) :
    target.interp (env.extend (s := .lft) fresh) =
      (sig.interp env (selected.map env.resolveLft)).external fresh :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.external_syntax_interp sig selected reified env valid fresh

theorem CallSignature.externalSyntax_subst_of_slots (sig : CallSignature Γ m n)
    (selected : Vector (LftTerm Γ) m) (σ : Substitution Γ Δ)
    {source : SlotRequirements Γ} {slots : SlotRequirements Δ} (compatible : source.Compatible σ slots)
    {target : Edges (.lft :: Γ)} (reified : sig.externalSyntax selected source = some target) :
    (sig.subst σ).externalSyntax (selected.map (Atom.replace σ)) slots = some (target.replace (σ.lift .lft)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.external_syntax_subst sig selected σ compatible reified

/-- The entire ordered `FP_wf` context, including the declaration and
generated argument and result edges, at the actual fresh call lifetime. -/
theorem CallSignature.externalSyntax_interp (sig : CallSignature Γ m n) (selected : Vector (LftTerm Γ) m)
    {target : Edges (.lft :: Γ)} (reified : sig.externalSyntax selected = some target)
    (env : Env GF Γ) (fresh : Lft) :
    target.interp (env.extend (s := .lft) fresh) =
      (sig.interp env (selected.map env.resolveLft)).external fresh :=
  sig.externalSyntax_interp_of_slots selected reified env
    (Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.slots_valid_empty env) fresh

theorem CallSignature.externalSyntax_subst (sig : CallSignature Γ m n) (selected : Vector (LftTerm Γ) m)
    (σ : Substitution Γ Δ) {target : Edges (.lft :: Γ)} (reified : sig.externalSyntax selected = some target) :
    (sig.subst σ).externalSyntax (selected.map (Atom.replace σ)) =
      some (target.replace (σ.lift .lft)) :=
  sig.externalSyntax_subst_of_slots selected σ
    (Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.slots_compatible_empty σ) reified

theorem CallSignature.ExternalCertificate.interp_of_slots {sig : CallSignature Γ m n}
    {selected : Vector (LftTerm Γ) m} {E : Edges Γ} {L : LocalLifetimes Γ} {lent : List (LftTerm Γ)}
    {slots : SlotRequirements Γ} (certificate : sig.ExternalCertificate selected E L lent slots)
    (env : Env GF Γ) (valid : slots.Valid env) (fresh : Lft) :
    ExternalCtxSat (GF := GF) (callExternal (E.interp env) (lent.map env.resolveLft) fresh)
      (L.interp env) ((sig.interp env (selected.map env.resolveLft)).external fresh) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.external_certificate_interp certificate env valid fresh

theorem CallSignature.ExternalCertificate.subst_of_slots {sig : CallSignature Γ m n}
    {selected : Vector (LftTerm Γ) m} {E : Edges Γ} {L : LocalLifetimes Γ} {lent : List (LftTerm Γ)}
    {source : SlotRequirements Γ} {slots : SlotRequirements Δ}
    (certificate : sig.ExternalCertificate selected E L lent source) (σ : Substitution Γ Δ)
    (compatible : source.Compatible σ slots) :
    (sig.subst σ).ExternalCertificate (selected.map (Atom.replace σ)) (E.replace σ) (L.replace σ)
      (lent.map (Atom.replace σ)) slots :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.external_certificate_subst certificate σ compatible

/-- Soundness against the frozen [`type_call'` premise](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/function.v#L324-342).
The fresh-to-lent edges are supplied by lifetime allocation and lending
in the call rule. Caller local lifetimes are interpreted at the ambient valuation. -/
theorem CallSignature.ExternalCertificate.interp {sig : CallSignature Γ m n}
    {selected : Vector (LftTerm Γ) m} {E : Edges Γ} {L : LocalLifetimes Γ} {lent : List (LftTerm Γ)}
    (certificate : sig.ExternalCertificate selected E L lent) (env : Env GF Γ) (fresh : Lft) :
    ExternalCtxSat (GF := GF) (callExternal (E.interp env) (lent.map env.resolveLft) fresh)
      (L.interp env) ((sig.interp env (selected.map env.resolveLft)).external fresh) :=
  certificate.interp_of_slots env
    (Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.slots_valid_empty env) fresh

theorem CallSignature.ExternalCertificate.subst {sig : CallSignature Γ m n}
    {selected : Vector (LftTerm Γ) m} {E : Edges Γ} {L : LocalLifetimes Γ} {lent : List (LftTerm Γ)}
    (certificate : sig.ExternalCertificate selected E L lent) (σ : Substitution Γ Δ) :
    (sig.subst σ).ExternalCertificate (selected.map (Atom.replace σ)) (E.replace σ) (L.replace σ)
      (lent.map (Atom.replace σ)) :=
  certificate.subst_of_slots σ
    (Proofs.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.slots_compatible_empty σ)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort
