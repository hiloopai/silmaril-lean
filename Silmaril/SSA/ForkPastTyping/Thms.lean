module

public import Silmaril.SSA.ForkPastTyping.Defs
public import Silmaril.SSA.Krishnaswami.Std.AxAgree.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Rules.Thms
import Silmaril.Proofs.SSA.ForkPastTyping.Early
import Silmaril.Proofs.SSA.ForkPastTyping.Late

/-! # S7 at the original fork-past law

Silmaril results for Neel Krishnaswami's standard threaded SSA.
See the [guide](../../../docs/ssa/ssa-v2/comparisons/fork-past-typing.md)
and [notice](../../../NOTICES/KrishnaswamiSSA/README.md).
-/

public section
noncomputable section

namespace SSA.ForkPastTyping

open Nom SepAlg Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}

local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)

/-- The crossed prefix is local and total on the empty frame. -/
theorem prefix_total (Γ : Ctx sig) :
    (generate (𝔸 := 𝔸) Γ).Local ∧
    D (.reg .tot (.arr Loc (Assn.emp.and Assn.fresh) Fx.one)
      (generate Γ) .emp (Fx.detNb.both Fx.one)) :=
  ⟨trivial, Proofs.prefix_total Γ⟩

/-- The actual outer schema, with transfer times frame simplified to emp.
This proposition does not assert a derived equation. -/
theorem schema (Γ : Ctx sig) :
    CLaw (eff 𝔸) (ax 𝔸) D true (apart Γ) (early Γ) (late Γ) .emp :=
  Proofs.schema Γ

/-- Fork before generation. The source is total and promises nonblocking. -/
theorem early_total (Γ : Ctx sig) :
    D (.reg .tot (apart Γ) (early Γ) .emp Fx.nbOnly) :=
  Proofs.early_total Γ

/-- Every proposed exit must admit some coinciding names on the empty part
at each environment where the precondition accepts that part. -/
theorem late_diagonal {μ : Mode} {ε : Fx} {L : LTyR (thr 𝔸).parts Γ Output}
    {P : CAssn (thr 𝔸) Γ} (d : D (.reg μ L (late Γ) P ε))
    {γ : (model 𝔸).env Γ} (h : emp ∈ P.sat γ) : ∃ x : 𝔸, emp ∈ L.at γ (x, x) :=
  Proofs.late_diagonal d h

/-- With the same fresh exit, delaying the fork loses every typing in the full table. -/
theorem late_untypable (γ : (model 𝔸).env Γ) (μ : Mode) (ε : Fx) :
    ¬ D (.reg μ (apart Γ) (late Γ) .emp ε) :=
  Proofs.late_untypable γ μ ε

end SSA.ForkPastTyping
