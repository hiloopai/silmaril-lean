module

public import Silmaril.SSA.PowersetFrame.Defs
public import Silmaril.SSA.PowersetNormal.Lift
public import Silmaril.SSA.AssertionPowerset.Limits.Thms
import Silmaril.Proofs.SSA.PowersetFrame.Elimination
import Silmaril.Proofs.SSA.PowersetFrame.Limits
import Silmaril.Proofs.SSA.PowersetFrame.Soundness

/-!
# Admissibility of framing in finite powerset derivations

New proofs of Neel Krishnaswami's `notes/lab-assertions-powerset.md`
§7.1 (S5, S8–9). See NOTICES/KrishnaswamiSSA. The logic uses all predicates
and valid entailments. The signature equations must permit framing.
-/

public section

namespace Silmaril.SSA.PowersetFrame

open _root_.SSA AssertionPowerset PowersetC1.Finite PowersetNormal

variable {H : Type} [SepAlg H] {S : Sig} {C : Spec H S}
    {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {I : Type} {t s : LTm S Γ L P}
    {U : Pred C I Γ P} {Q : Pred C I Γ (.lab L)}
    {Ax : Leaves.{0} C} {effects : Bool} {A : C.Schemas}

/-- Footprint schemas check inclusion in the upward closure of a
footprint. The same instance and footprint work after framing. -/
theorem schemas_stable (A : C.Schemas) : Stable C (fromSchemas C A) :=
  Proofs.schemas_stable A

/-- One admissible rule, for all typed simulations or just pure
uniformity. The frame may depend on all logical and data parameters. -/
theorem Free.frame (G : Ghosts C) (closed : Stable C Ax) (e : Free C Ax effects t s U Q)
    (F : I → C.Env Γ → Set H) : Free C Ax effects t s (framed U F) (framed Q F) :=
  Proofs.frame G closed e F

/-- Remove every structural frame, including those in typing premises. -/
theorem remove (G : Ghosts C) (closed : Stable C Ax) (e : Proof C Ax t s U Q) :
    Free C Ax effects t s U Q :=
  Proofs.remove G closed e

theorem Free.proof (e : Free C Ax false t s U Q) : Proof C Ax t s U Q :=
  Proofs.proof e

/-- Exact correspondence with the previously defined finite rules. -/
theorem finite_iff_free (G : Ghosts C) (closed : Stable C Ax) :
    Proof C Ax t s U Q ↔ Free C Ax false t s U Q :=
  ⟨remove G closed, Free.proof⟩

/-- S8 also holds with neither structural framing nor extra equations. -/
theorem lift_lab (G : Ghosts C) (e : LEqv t s) (d : Typing C t U Q) :
    Free C (fun _ _ _ _ => False) false t s U Q :=
  remove G (fun _ _ _ _ _ a => a) (PowersetNormal.lift_lab G e d)

section Soundness

variable (ok : ∀ {I Γ L} (a b : Reg S Γ L) (W : Pred C I Γ .reg) R,
  Ax a b W R → fromSchemas C A a b W R)

include ok

/-- Specialization uses neither the frame constructor nor the
optional computation extensionality rule of the pointwise calculus. -/
theorem Free.specialize (e : Free C Ax effects t s U Q) (i : I) (γ : C.Env Γ) (x : C.Arg P) :
    C.EqDer A false false ⟨t, γ, x⟩ ⟨s, γ, x⟩ (U i γ x) (Q i γ) :=
  Proofs.specialize ok e i γ x

/-- T2 for these finite equations, including effectful simulation. -/
theorem Free.sound (cv : C.Valid) (av : C.Models A) (e : Free C Ax effects t s U Q) :
    ∀ i, C.Equivalent t s (U i) (Q i) :=
  fun i γ x => Spec.eqder_sound cv av (e.specialize ok i γ x)

end Soundness

open AssertionPowerset.Limits

/-- S9 with one finite effectful simulation, trivial contracts and no
additional signature equations. The body goes straight to the back edge. -/
theorem simulation_not_conservative :
    Free (spec Set.univ) (fun _ _ _ _ => False) true (I := Unit)
      spin (perform.ssubst spin) ⊤ ⊤ ∧ ¬ LEqv spin (perform.ssubst spin) :=
  ⟨Proofs.simulation, Limits.sim_not_conservative.2⟩

/-- Even the pure fragment can rewrite two syntactically different
constants when the oracle knows their values coincide. -/
theorem rewrite_not_conservative :
    Free (spec Set.univ) (fun _ _ _ _ => False) false (I := Unit)
      (jump false) (jump true) ⊤ ⊤ ∧ ¬ LEqv (jump false) (jump true) :=
  ⟨Proofs.rewriting, Limits.rewrite_not_conservative.2⟩

end Silmaril.SSA.PowersetFrame
