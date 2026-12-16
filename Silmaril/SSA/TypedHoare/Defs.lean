module

public import Silmaril.Logic.Hoare.Typed.Pointwise.Thms
public import Silmaril.SSA.Krishnaswami.Ord.Strict.Thms

/-!
# Typed entries and exits for Neel Krishnaswami's SSA

A frontend identifies the context and stoup of the region produced by
the existing translation. In particular, ordinary SSA needs an entry
dominance derivation. See NOTICES/KrishnaswamiSSA.
-/

@[expose] public section

namespace Silmaril.SSA.TypedHoare

open _root_.SSA Silmaril.Logic.Hoare.Typed

/-- Interpret programs through a particular native region syntax. -/
structure Frontend {S : Sig} (R : Ctx S → S.LTy → Type) where
  program : Program.{0, 0, 0}
  context : program.Input → Ctx S
  exits : program.Output → S.LTy
  lower : ∀ {i o}, program.Code i o → R (context i) (exits o)

namespace Frontend

variable {S : Sig} {R : Ctx S → S.LTy → Type}
  (embed : ∀ {Γ L}, Reg S Γ L → R Γ L)

abbrev native (R : Ctx S → S.LTy → Type) : Frontend R :=
  ⟨Program.of R, id, id, fun r => r⟩

abbrev lab : Frontend R :=
  ⟨Program.of (Reg S), id, id, embed⟩

abbrev lexical : Frontend R :=
  ⟨Program.of (Rgn S), id, lty, fun r => embed r.tr⟩

abbrev strict : Frontend R :=
  ⟨Program.of (Ord.SRgn S), id, lty, fun r => embed r.rgn.tr⟩

abbrev ordinary {Γ K : Ctx S} {B : Ord.Iface S Γ K} {keep : Ord.Lab B.N → Prop}
    {par : B.KLab keep → Option (B.KLab keep)}
    (d : B.Der keep par Γ B.inpName K B.exitName none) : Frontend R :=
  ⟨Program.plain (Ord.Prog B), fun _ => Γ, fun _ => lty K, fun g => embed (d.reg g).tr⟩

end Frontend

/-- Keep the immutable input alongside the owned part. -/
def pre {G W : Type*} (p : G → Set W) : Set (G × W) := {s | s.2 ∈ p s.1}

def slice {G W : Type*} (p : Set (G × W)) (g : G) : Set W := {h | (g, h) ∈ p}

end Silmaril.SSA.TypedHoare
