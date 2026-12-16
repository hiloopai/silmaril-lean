module

public import Silmaril.Logic.Hoare.Transport.Reindex
public import Silmaril.SSA.TypedHoare.Sequential.Thms
public import Silmaril.SSA.TypedHoare.Concurrent.Thms

/-!
# Exact transport through Neel Krishnaswami's SSA region translations

The typed frontend logics are indexed by their lowerings. This result
compares those interpretations, including the chosen entry context and
exit sort. It requires no equality of independent operational models.
-/

@[expose] public section

noncomputable section

namespace Silmaril.SSA.HoareTransport

open _root_.SSA _root_.SSA.Ref
open Logic.Hoare.Typed Logic.Hoare.Transport TypedHoare

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {W : Type} [NomSepAlg A W]
  {I : Ref.Model A S W} {T : ThrModel I}

/-- Lower any sequential frontend to refined regions. -/
def lowerSequential (F : Frontend (Sequential.Region I)) :
    Refinement (Sequential.logic F) (Sequential.logic (Sequential.refined I)) :=
  lowering F.program (Sequential.logic (Sequential.refined I)) F.context F.exits F.lower

theorem lowerSequential_exact (F : Frontend (Sequential.Region I)) :
    Exact (lowerSequential F) :=
  lowering_exact F.program (Sequential.logic (Sequential.refined I)) F.context F.exits F.lower

/-- Lower any concurrent frontend, keeping the unrestricted scheduler. -/
def lowerConcurrent (F : Frontend (Concurrent.Region T)) :
    Refinement (Concurrent.logic F) (Concurrent.logic (Concurrent.refined T)) :=
  lowering F.program (Concurrent.logic (Concurrent.refined T)) F.context F.exits F.lower

theorem lowerConcurrent_exact (F : Frontend (Concurrent.Region T)) :
    Exact (lowerConcurrent F) :=
  lowering_exact F.program (Concurrent.logic (Concurrent.refined T)) F.context F.exits F.lower

variable (T) {Γ K : Ctx S} {B : Ord.Iface S Γ K} {keep : Ord.Lab B.N → Prop}
  {par : B.KLab keep → Option (B.KLab keep)}
  (d : B.Der keep par Γ B.inpName K B.exitName none)

/-- The dominance witness turns a flat SSA graph into a lexical region. -/
def ordinaryToLexical :
    Refinement (Concurrent.logic (Frontend.ordinary (Concurrent.embed T) d))
      (Concurrent.logic (Concurrent.lexical T)) :=
  lowering (Program.plain (Ord.Prog B)) (Concurrent.logic (Concurrent.lexical T))
    (fun _ => Γ) (fun _ => K) (fun g => d.reg g)

theorem ordinaryToLexical_exact : Exact (ordinaryToLexical T d) :=
  lowering_exact (Program.plain (Ord.Prog B)) (Concurrent.logic (Concurrent.lexical T))
    (fun _ => Γ) (fun _ => K) (fun g => d.reg g)

/-- The factored and direct arrows agree on their data, not just on validity. -/
theorem ordinary_comp :
    (ordinaryToLexical T d).comp (lowerConcurrent (Concurrent.lexical T)) =
      lowerConcurrent (Frontend.ordinary (Concurrent.embed T) d) := rfl

end Silmaril.SSA.HoareTransport
