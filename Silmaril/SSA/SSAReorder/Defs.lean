module

public import Silmaril.SSA.Krishnaswami.Ord.Reorder.Thms

/-!
# Comparing strict SSA nestings before shrinking

New definitions for Neel Krishnaswami, *λ_SSA, ordinary SSA, and the label
calculus*, §§4.2–4.3. The ambient contexts enumerate binder names. They
need not be valid lexical scopes for any particular block.
-/

@[expose] public section

namespace SSA.Ord

variable {S : Sig} {Γ L N : Ctx S} {bnd : Option (Lab N) → Ctx S}

/-- Block labels precede exits in the program-wide label context. -/
def GLab.index {A : S.Ty} : GLab N L A → Var (N ++ L) A
  | .blk x => x.appL
  | .exit x => Var.appR N x

/-- Parameters, inputs, the bindings of main, then the bindings of each block. -/
def GVar.context (Γ N : Ctx S) (bnd : Option (Lab N) → Ctx S) : Ctx S :=
  N ++ (Γ ++ (bnd none ++ bind N (fun A x => bnd (some ⟨A, x⟩))))

/-- A binder name as a typed index. Distinct binders always get distinct indices. -/
def GVar.index {A : S.Ty} : GVar Γ N bnd A → Var (GVar.context Γ N bnd) A
  | .param x => x.appL
  | .inp x => Var.appR N x.appL
  | .bnd none y => Var.appR N (Var.appR Γ y.appL)
  | .bnd (some ⟨_, x⟩) y =>
    Var.appR N (Var.appR Γ (Var.appR (bnd none)
      (Var.bindIn (f := fun B c => bnd (some ⟨B, c⟩)) x y)))

variable {P Q : Iface S Γ L}

/-- Read a block using the global names in its own program. Its parameter
and the local let and case binders remain local. -/
def Prog.named (G : Prog P) (n : P.Node) :
    Blk S (ent n ++ GVar.context Γ P.N P.bnd) (P.bnd n) (P.N ++ L) :=
  (G.blk n).ren (fun _ x => (P.jmpName n x).index)
    (Ren.appLift (ent n) (fun _ x => (P.useName n x).index))

/-- Read a block in the other program's naming scheme. Inputs and exits are fixed. -/
def Prog.namedAs (H : Prog Q) (P : Iface S Γ L) (f : Ren Q.N P.N)
    (hb : ∀ n, Q.bnd n = P.bnd (mapNode f n)) (n : Q.Node) :
    Blk S (ent n ++ GVar.context Γ P.N P.bnd) (Q.bnd n) (P.N ++ L) :=
  (H.blk n).ren (fun _ x => (GLab.relab f (Q.jmpName n x)).index)
    (Ren.appLift (ent n) (fun _ x => (GVar.relab f hb (Q.useName n x)).index))

/-- Syntactic comparison on the original blocks, including main. The
heterogeneous equality accounts for the equal parameter and binding contexts.
There is no comparison of parent edges, unused scope entries or unused labels. -/
def Prog.SameBlocks (G : Prog P) (H : Prog Q) (f : Ren Q.N P.N)
    (hb : ∀ n, Q.bnd n = P.bnd (mapNode f n)) : Prop :=
  ∀ n, HEq (H.namedAs P f hb n) (G.named (mapNode f n))

end SSA.Ord
