module

public import Silmaril.Logic.ACL2.Recursive.Transport.Defs
public import Silmaril.Logic.ACL2.Books.Thms
import Silmaril.Proofs.Logic.ACL2.Recursive.Transport

@[expose] public section

namespace Silmaril.Logic.ACL2.Recursive

open CategoryTheory

variable {S T R : Signature} {n : Nat}

/-- Moving the old terms commutes with reading a body as a term: the moved body's term is the
original term mapped along the induced inclusion. -/
theorem Body.toTerm_mapOld (B : Block S) (σ : S ⟶ T) (fresh : B.MembersFreshIn T)
    (body : Body S B.members n) :
    Body.toTerm (B.mapOld σ fresh) (body.mapOld σ) = (body.toTerm B).map (B.mapOldHom σ fresh) :=
  Proofs.Logic.ACL2.Recursive.Transport.toTerm_mapOld B σ fresh body

/-- Each member's defining equation in the moved block is the original equation, mapped. -/
theorem Block.equation_mapOld (B : Block S) (σ : S ⟶ T) (fresh : B.MembersFreshIn T) {k : Nat}
    (f : B.members.Symbol k) :
    (B.mapOld σ fresh).equation f = (B.equation f).map (B.mapOldHom σ fresh) :=
  Proofs.Logic.ACL2.Recursive.Transport.equation_mapOld B σ fresh f

/-- In a model of `T`, the moved body makes the calls the original makes in the reduct. -/
theorem Body.callsSatisfy_mapOld (σ : S ⟶ T) (M : Model T) (env : Fin n → M.primitives.Value)
    (p : Call R M.primitives.Value → Prop) (body : Body S R n) :
    (body.mapOld σ).CallsSatisfy M env p ↔ body.CallsSatisfy (M.reduct σ) env p :=
  Proofs.Logic.ACL2.Recursive.Transport.callsSatisfy_mapOld σ M env p body

/-- In a model of `T`, the moved body evaluates as the original does in the reduct. -/
theorem Body.evalWith_mapOld (σ : S ⟶ T) (M : Model T) (env : Fin n → M.primitives.Value)
    {p : Call R M.primitives.Value → Prop} (recur : ∀ state, p state → M.primitives.Value)
    (body : Body S R n) (h : (body.mapOld σ).CallsSatisfy M env p) :
    (body.mapOld σ).evalWith M env recur h =
      body.evalWith (M.reduct σ) env recur ((body.callsSatisfy_mapOld σ M env p).mp h) :=
  Proofs.Logic.ACL2.Recursive.Transport.evalWith_mapOld σ M env recur body h

namespace Block

variable (B : Block S) (σ : S ⟶ T) (fresh : B.MembersFreshIn T) (M : Model T)

theorem terminatesBy_mapOld
    (lt : Call B.members M.primitives.Value → Call B.members M.primitives.Value → Prop) :
    (B.mapOld σ fresh).TerminatesBy M lt ↔ B.TerminatesBy (M.reduct σ) lt :=
  Proofs.Logic.ACL2.Recursive.Transport.terminatesBy_mapOld B σ fresh M lt

/-- The moved block interprets its members as the original block does in the reduct. -/
theorem interpretBy_mapOld
    {lt : Call B.members M.primitives.Value → Call B.members M.primitives.Value → Prop}
    (wf : WellFounded lt) (h : (B.mapOld σ fresh).TerminatesBy M lt) :
    (B.mapOld σ fresh).interpretBy M wf h =
      B.interpretBy (M.reduct σ) wf ((B.terminatesBy_mapOld σ fresh M lt).mp h) :=
  Proofs.Logic.ACL2.Recursive.Transport.interpretBy_mapOld B σ fresh M wf h

/-- The moved block's model, restricted to the original block's signature, is the original block's
model over the reduct. -/
theorem modelBy_mapOld_reduct
    {lt : Call B.members M.primitives.Value → Call B.members M.primitives.Value → Prop}
    (wf : WellFounded lt) (h : (B.mapOld σ fresh).TerminatesBy M lt) :
    ((B.mapOld σ fresh).modelBy M wf h).reduct (B.mapOldHom σ fresh) =
      B.modelBy (M.reduct σ) wf ((B.terminatesBy_mapOld σ fresh M lt).mp h) :=
  Proofs.Logic.ACL2.Recursive.Transport.modelBy_mapOld_reduct B σ fresh M wf h

end Block

end Silmaril.Logic.ACL2.Recursive
