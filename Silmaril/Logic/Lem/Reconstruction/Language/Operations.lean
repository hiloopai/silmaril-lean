module

public import Silmaril.Logic.Lem.Reconstruction.Language.Emission
public import Silmaril.Logic.Lem.Reconstruction.Language.Extras.Thms

/-! # Constructing implementations of scalar, vector and dictionary operations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language
open Core Elaboration Expression
variable {w : World} {g : Store} {ns : Namespace} {c : Demand} {D : TypeModel} {q : Site c.params}
    {n : Nat} {qs : Fin n → Site c.params} (f : Symbols g w)

/-- A child inherits the size assignment and quotation permission.
Its own site determines the lexical telescope and result. -/
def Demand.child (c : Demand) (q : Site c.params) : Demand :=
  {c with locals := q.locals, ctx := q.ctx, type := q.type}

section
variable {e : Surface.ExprNode} (op : Step w (c.forms g ns) ⟨c.locals, c.ctx, e, c.type⟩ qs)
    (ts : ∀ i, (c.child (qs i)).Term g ns (qs i).node) (cs : ∀ i, Emission (ts i) f)

def Step.term : c.Term g ns e :=
  ⟨.form op.source (fun i => (ts i).val), fun i => (ts i).property⟩

def Emission.form : Emission (op.term ts) f :=
  ⟨.form op (fun i => (cs i).decorated),
    congrArg (Expression.Tree.form op.source) (funext fun i => (cs i).original)⟩

theorem Emission.form_permitted (here : Packet.permitted (Packet.pack f op) (fun i => (cs i).code))
    (below : ∀ i, (cs i).Permitted) : (Emission.form f op ts cs).Permitted :=
  ⟨here, below⟩

theorem Emission.form_realized {I : Inputs D} {M : @Model D w.frag}
    (data : M.reduct w.data = Data.model) (lists : M.reduct w.lists = Lists.model)
    (here : Packet.agrees I M (Packet.pack f op) (fun i => (cs i).code))
    (below : ∀ i, (cs i).Realized I M) : (Emission.form f op ts cs).Realized I M :=
  ⟨data, lists, here, fun i => (below i).2.2⟩

end

def Qualified.step (op : Qualified.Form g ns c.params c.sizes q qs) : Step w (c.forms g ns) q qs :=
  ⟨.inr (.inr op), Qualified.code f.qualified op⟩

/-- No operations or method laws are needed for a resolved call. -/
theorem Qualified.agrees (op : Qualified.Form g ns c.params c.sizes q qs)
    (I : Inputs D) (M : @Model D w.frag) (cs : ∀ i, (qs i).Code w.frag) :
    Packet.agrees I M (Packet.pack f (step f op)) cs :=
  fun δ => Qualified.realizes f.qualified M δ (fun _ _ => True) op cs trivial

namespace Extras
open Library

def Atoms.step (op : Atoms g ns c.params c.sizes c.foreign q qs)
    (data : Hom Data.fragment w.frag) (scalar : Hom Scalar.fragment w.frag)
    (foreign : Hom (tokens g) w.frag) : Step w (c.forms g ns) q qs :=
  ⟨.inr (.inl (.inl (.inl op))), Atoms.code data scalar foreign op⟩

theorem Atoms.agrees (op : Atoms g ns c.params c.sizes c.foreign q qs)
    (I : Language.Inputs (Scalar.types D)) (M : @Model (Scalar.types D) w.frag)
    (h : ∀ δ : TyEnv c.params.length, ScalarValues (I.ops δ).patterns)
    (data : @Pattern.Includes (Scalar.types D) _ _ M (@Data.model (Scalar.types D)))
    (lib : @Pattern.Includes (Scalar.types D) _ _ M (Scalar.model D))
    (ext : @Pattern.Includes (Scalar.types D) _ _ M (backendModel I.tokens g))
    (cs : ∀ i, (qs i).Code w.frag) :
    letI := Scalar.types D
    Packet.agrees I M (Packet.pack f (step op data.hom lib.hom ext.hom)) cs :=
  fun δ => Atoms.realizes (h δ) data lib ext (fun _ _ => True) op cs trivial

def Vectors.step (op : Vectors c.params c.sizes q qs) (lib : Hom Numeric.Vector.fragment w.frag) :
    Step w (c.forms g ns) q qs :=
  ⟨.inr (.inl (.inl (.inr op))), Numeric.Source.Meaning.Vectors.code lib op⟩

theorem Vectors.agrees (op : Vectors c.params c.sizes q qs)
    (I : Language.Inputs (Numeric.Vector.types D)) (M : @Model (Numeric.Vector.types D) w.frag)
    (h : ∀ δ : TyEnv c.params.length, Positional (I.ops δ).patterns)
    (lib : @Pattern.Includes (Numeric.Vector.types D) _ _ M (Numeric.Vector.model D))
    (cs : ∀ i, (qs i).Code w.frag) :
    letI := Numeric.Vector.types D
    Packet.agrees I M (Packet.pack f (step (ns := ns) op lib.hom)) cs :=
  fun δ => Vectors.realizes (h δ) lib (fun _ _ => True) op cs trivial

end Extras
end Silmaril.Logic.Lem.Reconstruction.Language
