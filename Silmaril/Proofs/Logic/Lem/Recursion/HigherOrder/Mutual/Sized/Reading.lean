module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Reading

namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Proofs
open Core
open Numeric.Source.Meaning.Varying (Incoming atModel data data_at payloads)

variable {k : Nat} {h : Header k} {w notes s} (o : Origin h w notes s)
    {T : TypeModel} (hd : w.types = Numeric.Vector.types T)

public theorem reading (i : Fin k) : Nonempty (Reading o i hd) := by
  let _ := Numeric.Vector.types T
  obtain ⟨u, _, hdr, src, eq, law⟩ := Numeric.Source.Whole.open_body_eq
    (o.row i).checked.lowers (.binding (o.row i).original)
  let a : o.Operand i := ⟨u.locals, u.type, hdr⟩
  have reads (v : h.Index) := Numeric.Class.Qualified.reads_varying hd v.property src
  refine ⟨a, u.term, eq, fun v => (reads v).choose, ?_⟩
  intro M v base ok δ ρ
  have e := funext ((reads v).choose_spec M (fun _ _ => base) ok δ)
  exact (congrArg (fun f => hdr.close v.val v.property δ f ρ) e).trans (law _ _ _ _ _ _)

public theorem equations (ys : Forest o hd) (M : Incoming w.frame) (v : h.Index)
    (base : data w.frame M)
    (V : @Pattern.Includes (Numeric.Vector.types T) _ _ (atModel (w := w.frame) hd M) (Numeric.Vector.model T))
    (inputs : ∀ i, payloads w.frame M v.val v.property (ys i).term)
    (δ : TyEnv h.params.types.length) (f : @Table (Numeric.Vector.types T) _ _ (h.sig v) δ Id) :
    letI := Numeric.Vector.types T
    Equations o hd ys M v δ f ↔ step (o.bodies V.hom v) (atModel (w := w.frame) hd M) δ f = f := by
  let _ := Numeric.Vector.types T
  let A : Pattern.Includes (atModel (w := w.frame) hd M) Data.model := ⟨w.data, (data_at hd M).mpr base⟩
  have eq (i) (ds : Env δ (h.domains i v)) :=
    ((o.observe_step V.hom (atModel (w := w.frame) hd M) v δ f i ds).trans
      ((o.row i).checked.term.eval_lower A V v.val v.property δ _)).trans
      ((ys i).agrees M v base (inputs i) δ _).symm
  exact ⟨fun src => h.ext v (fun i ds => (eq i ds).trans (src i ds)),
    fun solved i ds => (eq i ds).symm.trans (congrArg (fun g => h.observe i v g ds) solved)⟩

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Proofs
