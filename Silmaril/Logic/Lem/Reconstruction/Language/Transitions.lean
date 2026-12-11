module

public import Silmaril.Logic.Lem.Reconstruction.Language.Transition
import Silmaril.Proofs.Logic.Lem.Reconstruction.Language.Transitions

/-! # Semantic and syntactic consequences of each code transition -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language
open Core Elaboration
variable {D : TypeModel} {I : Basis D} {t : Surface.Target} {w v z : World} {g u : Store} {hd : w.types = D}
    {f : Symbols g w} {b : Symbols u v} {j : Job} {x : Item t g j u} {js : List Job}
    {tail : Code v js z} {code : Code w (j :: js) z}

theorem Transition.means (h : Transition I hd f b x tail code) :
    x.Means I (f.read (w.runtimeAt hd)) (b.read (v.runtimeAt h.types)) :=
  Proofs.means h

theorem Transition.statements (h : Transition I hd f b x tail code) :
    stated code.obligations = x.statements I (f.read (w.runtimeAt hd)) ++ stated tail.obligations :=
  Proofs.stated_cons h

theorem Transition.ready (h : Transition I hd f b x tail code)
    (ht : Whole.Ready (alignment t I) (eraseCode tail)) : Whole.Ready (alignment t I) (eraseCode code) :=
  Proofs.ready h ht

end Silmaril.Logic.Lem.Reconstruction.Language
