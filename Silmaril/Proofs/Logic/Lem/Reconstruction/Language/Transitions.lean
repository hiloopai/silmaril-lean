module

public import Silmaril.Logic.Lem.Reconstruction.Language.Transition

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Proofs
open Core Elaboration
variable {D : TypeModel} {I : Basis D} {t : Surface.Target} {w v z : World} {g u : Store} {hd : w.types = D}
    {f : Symbols g w} {b : Symbols u v} {j : Job} {x : Item t g j u} {js : List Job}
    {tail : Code v js z} {code : Code w (j :: js) z}

theorem means (h : Transition I hd f b x tail code) :
    x.Means I (f.read (w.runtimeAt hd)) (b.read (v.runtimeAt h.types)) := by
  cases h with
  | install es law =>
    have hx := Installed.sound _ law
    rwa [Extension.runtimeAt_reduct _ hd] at hx
  | concrete | schema => rfl
  | @definition _ _ k ns spec e sig _ _ ok x _ term adm fresh b tail a _ eq law =>
    let i := Extension.add w k sig.scheme term.term fresh.1 (Shape.exportKey w ns spec e sig)
    have hr := f.retains b i ((w.extend k sig.scheme term.term _).runtimeAt hd)
    rw [i.runtimeAt_reduct hd] at hr
    refine ⟨hr, ?_⟩
    intro δ
    rw [Symbols.definition b hd]
    exact (congrFun (congrArg (fun b => b.eval (w.runtimeAt hd) δ) eq.symm) _).trans
      (congrFun (a.eval law δ) _)

theorem stated_cons (h : Transition I hd f b x tail code) :
    stated code.obligations = x.statements I (f.read (w.runtimeAt hd)) ++ stated tail.obligations := by
  cases hd
  let _ := w.types
  cases h with
  | definition | install => rfl
  | concrete a _ eq law | schema a _ eq law =>
    simp only [Code.obligations, stated, List.map_cons, Item.statements, List.singleton_append]
    apply congrArg (fun truth => (_, truth) :: _)
    apply propext
    refine forall_congr' fun δ => forall_congr' fun ρ => ?_
    exact iff_of_eq (congrArg (· = true) ((congrFun (congrArg (fun b => b.eval w.runtime δ) eq.symm) ρ).trans
      (congrFun (a.eval law δ) ρ)))

theorem ready (h : Transition I hd f b x tail code) (ht : Whole.Ready (alignment t I) (eraseCode tail)) :
    Whole.Ready (alignment t I) (eraseCode code) := by
  cases h with
  | definition a permitted eq _ | concrete a permitted eq _ | schema a permitted eq _ =>
    intro i; refine Fin.cases ?_ (fun j => ht j) i
    exact ⟨⟨a.tree⟩, congrArg Term.erase eq, permitted⟩
  | @install _ _ _ s d p _ _ i _ x _ b _ es law =>
    intro n; refine Fin.cases ?_ (fun j => ht j) n
    exact ⟨x.whole i.extension es, _, _, _, x, f, b, es, rfl, law⟩

end Silmaril.Logic.Lem.Reconstruction.Language.Proofs
