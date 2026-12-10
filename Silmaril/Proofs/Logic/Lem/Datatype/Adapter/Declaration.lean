module

public import Silmaril.Logic.Lem.Datatype.Adapter.Declaration.Operators

public section
namespace Silmaril.Logic.Lem.Datatype.Adapter.Proofs
open Core Elaboration

theorem exposes (w : World) {H : Header} {G : Group H} (ks : List Key)
    (fresh : ∀ k ∈ ks, (w.lookup k).isNone) (h : G.Realizes w.types)
    (i : H.Index) (c : G.Tag i) (x : String)
    (name : (G.body i).constructorName c = some x) (ok : Presents ks G i c) :
    Exposes (w.install (primitives ks G w fresh h)).frame h i c x := by
  simp only [Presents, name] at ok
  refine ⟨.inr (H.modulePath ++ [x], .op anchor i c .ctor), ?_, ?_⟩
  · simp [World.frame, World.install, World.batch, primitives, names, ok.1, ok.2, Entry.map, Hom.right]
  · exact fun δ xs => h.ctor_eq anchor i c δ xs

end Silmaril.Logic.Lem.Datatype.Adapter.Proofs
