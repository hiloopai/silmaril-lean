module

public import Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Rigid and inferred parameters in one imported Lem function -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration.Examples.Formals
open scoped Silmaril.Logic.Lem.Shallow

def source := lem_files% ["mixed.lem" =>
"let k (x : 'a) y = x"]

def client := lem_files% ["use.lem" =>
"import Mixed
assert first : Mixed.k true [false]
theorem second : Mixed.k false true"]

def library := lem_link% source
def project := lem_after% library client {}

def scheme : Core.Scheme := ⟨2, .arr (.param 0) (.arr (.param 1) (.param 0))⟩
def k := lem_export% project.development ["Mixed","k"] scheme
def applyK (A B : HOL.Pointed) : A.carrier → B.carrier → A.carrier := lem_at% k [A,B]

theorem k_eq (A B : HOL.Pointed) (x : A.carrier) (y : B.carrier) :
    applyK A B x y = x := by lem_rfl

def first := lem_claim% project.development ["Use","first"]
def second := lem_claim% project.development ["Use","second"]

theorem first_holds : first.Holds := by lem_rfl
theorem second_false : second.claim.run = false := by lem_rfl

namespace Application

def source := lem_files% ["mixed.lem" =>
  "let apply (g : 'a -> _) x = let y = (x : 'a) in g y"]
def library := lem_link% source
def scheme : Core.Scheme := ⟨2, .arr (.arr (.param 0) (.param 1)) (.arr (.param 0) (.param 1))⟩
def value := lem_export% library.development ["Mixed","apply"] scheme

/-- The anonymous result is independent of the rigid input. -/
theorem apply_eq (A B : HOL.Pointed) (g : A.carrier → B.carrier) (x : A.carrier) :
    (lem_at% value [A,B]) g x = g x := by lem_rfl

end Application

namespace Duplicate

def source := lem_files% ["probe.lem" => "let f x = ((x,x) : _ * _)"]
def library := lem_link% source
def scheme : Core.Scheme := ⟨1, .arr (.param 0) (.prod (.param 0) (.param 0))⟩
def value := lem_export% library.development ["Probe","f"] scheme

/-- The repeated use of `x` equates two independently inferred holes. -/
theorem f_eq (A : HOL.Pointed) (x : A.carrier) :
    (lem_at% value [A]) x = (x, x) := by lem_rfl

end Duplicate
end Silmaril.Logic.Lem.Elaboration.Examples.Formals
