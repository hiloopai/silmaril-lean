module

public import Silmaril.Languages.Python.Source.Scope.Certificate.Defs

public section
namespace Silmaril.Languages.Python.Source

/-- Compose certified phase outputs without reducing either private algorithm. -/
theorem ScopeCertificate.analyzed {source : Module} {mode : AnnotationMode} {policy : NonlocalPolicy}
    (certificate : ScopeCertificate source mode policy) :
    analyze source mode policy = .ok certificate.tree := by
  simpa only [analyze, certificate.collected, Except.bind] using certificate.inferred

end Silmaril.Languages.Python.Source
