module

import Silmaril.Formats.Xhtml.Thms
meta import Silmaril.Formats.Xhtml.Defs

namespace Silmaril.Formats.Xhtml

open Silmaril.Formats.Xml

private meta def b (s : String) : Bytes := s.toUTF8.toList

#guard (Xml.parse? (b "<html xmlns='http://www.w3.org/1999/xhtml'><head><title>x</title></head><body><p>t</p></body></html>") >>= fromXml).isSome
#guard (Xml.parse? (b "<html><body/></html>") >>= fromXml).isNone
#guard (Xml.parse? (b "<html xmlns='http://www.w3.org/1999/xhtml'><body><svg xmlns='http://www.w3.org/2000/svg'/></body></html>") >>= fromXml).isNone
#guard (Xml.parse? (b "<xhtml:html xmlns:xhtml='http://www.w3.org/1999/xhtml'><xhtml:body/></xhtml:html>") >>= fromXml).isSome
#guard (Xml.parse? (b "<html xmlns='urn:not-xhtml'><body/></html>") >>= fromXml).isNone

end Silmaril.Formats.Xhtml
