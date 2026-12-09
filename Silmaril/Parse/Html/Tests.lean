module

import Silmaril.Parse.Html.Thms
meta import Silmaril.Parse.Html.Defs

namespace Silmaril.Parse.Html

#guard (parse? "<link rel=\"stylesheet\" href=\"site.css\"/>".toUTF8.data.toList).isSome

#guard (parse? "<script src=\"app.js\"></script>".toUTF8.data.toList).isSome

#guard (parse? "<svg><use href=\"#icon\"/></svg>".toUTF8.data.toList).isSome

#guard (parse? "<img src=\"unterminated>".toUTF8.data.toList).isNone
#guard (parse? "<div><span></div>".toUTF8.data.toList).isNone
#guard (parse? "<div><!-- comment --></div>".toUTF8.data.toList).isNone
#guard (parse? [0xFF]).isNone

end Silmaril.Parse.Html
