(in-package "ACL2")

(defpkg "SILMARIL-RECURSIVE-OTHER" nil)
(defpkg "SILMARIL-RECURSIVE" '(defun if consp cons car cdr nil))
(defpkg "SILMARIL-REPLAY" '(defun include-book silmaril-recursive::|copySpine|))
