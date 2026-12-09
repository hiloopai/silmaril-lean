;;; Export the logical selector and its generated reader and bit projection.
(in-package "ACL2")

(load (merge-pathnames "logical-schema.lisp" *load-truename*))

(defun c3-address-size-entry (index value)
  (list (cons (cons :seg-hidden-attr index) value)))

(defun c3-export-address-size (source output)
  (let* ((state *the-live-state*)
         (world (w state))
         (select 'x86isa::select-address-size$inline)
         (read-attr 'x86isa::seg-hidden-attri)
         (project 'x86isa::code-segment-descriptor-attributesbits->d$inline)
         (names (list select read-attr 'x86isa::seg-hidden-attri$a project
                      'x86isa::code-segment-descriptor-attributesbits-fix '=))
         (mode64 (cadr (c3-property 'x86isa::*64-bit-mode* 'const world)))
         (cs (cadr (c3-property 'x86isa::*cs* 'const world)))
         (d0 (list (c3-address-size-entry cs #x200)))
         (d1 (list (c3-address-size-entry cs #x400))))
    (c3-logical-certificate source state)
    (with-open-file (out output :direction :output :if-exists :error :external-format :utf-8)
      (c3-json-term
       (list (loop for name in names
                   collect (list (c3-schema-signature name world) (c3-schema-body name world)))
             (list mode64 cs)
             (loop for (mode override object) in
                   (list (list mode64 nil :bad) (list mode64 t d1) (list mode64 0 :bad)
                         (list 1 nil d0) (list 1 t d0) (list 1 nil d1) (list 1 t d1)
                         (list :bad nil d1) (list 1/2 :truthy d1) (list nil 0 d0)
                         (list -1 nil nil)
                         (list 1 nil (list (c3-address-size-entry (+ cs 1) #x400)))
                         (list 1 nil (cons (car d1) :bad-tail))
                         (list 1 nil (cons (car d1) d0))
                         (list 1 nil (list (c3-address-size-entry cs #x10400)))
                         (list 1 nil (list (c3-address-size-entry cs 1/2)))
                         (list 1 nil (list (c3-address-size-entry cs 0))))
                   for attr = (c3-schema-logical-call read-attr (list cs object) world)
                   collect (list mode override object attr
                                 (c3-schema-logical-call project (list attr) world)
                                 (c3-schema-logical-call select (list mode override object) world)))
             (loop for attr in '(0 #x200 #x400 #x800 #x10400 -1 1/2 :bad (1 . 2))
                   collect (list attr (c3-schema-logical-call project (list attr) world))))
       out)
      (terpri out))))
