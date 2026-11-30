;;; Read a bounded logical slice. No public stobj function is executed.
(in-package "ACL2")

(defun c3-export-app-view-reader (source output)
  (let* ((state *the-live-state*)
         (world (w state))
         (names '(x86isa::app-view x86isa::app-view$a x86isa::xr
                  x86isa::x86rec-get x86isa::x86rec-get1
                  x86isa::x86rec-to-mtr x86isa::x86rec-p x86isa::x86rec-p1
                  x86isa::x86-elem-default-top x86isa::x86-elem-p-top
                  bool-fix$inline x86isa::tty-bufferp endp <<
                  x86isa::x86-elem-default x86isa::x86-elem-p)))
    (c3-logical-certificate source state)
    (with-open-file (out output :direction :output :if-exists :error :external-format :utf-8)
      (c3-json-term
       (loop for name in names
             collect (list name (formals name world)
                           (remove-guard-holders (c3-property name 'unnormalized-body world) world)))
       out)
      (terpri out))))
