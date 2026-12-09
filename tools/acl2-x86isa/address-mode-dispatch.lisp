;;; Observe the pinned address dispatch with explicit continuation results.
(in-package "ACL2")

(load (merge-pathnames "peripheral-physical-write.lisp" *load-truename*))

(defun c3-address-dispatch-projection (body)
  (destructuring-bind (operator wide-test wide rest) body
    (declare (ignore wide))
    (destructuring-bind (compat-op compat-test compatibility fallback) rest
      (destructuring-bind (selector-op selector-test rejected accepted) compatibility
        (declare (ignore accepted))
        (unless (and (eq operator 'if) (eq compat-op 'if) (eq selector-op 'if))
          (error "Unexpected EA-TO-LA selector tree"))
        (list operator wide-test 'c3-wide-result
              (list compat-op compat-test
                    (list selector-op selector-test rejected 'c3-compat-result) fallback))))))

(defun c3-address-visible-state (segment value &optional tail)
  (cons (list (cons (cons :seg-visible segment) value)) tail))

(defun c3-address-dispatch-eval (body formals values world)
  (multiple-value-bind (errorp result)
      (ev-w body (pairlis$ formals values) world nil nil t nil nil)
    (when errorp (error "Logical address dispatch observation failed: ~s" result))
    result))

(defun c3-export-address-mode-dispatch (source output)
  (let* ((state *the-live-state*)
         (world (w state))
         (names '(x86isa::ea-to-la$inline x86isa::seg-visiblei x86isa::seg-visiblei$a =))
         (definitions (loop for name in names
                           collect (list (c3-schema-signature name world) (c3-schema-body name world))))
         (reader 'x86isa::seg-visiblei)
         (abstract 'x86isa::seg-visiblei$a)
         (aliases (list (cons reader abstract)))
         (projection (c3-peripheral-logical-term
                      (c3-address-dispatch-projection (second (first definitions))) world aliases nil))
         (visible0 (c3-address-visible-state 4 0))
         (visible3 (c3-address-visible-state 4 3))
         (visible4 (c3-address-visible-state 4 4))
         (visible65535 (c3-address-visible-state 5 65535))
         (bad (c3-address-visible-state 4 65536))
         (dotted (c3-address-visible-state 4 4 :tail))
         (dispatch-cases (list (list 0 4 :any '(nil 12) '(nil 13))
                               (list 0 :segment nil nil :compat)
                               (list 1 1 :broken :wide '(nil 13))
                               (list 1 2 nil :wide '(nil 13))
                               (list 1 4 nil :wide '(nil 13))
                               (list 1 4 visible0 :wide '(nil 13))
                               (list 1 4 visible3 :wide '(nil 13))
                               (list 1 4 visible4 :wide '(nil 13))
                               (list 1 5 visible65535 :wide '(nil 13))
                               (list 1 4 bad :wide :compat)
                               (list 1 4 dotted :wide :compat)
                               (list 1 :segment :broken :wide :compat)
                               (list 1 4 visible4 :wide nil)
                               (list 2 4 visible4 :wide :compat)
                               (list -1 4 nil :wide :compat)
                               (list 1/2 4 nil :wide :compat)
                               (list :mode 4 nil :wide :compat)))
         (reader-cases (list (list 4 visible0) (list 4 visible3) (list 4 visible4)
                             (list 5 visible65535) (list 4 bad) (list 4 dotted)
                             (list 5 visible4) (list 4 :broken)
                             (list :other (c3-address-visible-state :other 29)))))
    (c3-logical-certificate source state)
    (c3-logical-certificate (namestring (merge-pathnames "segmentation.lisp" source)) state)
    (unless (equal (c3-schema-body reader world) (cons abstract (formals reader world)))
      (error "Unexpected public SEG-VISIBLEI wrapper"))
    (with-open-file (out output :direction :output :if-exists :error :external-format :utf-8)
      (c3-json-term
       (list definitions
             (loop for args in dispatch-cases
                   collect (append args (list
                     (c3-address-dispatch-eval projection
                       '(x86isa::proc-mode x86isa::seg-reg x86isa::x86 c3-wide-result c3-compat-result)
                       args world))))
             (loop for args in reader-cases
                   collect (append args (list (c3-schema-logical-call abstract args world)))))
       out)
      (terpri out))))
