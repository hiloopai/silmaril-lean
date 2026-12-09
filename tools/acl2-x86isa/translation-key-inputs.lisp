;;; Observe source-local address and flag projections feeding the key binder.
(in-package "ACL2")

(load (merge-pathnames "cache-key-binder.lisp" *load-truename*))

(defun c3-key-input-actuals (name term)
  (cond ((atom term) nil)
        ((eq (car term) 'quote) nil)
        (t (append
            (when (and (consp (car term)) (eq (caar term) 'lambda))
              (loop for formal in (cadar term)
                    for actual in (cdr term)
                    when (and (eq formal name) (not (eq actual name)))
                    collect actual))
            (mapcan (lambda (child) (c3-key-input-actuals name child)) term)))))

(defun c3-key-input-actual (name body)
  (let ((found (c3-key-input-actuals name body)))
    (unless (= (length found) 1) (error "Expected one certified actual for ~s" name))
    (first found)))

(defun c3-key-input-eval (term bindings world)
  (multiple-value-bind (errorp result)
      (ev-w term bindings world nil nil t nil nil)
    (when errorp (error "Logical key-input fixture call failed: ~s" result))
    result))

(defun c3-key-input-state (flags efer cache)
  (list (append (and efer (list (cons '(:msr . 0) efer)))
                (and flags (list (cons '(:rflags) flags)))
                (and cache (list (cons '(:tlb) cache))))))

(defun c3-export-translation-key-inputs (source output)
  (let* ((state *the-live-state*)
         (world (w state))
         (parent 'x86isa::ia32e-la-to-pa)
         (body (c3-schema-body parent world))
         (names '(x86isa::rflags x86isa::rflags$a x86isa::rflagsbits-fix$inline
                  x86isa::rflagsbits->ac$inline x86isa::ia32_eferbits->nxe$inline))
         (locals '(x86isa::lin-addr x86isa::ia32-efer x86isa::ac x86isa::nxe x86isa::vpn))
         (actuals (mapcar (lambda (name) (c3-key-input-actual name body)) locals))
         (key-scope (formals 'x86isa::tlb-key-fast world))
         (key-body (first (c3-cache-key-actuals body)))
         (cache '((1 . 0) (9 . 3) (17 . 5) (2073 . 7) . :tlb))
         (flag-state (c3-key-input-state #x40002 nil cache))
         (efer-state (c3-key-input-state nil #x800 cache))
         (both-state (c3-key-input-state #x40002 #x800 cache))
         (cases (list (list 17 (c3-key-input-state nil nil cache) :miss)
                      (list 17 flag-state :miss) (list 17 efer-state :miss)
                      (list 8209 both-state :miss)
                      (list (+ (expt 2 48) 8209) both-state :miss)
                      (list (1- (expt 2 47)) both-state :miss)
                      (list (expt 2 47) both-state '(miss . :tail))
                      (list -1 both-state :miss)
                      (list 1/2 flag-state :miss) (list :address efer-state :miss)
                      (list 17 :bad :miss)
                      (list 17 (c3-key-input-state 1/2 #x800 cache) :miss))))
    (c3-logical-certificate source state)
    (c3-logical-certificate (namestring (merge-pathnames "paging.lisp" source)) state)
    (with-open-file (out output :direction :output :if-exists :error :external-format :utf-8)
      (c3-json-term
       (list (list (c3-schema-signature parent world) body)
             (loop for name in names collect
                   (list (c3-schema-signature name world) (c3-schema-body name world)))
             actuals
             (loop for (linear x86 miss) in cases collect
                   (destructuring-bind (address-body efer-body ac-body nxe-body vpn-body) actuals
                     (let* ((state-env (list (cons 'x86isa::x86 x86)))
                            (address (c3-key-input-eval address-body (list (cons 'x86isa::lin-addr linear)) world))
                            (efer (c3-key-input-eval efer-body state-env world))
                            (ac (c3-key-input-eval ac-body state-env world))
                            (nxe (c3-key-input-eval nxe-body (list (cons 'x86isa::ia32-efer efer)) world))
                            (vpn (c3-key-input-eval vpn-body (list (cons 'x86isa::lin-addr address)) world))
                            (args (list 1 0 0 ac nxe 0 :r 0 vpn))
                            (key (c3-key-input-eval key-body (pairlis$ key-scope args) world))
                            (tlb (c3-cache-logical-body 'x86isa::tlb (list x86) world))
                            (entry (cdr (c3-cache-logical-body 'hons-get (list key tlb) world)))
                            (result (if entry
                                        (list nil (c3-schema-logical-call
                                                   'logapp (list 12 address entry) world) x86)
                                      miss)))
                       (list linear x86 miss address ac nxe vpn result)))))
       out)
      (terpri out))))
