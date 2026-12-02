;;; Observe the remaining translated key inputs and the checked continuation.
(in-package "ACL2")

(load (merge-pathnames "translation-key-inputs.lisp" *load-truename*))

(defun c3-remaining-actuals (body)
  (let ((supervisor (c3-key-input-actuals 'x86isa::implicit-supervisor-access body)))
    (unless (= (length supervisor) 2) (error "Expected the supervisor reader and bit bindings"))
    (list (c3-key-input-actual 'x86isa::r-w-x body)
          (first supervisor)
          (c3-key-input-actual 'x86isa::cr0 body)
          (c3-key-input-actual 'x86isa::cr4 body)
          (c3-key-input-actual 'x86isa::cpl body)
          (second supervisor)
          (c3-key-input-actual 'x86isa::wp body)
          (c3-key-input-actual 'x86isa::smep body)
          (c3-key-input-actual 'x86isa::smap body))))

(defun c3-remaining-observation (linear access x86 miss actuals prior key-body key-scope world)
  (destructuring-bind (access-body supervisor-body cr0-body cr4-body cpl-body bit-body
                       wp-body smep-body smap-body) actuals
    (destructuring-bind (address-body efer-body ac-body nxe-body vpn-body) prior
      (let* ((state-env (list (cons 'x86isa::x86 x86)))
             (address (c3-key-input-eval address-body (list (cons 'x86isa::lin-addr linear)) world))
             (fixed-kind (c3-key-input-eval access-body (list (cons 'x86isa::r-w-x access)) world))
             (supervisor (c3-key-input-eval supervisor-body state-env world))
             (cr0 (c3-key-input-eval cr0-body state-env world))
             (cr4 (c3-key-input-eval cr4-body state-env world))
             (locals (append (list (cons 'x86isa::implicit-supervisor-access supervisor)
                                   (cons 'x86isa::cr0 cr0) (cons 'x86isa::cr4 cr4)) state-env))
             (cpl (c3-key-input-eval cpl-body locals world))
             (bit (c3-key-input-eval bit-body locals world))
             (wp (c3-key-input-eval wp-body locals world))
             (smep (c3-key-input-eval smep-body locals world))
             (smap (c3-key-input-eval smap-body locals world))
             (efer (c3-key-input-eval efer-body state-env world))
             (ac (c3-key-input-eval ac-body state-env world))
             (nxe (c3-key-input-eval nxe-body (list (cons 'x86isa::ia32-efer efer)) world))
             (vpn (c3-key-input-eval vpn-body (list (cons 'x86isa::lin-addr address)) world))
             (args (list wp smep smap ac nxe bit fixed-kind cpl vpn))
             (key (c3-key-input-eval key-body (pairlis$ key-scope args) world))
             (tlb (c3-cache-logical-body 'x86isa::tlb (list x86) world))
             (entry (cdr (c3-cache-logical-body 'hons-get (list key tlb) world)))
             (result (if entry
                         (list nil (c3-schema-logical-call 'logapp (list 12 address entry) world) x86)
                         miss)))
        (list linear access x86 miss (list wp smep smap bit fixed-kind cpl) result)))))

(defun c3-remaining-state (cr0 cr4 supervisor cs cache)
  (list (append (and cr0 (list (cons '(:ctr . 0) cr0)))
                (and cr4 (list (cons '(:ctr . 4) cr4)))
                (and supervisor (list (cons '(:implicit-supervisor-access) supervisor)))
                (and cs (list (cons '(:seg-visible . 1) cs)))
                (and cache (list (cons '(:tlb) cache))))))

(defun c3-export-translation-remaining-inputs (source output)
  (let* ((state *the-live-state*)
         (world (w state))
         (parent 'x86isa::ia32e-la-to-pa)
         (body (c3-schema-body parent world))
         (names '(member-equal x86isa::ctri x86isa::ctri$a
                  x86isa::implicit-supervisor-access x86isa::implicit-supervisor-access$a
                  x86isa::n22$inline x86isa::cr0bits-fix$inline x86isa::cr4bits-fix$inline
                  x86isa::cr0bits->wp$inline x86isa::cr4bits->smep$inline x86isa::cr4bits->smap$inline
                  x86isa::segment-selectorbits-fix x86isa::segment-selectorbits->rpl$inline))
         (actuals (c3-remaining-actuals body))
         (prior (mapcar (lambda (name) (c3-key-input-actual name body))
                        '(x86isa::lin-addr x86isa::ia32-efer x86isa::ac x86isa::nxe x86isa::vpn)))
         (key-scope (formals 'x86isa::tlb-key-fast world))
         (key-body (first (c3-cache-key-actuals body)))
         (cache '((0 . 0) (1 . 1) (2 . 2) (4 . 3) (32 . 4)
                  (64 . 5) (128 . 6) (167 . 7) (768 . 8) . :tlb))
         (default (c3-remaining-state nil nil nil nil cache))
         (cases (append
                 (loop for mode in '(:r :w :x r nil 3 (:w))
                       collect (list 17 mode default :miss))
                 (list (list -1 :r default '(miss . :tail))
                       (list 17 :r (c3-remaining-state #x100010000 nil nil nil cache) :miss)
                       (list 17 :r (c3-remaining-state nil #x500000 nil nil cache) :miss)
                       (list 17 :r (c3-remaining-state nil #x600000 nil nil cache) :miss)
                       (list 17 :r (c3-remaining-state nil nil nil 65535 cache) :miss)
                       (list 17 :r (c3-remaining-state nil nil t 65535 cache) :miss)
                       (list 17 :x (c3-remaining-state #x10000 #x300000 t 3 cache) :miss)
                       (list 17 :x (c3-remaining-state 1/2 #x300000 t 3 cache) :miss)
                       (list :address :w :bad :miss)))))
    (c3-logical-certificate source state)
    (c3-logical-certificate (namestring (merge-pathnames "paging.lisp" source)) state)
    (with-open-file (out output :direction :output :if-exists :error :external-format :utf-8)
      (c3-json-term
       (list (list (c3-schema-signature parent world) body)
             (loop for name in names collect
                   (list (c3-schema-signature name world) (c3-schema-body name world)))
             actuals
             (loop for (linear access x86 miss) in cases collect
                   (c3-remaining-observation linear access x86 miss actuals prior key-body key-scope world)))
       out)
      (terpri out))))
