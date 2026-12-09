;;; Export the certified segment-bounds declaration and its new reader dependencies.
(in-package "ACL2")

(load (merge-pathnames "long-mode-candidate.lisp" *load-truename*))

(defun c3-compatibility-record (base limit attr &optional tail (segment 2))
  (let ((entries (list (c3-peripheral-entry :seg-hidden-base segment base)
                       (c3-peripheral-entry :seg-hidden-limit segment limit)
                       (c3-peripheral-entry :seg-hidden-attr segment attr))))
    (cons (sort entries #'<< :key #'car) tail)))

(defun c3-export-compatibility-bounds (source output)
  (let* ((state *the-live-state*)
         (world (w state))
         (names '(x86isa::ea-to-la$inline x86isa::segment-base-and-bounds$inline
                  x86isa::seg-hidden-basei x86isa::seg-hidden-basei$a
                  x86isa::data-segment-descriptor-attributesbits->d/b$inline
                  x86isa::data-segment-descriptor-attributesbits->e$inline
                  x86isa::data-segment-descriptor-attributesbits-fix))
         (rows (loop for name in names
                     collect (list (c3-schema-signature name world) (c3-schema-body name world))))
         (address (second (first rows)))
         (continuation (fourth (third (fourth address))))
         (body (second (second rows)))
         (aliases '((x86isa::msri . x86isa::msri$a)
                    (x86isa::seg-hidden-basei . x86isa::seg-hidden-basei$a)
                    (x86isa::seg-hidden-limiti . x86isa::seg-hidden-limiti$a)
                    (x86isa::seg-hidden-attri . x86isa::seg-hidden-attri$a)))
         (cases (list (list 2 (c3-compatibility-record #xabcdef0123456789 37 1))
                      (list 2 (c3-compatibility-record 41 30 4))
                      (list 2 (c3-compatibility-record 41 30 #x404))
                      (list 2 (c3-compatibility-record -1 -1 -1))
                      (list 2 (c3-compatibility-record 1/2 :limit :attr))
                      (list 2 (c3-compatibility-record 7 37 #x404 :tail))
                      (list 2 (c3-compatibility-record #xffffffffffffffff #xffffffff #x404))
                      (list 1 (c3-compatibility-record 11 31 #x404 nil 1))
                      (list :segment (c3-compatibility-record 7 37 #x404))
                      (list 2 nil)
                      (list 2 :state)))
         (bounds-cases
           (append (mapcar (lambda (args) (cons 1 args)) cases)
                   (list (list 0 4 (c3-long-mode-msrs 7 9))
                         (list 0 5 (c3-long-mode-msrs 7 9))
                         (list :mode 2 (c3-compatibility-record 11 31 #x404))
                         (list 3/2 2 (c3-compatibility-record 11 31 #x404)))))
         (addresses
           (list (list 29 2 2 (c3-compatibility-record 4096 30 1))
                 (list 29 2 3 (c3-compatibility-record 4096 30 1))
                 (list 31 2 1 (c3-compatibility-record 4096 30 4))
                 (list 30 2 1 (c3-compatibility-record 4096 30 #x404))
                 (list #xffff 2 2 (c3-compatibility-record 4096 30 4))
                 (list -1 2 3/2 :state)
                 (list :address :segment :size nil)
                 (list 29 2 2 (c3-compatibility-record 4096 30 1 :tail)))))
    (c3-logical-certificate source state)
    (c3-logical-certificate (namestring (merge-pathnames "segmentation.lisp" source)) state)
    (with-open-file (out output :direction :output :if-exists :error :external-format :utf-8)
      (c3-json-term
       (list rows
             (loop for args in bounds-cases
                   collect (append args (list
                     (c3-long-mode-eval
                      (c3-peripheral-logical-term body world aliases nil)
                      '(x86isa::proc-mode x86isa::seg-reg x86isa::x86) args world))))
             (loop for args in addresses
                   collect (append args (list
                     (c3-long-mode-eval
                      (c3-peripheral-logical-term continuation world aliases
                       '(x86isa::segment-base-and-bounds$inline))
                      '(x86isa::proc-mode x86isa::eff-addr x86isa::seg-reg x86isa::nbytes x86isa::x86)
                      (cons 1 args) world)))))
       out)
      (terpri out))))
