/-
  DualSmale9/Stage1Certs.lean
  100% pure Lean 4 kernel certificates for Stage 0, 1b, 1d, DoubleCrit, and Stage 1c.
-/

import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

theorem stage0Box_cert : checkStage0Box = true := by decide +kernel
theorem stage0A1_cert : checkStage0A1 = true := by decide +kernel
theorem stage1b_cert : checkStage1b = true := by decide +kernel

private theorem s1d_combineX {x y hx hy : Int} {l r : CertTree2D}
    (hh : (2 * (hx / 2) == hx) = true)
    (hl : checkStage1dTree (x - hx / 2) y (hx / 2) hy l = true)
    (hr : checkStage1dTree (x + hx / 2) y (hx / 2) hy r = true) :
    checkStage1dTree x y hx hy (.splitX l r) = true := by
  simp only [checkStage1dTree, hh, hl, hr, Bool.and_self]
private theorem s1d_combineY {x y hx hy : Int} {b t : CertTree2D}
    (hh : (2 * (hy / 2) == hy) = true)
    (hb : checkStage1dTree x (y - hy / 2) hx (hy / 2) b = true)
    (ht : checkStage1dTree x (y + hy / 2) hx (hy / 2) t = true) :
    checkStage1dTree x y hx hy (.splitY b t) = true := by
  simp only [checkStage1dTree, hh, hb, ht, Bool.and_self]

private theorem dc_combineX {x y hx hy : Int} {l r : CertTree2D}
    (hh : (2 * (hx / 2) == hx) = true)
    (hl : checkDoubleCritTree (x - hx / 2) y (hx / 2) hy l = true)
    (hr : checkDoubleCritTree (x + hx / 2) y (hx / 2) hy r = true) :
    checkDoubleCritTree x y hx hy (.splitX l r) = true := by
  simp only [checkDoubleCritTree, hh, hl, hr, Bool.and_self]
private theorem dc_combineY {x y hx hy : Int} {b t : CertTree2D}
    (hh : (2 * (hy / 2) == hy) = true)
    (hb : checkDoubleCritTree x (y - hy / 2) hx (hy / 2) b = true)
    (ht : checkDoubleCritTree x (y + hy / 2) hx (hy / 2) t = true) :
    checkDoubleCritTree x y hx hy (.splitY b t) = true := by
  simp only [checkDoubleCritTree, hh, hb, ht, Bool.and_self]

private theorem s1c_combineX {x y hx hy : Int} {l r : CertTree2D}
    (hh : (2 * (hx / 2) == hx) = true)
    (hl : checkStage1cTree (x - hx / 2) y (hx / 2) hy l = true)
    (hr : checkStage1cTree (x + hx / 2) y (hx / 2) hy r = true) :
    checkStage1cTree x y hx hy (.splitX l r) = true := by
  simp only [checkStage1cTree, hh, hl, hr, Bool.and_self]
private theorem s1c_combineY {x y hx hy : Int} {b t : CertTree2D}
    (hh : (2 * (hy / 2) == hy) = true)
    (hb : checkStage1cTree x (y - hy / 2) hx (hy / 2) b = true)
    (ht : checkStage1cTree x (y + hy / 2) hx (hy / 2) t = true) :
    checkStage1cTree x y hx hy (.splitY b t) = true := by
  simp only [checkStage1cTree, hh, hb, ht, Bool.and_self]

private def s1d_t0 : CertTree2D := (.leaf 5)
private theorem s1d_c0 : checkStage1dTree (-524288) (524288) (524288) (524288) s1d_t0 = true := by decide +kernel
private def s1d_t1 : CertTree2D := (.leaf 3)
private theorem s1d_c1 : checkStage1dTree (262144) (262144) (262144) (262144) s1d_t1 = true := by decide +kernel
private def s1d_t2 : CertTree2D := (.leaf 7)
private theorem s1d_c2 : checkStage1dTree (131072) (786432) (131072) (262144) s1d_t2 = true := by decide +kernel
private def s1d_t3 : CertTree2D := (.leaf 3)
private theorem s1d_c3 : checkStage1dTree (393216) (655360) (131072) (131072) s1d_t3 = true := by decide +kernel
private def s1d_t4 : CertTree2D := (.leaf 3)
private theorem s1d_c4 : checkStage1dTree (327680) (851968) (65536) (65536) s1d_t4 = true := by decide +kernel
private def s1d_t5 : CertTree2D := (.splitY (.leaf 3) (.splitX (.splitY (.leaf 3) .skip) (.splitY (.leaf 4) .skip)))
private theorem s1d_c5 : checkStage1dTree (294912) (983040) (32768) (65536) s1d_t5 = true := by decide +kernel
private def s1d_t6 : CertTree2D := (.splitY (.leaf 4) (.splitX (.splitY (.splitX (.leaf 5) (.splitY (.leaf 3) .skip)) .skip) (.splitY (.splitX (.splitY (.leaf 5) .skip) .skip) .skip)))
private theorem s1d_c6 : checkStage1dTree (360448) (983040) (32768) (65536) s1d_t6 = true := by decide +kernel
private def s1d_t7 : CertTree2D := .splitX s1d_t5 s1d_t6
private theorem s1d_c7 : checkStage1dTree (327680) (983040) (65536) (65536) s1d_t7 = true := s1d_combineX (by decide) s1d_c5 s1d_c6
private def s1d_t8 : CertTree2D := .splitY s1d_t4 s1d_t7
private theorem s1d_c8 : checkStage1dTree (327680) (917504) (65536) (131072) s1d_t8 = true := s1d_combineY (by decide) s1d_c4 s1d_c7
private def s1d_t9 : CertTree2D := (.leaf 4)
private theorem s1d_c9 : checkStage1dTree (458752) (851968) (65536) (65536) s1d_t9 = true := by decide +kernel
private def s1d_t10 : CertTree2D := (.splitX (.splitY (.splitX (.leaf 6) (.splitY (.leaf 4) (.splitX (.splitY (.leaf 4) .skip) (.splitY (.leaf 4) .skip)))) .skip) (.splitY (.splitX (.splitY (.leaf 4) .skip) (.splitY (.splitX (.leaf 6) .skip) .skip)) .skip))
private theorem s1d_c10 : checkStage1dTree (458752) (983040) (65536) (65536) s1d_t10 = true := by decide +kernel
private def s1d_t11 : CertTree2D := .splitY s1d_t9 s1d_t10
private theorem s1d_c11 : checkStage1dTree (458752) (917504) (65536) (131072) s1d_t11 = true := s1d_combineY (by decide) s1d_c9 s1d_c10
private def s1d_t12 : CertTree2D := .splitX s1d_t8 s1d_t11
private theorem s1d_c12 : checkStage1dTree (393216) (917504) (131072) (131072) s1d_t12 = true := s1d_combineX (by decide) s1d_c8 s1d_c11
private def s1d_t13 : CertTree2D := .splitY s1d_t3 s1d_t12
private theorem s1d_c13 : checkStage1dTree (393216) (786432) (131072) (262144) s1d_t13 = true := s1d_combineY (by decide) s1d_c3 s1d_c12
private def s1d_t14 : CertTree2D := .splitX s1d_t2 s1d_t13
private theorem s1d_c14 : checkStage1dTree (262144) (786432) (262144) (262144) s1d_t14 = true := s1d_combineX (by decide) s1d_c2 s1d_c13
private def s1d_t15 : CertTree2D := .splitY s1d_t1 s1d_t14
private theorem s1d_c15 : checkStage1dTree (262144) (524288) (262144) (524288) s1d_t15 = true := s1d_combineY (by decide) s1d_c1 s1d_c14
private def s1d_t16 : CertTree2D := (.leaf 3)
private theorem s1d_c16 : checkStage1dTree (786432) (262144) (262144) (262144) s1d_t16 = true := by decide +kernel
private def s1d_t17 : CertTree2D := (.splitX (.splitY (.leaf 4) (.splitX (.splitY (.splitX (.leaf 6) (.splitY (.leaf 3) (.splitX (.splitY (.leaf 3) .skip) .skip))) .skip) (.splitY (.splitX (.splitY (.leaf 3) .skip) .skip) .skip))) (.splitY (.splitX (.leaf 4) .skip) .skip))
private theorem s1d_c17 : checkStage1dTree (786432) (786432) (262144) (262144) s1d_t17 = true := by decide +kernel
private def s1d_t18 : CertTree2D := .splitY s1d_t16 s1d_t17
private theorem s1d_c18 : checkStage1dTree (786432) (524288) (262144) (524288) s1d_t18 = true := s1d_combineY (by decide) s1d_c16 s1d_c17
private def s1d_t19 : CertTree2D := .splitX s1d_t15 s1d_t18
private theorem s1d_c19 : checkStage1dTree (524288) (524288) (524288) (524288) s1d_t19 = true := s1d_combineX (by decide) s1d_c15 s1d_c18
private def s1d_t20 : CertTree2D := .splitX s1d_t0 s1d_t19
private theorem s1d_c20 : checkStage1dTree (0) (524288) (1048576) (524288) s1d_t20 = true := s1d_combineX (by decide) s1d_c0 s1d_c19
def stage1dTree : CertTree2D := s1d_t20
theorem stage1d_cert : checkStage1dTree 0 524288 1048576 524288 stage1dTree = true := s1d_c20

private def dc_t0 : CertTree2D := (.leaf 3)
private theorem dc_c0 : checkDoubleCritTree (-524288) (524288) (524288) (524288) dc_t0 = true := by decide +kernel
private def dc_t1 : CertTree2D := (.leaf 3)
private theorem dc_c1 : checkDoubleCritTree (262144) (524288) (262144) (524288) dc_t1 = true := by decide +kernel
private def dc_t2 : CertTree2D := (.leaf 3)
private theorem dc_c2 : checkDoubleCritTree (655360) (262144) (131072) (262144) dc_t2 = true := by decide +kernel
private def dc_t3 : CertTree2D := (.leaf 3)
private theorem dc_c3 : checkDoubleCritTree (851968) (131072) (65536) (131072) dc_t3 = true := by decide +kernel
private def dc_t4 : CertTree2D := (.leaf 3)
private theorem dc_c4 : checkDoubleCritTree (950272) (65536) (32768) (65536) dc_t4 = true := by decide +kernel
private def dc_t5 : CertTree2D := (.leaf 3)
private theorem dc_c5 : checkDoubleCritTree (999424) (32768) (16384) (32768) dc_t5 = true := by decide +kernel
private def dc_t6 : CertTree2D := (.splitX (.leaf 4) (.splitY .skip (.splitX (.leaf 4) .skip)))
private theorem dc_c6 : checkDoubleCritTree (1032192) (16384) (16384) (16384) dc_t6 = true := by decide +kernel
private def dc_t7 : CertTree2D := (.leaf 4)
private theorem dc_c7 : checkDoubleCritTree (1024000) (49152) (8192) (16384) dc_t7 = true := by decide +kernel
private def dc_t8 : CertTree2D := (.leaf 4)
private theorem dc_c8 : checkDoubleCritTree (1036288) (40960) (4096) (8192) dc_t8 = true := by decide +kernel
private def dc_t9 : CertTree2D := (.leaf 4)
private theorem dc_c9 : checkDoubleCritTree (1042432) (36864) (2048) (4096) dc_t9 = true := by decide +kernel
private def dc_t10 : CertTree2D := (.splitX (.leaf 5) (.splitY .skip (.splitX (.leaf 5) (.splitY (.splitX (.leaf 5) .skip) (.splitX (.leaf 5) .skip)))))
private theorem dc_c10 : checkDoubleCritTree (1046528) (34816) (2048) (2048) dc_t10 = true := by decide +kernel
private def dc_t11 : CertTree2D := (.leaf 5)
private theorem dc_c11 : checkDoubleCritTree (1045504) (38912) (1024) (2048) dc_t11 = true := by decide +kernel
private def dc_t12 : CertTree2D := (.splitY (.splitX (.leaf 5) (.splitY (.splitX (.leaf 5) .skip) (.splitX (.leaf 5) .skip))) (.splitX (.leaf 5) (.splitY (.splitX (.leaf 5) .skip) (.splitX (.leaf 5) .skip))))
private theorem dc_c12 : checkDoubleCritTree (1047552) (38912) (1024) (2048) dc_t12 = true := by decide +kernel
private def dc_t13 : CertTree2D := .splitX dc_t11 dc_t12
private theorem dc_c13 : checkDoubleCritTree (1046528) (38912) (2048) (2048) dc_t13 = true := dc_combineX (by decide) dc_c11 dc_c12
private def dc_t14 : CertTree2D := .splitY dc_t10 dc_t13
private theorem dc_c14 : checkDoubleCritTree (1046528) (36864) (2048) (4096) dc_t14 = true := dc_combineY (by decide) dc_c10 dc_c13
private def dc_t15 : CertTree2D := .splitX dc_t9 dc_t14
private theorem dc_c15 : checkDoubleCritTree (1044480) (36864) (4096) (4096) dc_t15 = true := dc_combineX (by decide) dc_c9 dc_c14
private def dc_t16 : CertTree2D := (.leaf 4)
private theorem dc_c16 : checkDoubleCritTree (1042432) (45056) (2048) (4096) dc_t16 = true := by decide +kernel
private def dc_t17 : CertTree2D := (.leaf 5)
private theorem dc_c17 : checkDoubleCritTree (1045504) (43008) (1024) (2048) dc_t17 = true := by decide +kernel
private def dc_t18 : CertTree2D := (.splitY (.splitX (.leaf 5) (.splitY (.splitX (.leaf 5) .skip) (.splitX (.leaf 5) .skip))) (.splitX (.leaf 5) (.splitY (.splitX (.leaf 5) .skip) (.splitX (.leaf 5) .skip))))
private theorem dc_c18 : checkDoubleCritTree (1047552) (43008) (1024) (2048) dc_t18 = true := by decide +kernel
private def dc_t19 : CertTree2D := .splitX dc_t17 dc_t18
private theorem dc_c19 : checkDoubleCritTree (1046528) (43008) (2048) (2048) dc_t19 = true := dc_combineX (by decide) dc_c17 dc_c18
private def dc_t20 : CertTree2D := (.splitX (.leaf 5) (.splitY (.splitX (.leaf 5) (.splitY (.splitX (.leaf 5) .skip) (.splitX (.leaf 5) .skip))) (.splitX (.leaf 5) .skip)))
private theorem dc_c20 : checkDoubleCritTree (1046528) (47104) (2048) (2048) dc_t20 = true := by decide +kernel
private def dc_t21 : CertTree2D := .splitY dc_t19 dc_t20
private theorem dc_c21 : checkDoubleCritTree (1046528) (45056) (2048) (4096) dc_t21 = true := dc_combineY (by decide) dc_c19 dc_c20
private def dc_t22 : CertTree2D := .splitX dc_t16 dc_t21
private theorem dc_c22 : checkDoubleCritTree (1044480) (45056) (4096) (4096) dc_t22 = true := dc_combineX (by decide) dc_c16 dc_c21
private def dc_t23 : CertTree2D := .splitY dc_t15 dc_t22
private theorem dc_c23 : checkDoubleCritTree (1044480) (40960) (4096) (8192) dc_t23 = true := dc_combineY (by decide) dc_c15 dc_c22
private def dc_t24 : CertTree2D := .splitX dc_t8 dc_t23
private theorem dc_c24 : checkDoubleCritTree (1040384) (40960) (8192) (8192) dc_t24 = true := dc_combineX (by decide) dc_c8 dc_c23
private def dc_t25 : CertTree2D := (.leaf 4)
private theorem dc_c25 : checkDoubleCritTree (1036288) (57344) (4096) (8192) dc_t25 = true := by decide +kernel
private def dc_t26 : CertTree2D := (.leaf 4)
private theorem dc_c26 : checkDoubleCritTree (1042432) (53248) (2048) (4096) dc_t26 = true := by decide +kernel
private def dc_t27 : CertTree2D := (.splitY (.splitX (.leaf 5) (.splitY (.splitX (.leaf 5) .skip) (.splitX (.leaf 5) .skip))) (.splitX (.leaf 5) (.splitY (.splitX (.leaf 5) .skip) (.splitX (.leaf 5) .skip))))
private theorem dc_c27 : checkDoubleCritTree (1046528) (53248) (2048) (4096) dc_t27 = true := by decide +kernel
private def dc_t28 : CertTree2D := .splitX dc_t26 dc_t27
private theorem dc_c28 : checkDoubleCritTree (1044480) (53248) (4096) (4096) dc_t28 = true := dc_combineX (by decide) dc_c26 dc_c27
private def dc_t29 : CertTree2D := (.leaf 4)
private theorem dc_c29 : checkDoubleCritTree (1042432) (61440) (2048) (4096) dc_t29 = true := by decide +kernel
private def dc_t30 : CertTree2D := (.splitY (.splitX (.leaf 5) (.splitY (.splitX (.leaf 5) .skip) (.splitX (.leaf 5) .skip))) (.splitX (.leaf 5) (.splitY (.splitX (.leaf 5) .skip) (.splitX (.leaf 5) .skip))))
private theorem dc_c30 : checkDoubleCritTree (1046528) (61440) (2048) (4096) dc_t30 = true := by decide +kernel
private def dc_t31 : CertTree2D := .splitX dc_t29 dc_t30
private theorem dc_c31 : checkDoubleCritTree (1044480) (61440) (4096) (4096) dc_t31 = true := dc_combineX (by decide) dc_c29 dc_c30
private def dc_t32 : CertTree2D := .splitY dc_t28 dc_t31
private theorem dc_c32 : checkDoubleCritTree (1044480) (57344) (4096) (8192) dc_t32 = true := dc_combineY (by decide) dc_c28 dc_c31
private def dc_t33 : CertTree2D := .splitX dc_t25 dc_t32
private theorem dc_c33 : checkDoubleCritTree (1040384) (57344) (8192) (8192) dc_t33 = true := dc_combineX (by decide) dc_c25 dc_c32
private def dc_t34 : CertTree2D := .splitY dc_t24 dc_t33
private theorem dc_c34 : checkDoubleCritTree (1040384) (49152) (8192) (16384) dc_t34 = true := dc_combineY (by decide) dc_c24 dc_c33
private def dc_t35 : CertTree2D := .splitX dc_t7 dc_t34
private theorem dc_c35 : checkDoubleCritTree (1032192) (49152) (16384) (16384) dc_t35 = true := dc_combineX (by decide) dc_c7 dc_c34
private def dc_t36 : CertTree2D := .splitY dc_t6 dc_t35
private theorem dc_c36 : checkDoubleCritTree (1032192) (32768) (16384) (32768) dc_t36 = true := dc_combineY (by decide) dc_c6 dc_c35
private def dc_t37 : CertTree2D := .splitX dc_t5 dc_t36
private theorem dc_c37 : checkDoubleCritTree (1015808) (32768) (32768) (32768) dc_t37 = true := dc_combineX (by decide) dc_c5 dc_c36
private def dc_t38 : CertTree2D := (.leaf 3)
private theorem dc_c38 : checkDoubleCritTree (999424) (98304) (16384) (32768) dc_t38 = true := by decide +kernel
private def dc_t39 : CertTree2D := (.leaf 4)
private theorem dc_c39 : checkDoubleCritTree (1024000) (81920) (8192) (16384) dc_t39 = true := by decide +kernel
private def dc_t40 : CertTree2D := (.leaf 4)
private theorem dc_c40 : checkDoubleCritTree (1036288) (73728) (4096) (8192) dc_t40 = true := by decide +kernel
private def dc_t41 : CertTree2D := (.splitY (.splitX (.leaf 4) (.splitY (.splitX (.leaf 5) .skip) (.splitX (.leaf 5) .skip))) (.splitX (.leaf 4) (.splitY (.splitX (.leaf 5) .skip) (.splitX (.leaf 4) .skip))))
private theorem dc_c41 : checkDoubleCritTree (1044480) (73728) (4096) (8192) dc_t41 = true := by decide +kernel
private def dc_t42 : CertTree2D := .splitX dc_t40 dc_t41
private theorem dc_c42 : checkDoubleCritTree (1040384) (73728) (8192) (8192) dc_t42 = true := dc_combineX (by decide) dc_c40 dc_c41
private def dc_t43 : CertTree2D := (.splitX (.leaf 4) (.splitY (.splitX (.leaf 4) (.splitY (.splitX (.leaf 4) .skip) (.splitX (.leaf 4) .skip))) (.splitX (.leaf 4) (.splitY (.splitX (.leaf 4) .skip) .skip))))
private theorem dc_c43 : checkDoubleCritTree (1040384) (90112) (8192) (8192) dc_t43 = true := by decide +kernel
private def dc_t44 : CertTree2D := .splitY dc_t42 dc_t43
private theorem dc_c44 : checkDoubleCritTree (1040384) (81920) (8192) (16384) dc_t44 = true := dc_combineY (by decide) dc_c42 dc_c43
private def dc_t45 : CertTree2D := .splitX dc_t39 dc_t44
private theorem dc_c45 : checkDoubleCritTree (1032192) (81920) (16384) (16384) dc_t45 = true := dc_combineX (by decide) dc_c39 dc_c44
private def dc_t46 : CertTree2D := (.leaf 3)
private theorem dc_c46 : checkDoubleCritTree (1024000) (114688) (8192) (16384) dc_t46 = true := by decide +kernel
private def dc_t47 : CertTree2D := (.splitY (.splitX (.leaf 4) (.splitY (.splitX (.leaf 4) .skip) (.splitX (.leaf 4) .skip))) (.splitX (.leaf 4) (.splitY (.splitX (.leaf 4) .skip) (.splitX (.leaf 4) .skip))))
private theorem dc_c47 : checkDoubleCritTree (1040384) (114688) (8192) (16384) dc_t47 = true := by decide +kernel
private def dc_t48 : CertTree2D := .splitX dc_t46 dc_t47
private theorem dc_c48 : checkDoubleCritTree (1032192) (114688) (16384) (16384) dc_t48 = true := dc_combineX (by decide) dc_c46 dc_c47
private def dc_t49 : CertTree2D := .splitY dc_t45 dc_t48
private theorem dc_c49 : checkDoubleCritTree (1032192) (98304) (16384) (32768) dc_t49 = true := dc_combineY (by decide) dc_c45 dc_c48
private def dc_t50 : CertTree2D := .splitX dc_t38 dc_t49
private theorem dc_c50 : checkDoubleCritTree (1015808) (98304) (32768) (32768) dc_t50 = true := dc_combineX (by decide) dc_c38 dc_c49
private def dc_t51 : CertTree2D := .splitY dc_t37 dc_t50
private theorem dc_c51 : checkDoubleCritTree (1015808) (65536) (32768) (65536) dc_t51 = true := dc_combineY (by decide) dc_c37 dc_c50
private def dc_t52 : CertTree2D := .splitX dc_t4 dc_t51
private theorem dc_c52 : checkDoubleCritTree (983040) (65536) (65536) (65536) dc_t52 = true := dc_combineX (by decide) dc_c4 dc_c51
private def dc_t53 : CertTree2D := (.leaf 3)
private theorem dc_c53 : checkDoubleCritTree (950272) (196608) (32768) (65536) dc_t53 = true := by decide +kernel
private def dc_t54 : CertTree2D := (.leaf 3)
private theorem dc_c54 : checkDoubleCritTree (999424) (163840) (16384) (32768) dc_t54 = true := by decide +kernel
private def dc_t55 : CertTree2D := (.splitY (.splitX (.leaf 3) (.splitY (.splitX (.leaf 4) .skip) (.splitX (.leaf 4) .skip))) (.splitX (.leaf 3) (.splitY (.splitX (.leaf 4) .skip) (.splitX (.leaf 4) .skip))))
private theorem dc_c55 : checkDoubleCritTree (1032192) (163840) (16384) (32768) dc_t55 = true := by decide +kernel
private def dc_t56 : CertTree2D := .splitX dc_t54 dc_t55
private theorem dc_c56 : checkDoubleCritTree (1015808) (163840) (32768) (32768) dc_t56 = true := dc_combineX (by decide) dc_c54 dc_c55
private def dc_t57 : CertTree2D := (.splitX (.leaf 3) (.splitY (.splitX (.leaf 4) .skip) (.splitX (.leaf 4) .skip)))
private theorem dc_c57 : checkDoubleCritTree (1015808) (229376) (32768) (32768) dc_t57 = true := by decide +kernel
private def dc_t58 : CertTree2D := .splitY dc_t56 dc_t57
private theorem dc_c58 : checkDoubleCritTree (1015808) (196608) (32768) (65536) dc_t58 = true := dc_combineY (by decide) dc_c56 dc_c57
private def dc_t59 : CertTree2D := .splitX dc_t53 dc_t58
private theorem dc_c59 : checkDoubleCritTree (983040) (196608) (65536) (65536) dc_t59 = true := dc_combineX (by decide) dc_c53 dc_c58
private def dc_t60 : CertTree2D := .splitY dc_t52 dc_t59
private theorem dc_c60 : checkDoubleCritTree (983040) (131072) (65536) (131072) dc_t60 = true := dc_combineY (by decide) dc_c52 dc_c59
private def dc_t61 : CertTree2D := .splitX dc_t3 dc_t60
private theorem dc_c61 : checkDoubleCritTree (917504) (131072) (131072) (131072) dc_t61 = true := dc_combineX (by decide) dc_c3 dc_c60
private def dc_t62 : CertTree2D := (.splitX (.leaf 3) (.splitY (.splitX (.leaf 3) (.splitY (.splitX (.leaf 3) .skip) (.splitX (.leaf 4) .skip))) (.splitX (.leaf 3) .skip)))
private theorem dc_c62 : checkDoubleCritTree (917504) (393216) (131072) (131072) dc_t62 = true := by decide +kernel
private def dc_t63 : CertTree2D := .splitY dc_t61 dc_t62
private theorem dc_c63 : checkDoubleCritTree (917504) (262144) (131072) (262144) dc_t63 = true := dc_combineY (by decide) dc_c61 dc_c62
private def dc_t64 : CertTree2D := .splitX dc_t2 dc_t63
private theorem dc_c64 : checkDoubleCritTree (786432) (262144) (262144) (262144) dc_t64 = true := dc_combineX (by decide) dc_c2 dc_c63
private def dc_t65 : CertTree2D := (.splitX (.leaf 3) (.splitY (.splitX (.leaf 3) .skip) .skip))
private theorem dc_c65 : checkDoubleCritTree (786432) (786432) (262144) (262144) dc_t65 = true := by decide +kernel
private def dc_t66 : CertTree2D := .splitY dc_t64 dc_t65
private theorem dc_c66 : checkDoubleCritTree (786432) (524288) (262144) (524288) dc_t66 = true := dc_combineY (by decide) dc_c64 dc_c65
private def dc_t67 : CertTree2D := .splitX dc_t1 dc_t66
private theorem dc_c67 : checkDoubleCritTree (524288) (524288) (524288) (524288) dc_t67 = true := dc_combineX (by decide) dc_c1 dc_c66
private def dc_t68 : CertTree2D := .splitX dc_t0 dc_t67
private theorem dc_c68 : checkDoubleCritTree (0) (524288) (1048576) (524288) dc_t68 = true := dc_combineX (by decide) dc_c0 dc_c67
def doubleCritTree : CertTree2D := dc_t68
theorem doubleCrit_cert : checkDoubleCritTree 0 524288 1048576 524288 doubleCritTree = true := dc_c68

private def s1c_t0 : CertTree2D := .skip
private theorem s1c_c0 : checkStage1cTree (-524288) (524288) (524288) (524288) s1c_t0 = true := by decide +kernel
private def s1c_t1 : CertTree2D := .skip
private theorem s1c_c1 : checkStage1cTree (262144) (524288) (262144) (524288) s1c_t1 = true := by decide +kernel
private def s1c_t2 : CertTree2D := (.splitY .skip .skip)
private theorem s1c_c2 : checkStage1cTree (655360) (262144) (131072) (262144) s1c_t2 = true := by decide +kernel
private def s1c_t3 : CertTree2D := (.leaf 5)
private theorem s1c_c3 : checkStage1cTree (851968) (65536) (65536) (65536) s1c_t3 = true := by decide +kernel
private def s1c_t4 : CertTree2D := (.splitY (.splitX .skip (.splitY (.leaf 4) (.splitX (.splitY (.leaf 4) .skip) (.leaf 4)))) .skip)
private theorem s1c_c4 : checkStage1cTree (819200) (196608) (32768) (65536) s1c_t4 = true := by decide +kernel
private def s1c_t5 : CertTree2D := (.splitY (.leaf 4) (.splitX (.splitY (.splitX (.splitY (.leaf 4) .skip) (.leaf 4)) .skip) (.splitY (.leaf 4) (.splitX (.splitY (.leaf 4) .skip) (.leaf 5)))))
private theorem s1c_c5 : checkStage1cTree (884736) (196608) (32768) (65536) s1c_t5 = true := by decide +kernel
private def s1c_t6 : CertTree2D := .splitX s1c_t4 s1c_t5
private theorem s1c_c6 : checkStage1cTree (851968) (196608) (65536) (65536) s1c_t6 = true := s1c_combineX (by decide) s1c_c4 s1c_c5
private def s1c_t7 : CertTree2D := .splitY s1c_t3 s1c_t6
private theorem s1c_c7 : checkStage1cTree (851968) (131072) (65536) (131072) s1c_t7 = true := s1c_combineY (by decide) s1c_c3 s1c_c6
private def s1c_t8 : CertTree2D := (.leaf 4)
private theorem s1c_c8 : checkStage1cTree (950272) (65536) (32768) (65536) s1c_t8 = true := by decide +kernel
private def s1c_t9 : CertTree2D := (.leaf 4)
private theorem s1c_c9 : checkStage1cTree (999424) (32768) (16384) (32768) s1c_t9 = true := by decide +kernel
private def s1c_t10 : CertTree2D := (.splitX (.leaf 4) (.splitY .skip (.splitX (.leaf 5) .skip)))
private theorem s1c_c10 : checkStage1cTree (1032192) (16384) (16384) (16384) s1c_t10 = true := by decide +kernel
private def s1c_t11 : CertTree2D := (.leaf 4)
private theorem s1c_c11 : checkStage1cTree (1024000) (49152) (8192) (16384) s1c_t11 = true := by decide +kernel
private def s1c_t12 : CertTree2D := (.leaf 5)
private theorem s1c_c12 : checkStage1cTree (1036288) (40960) (4096) (8192) s1c_t12 = true := by decide +kernel
private def s1c_t13 : CertTree2D := (.leaf 5)
private theorem s1c_c13 : checkStage1cTree (1042432) (36864) (2048) (4096) s1c_t13 = true := by decide +kernel
private def s1c_t14 : CertTree2D := (.splitX (.leaf 5) (.splitY .skip (.splitX (.leaf 6) (.splitY (.splitX (.leaf 6) .skip) (.splitX (.leaf 6) .skip)))))
private theorem s1c_c14 : checkStage1cTree (1046528) (34816) (2048) (2048) s1c_t14 = true := by decide +kernel
private def s1c_t15 : CertTree2D := (.leaf 5)
private theorem s1c_c15 : checkStage1cTree (1045504) (38912) (1024) (2048) s1c_t15 = true := by decide +kernel
private def s1c_t16 : CertTree2D := (.splitY (.splitX (.leaf 6) (.splitY (.splitX (.leaf 6) .skip) (.splitX (.leaf 6) .skip))) (.splitX (.leaf 6) (.splitY (.splitX (.leaf 6) .skip) (.splitX (.leaf 6) .skip))))
private theorem s1c_c16 : checkStage1cTree (1047552) (38912) (1024) (2048) s1c_t16 = true := by decide +kernel
private def s1c_t17 : CertTree2D := .splitX s1c_t15 s1c_t16
private theorem s1c_c17 : checkStage1cTree (1046528) (38912) (2048) (2048) s1c_t17 = true := s1c_combineX (by decide) s1c_c15 s1c_c16
private def s1c_t18 : CertTree2D := .splitY s1c_t14 s1c_t17
private theorem s1c_c18 : checkStage1cTree (1046528) (36864) (2048) (4096) s1c_t18 = true := s1c_combineY (by decide) s1c_c14 s1c_c17
private def s1c_t19 : CertTree2D := .splitX s1c_t13 s1c_t18
private theorem s1c_c19 : checkStage1cTree (1044480) (36864) (4096) (4096) s1c_t19 = true := s1c_combineX (by decide) s1c_c13 s1c_c18
private def s1c_t20 : CertTree2D := (.leaf 5)
private theorem s1c_c20 : checkStage1cTree (1042432) (45056) (2048) (4096) s1c_t20 = true := by decide +kernel
private def s1c_t21 : CertTree2D := (.leaf 5)
private theorem s1c_c21 : checkStage1cTree (1045504) (43008) (1024) (2048) s1c_t21 = true := by decide +kernel
private def s1c_t22 : CertTree2D := (.splitY (.splitX (.leaf 6) (.splitY (.splitX (.leaf 6) .skip) (.splitX (.leaf 7) .skip))) (.splitX (.leaf 6) (.splitY (.splitX (.leaf 7) .skip) (.splitX (.leaf 7) .skip))))
private theorem s1c_c22 : checkStage1cTree (1047552) (43008) (1024) (2048) s1c_t22 = true := by decide +kernel
private def s1c_t23 : CertTree2D := .splitX s1c_t21 s1c_t22
private theorem s1c_c23 : checkStage1cTree (1046528) (43008) (2048) (2048) s1c_t23 = true := s1c_combineX (by decide) s1c_c21 s1c_c22
private def s1c_t24 : CertTree2D := (.splitX (.leaf 5) (.splitY (.splitX (.leaf 6) (.splitY (.splitX (.leaf 7) .skip) (.splitX (.leaf 7) .skip))) (.splitX (.leaf 6) .skip)))
private theorem s1c_c24 : checkStage1cTree (1046528) (47104) (2048) (2048) s1c_t24 = true := by decide +kernel
private def s1c_t25 : CertTree2D := .splitY s1c_t23 s1c_t24
private theorem s1c_c25 : checkStage1cTree (1046528) (45056) (2048) (4096) s1c_t25 = true := s1c_combineY (by decide) s1c_c23 s1c_c24
private def s1c_t26 : CertTree2D := .splitX s1c_t20 s1c_t25
private theorem s1c_c26 : checkStage1cTree (1044480) (45056) (4096) (4096) s1c_t26 = true := s1c_combineX (by decide) s1c_c20 s1c_c25
private def s1c_t27 : CertTree2D := .splitY s1c_t19 s1c_t26
private theorem s1c_c27 : checkStage1cTree (1044480) (40960) (4096) (8192) s1c_t27 = true := s1c_combineY (by decide) s1c_c19 s1c_c26
private def s1c_t28 : CertTree2D := .splitX s1c_t12 s1c_t27
private theorem s1c_c28 : checkStage1cTree (1040384) (40960) (8192) (8192) s1c_t28 = true := s1c_combineX (by decide) s1c_c12 s1c_c27
private def s1c_t29 : CertTree2D := (.leaf 5)
private theorem s1c_c29 : checkStage1cTree (1036288) (57344) (4096) (8192) s1c_t29 = true := by decide +kernel
private def s1c_t30 : CertTree2D := (.leaf 5)
private theorem s1c_c30 : checkStage1cTree (1042432) (53248) (2048) (4096) s1c_t30 = true := by decide +kernel
private def s1c_t31 : CertTree2D := (.splitY (.splitX (.leaf 5) (.splitY (.splitX (.leaf 6) .skip) (.splitX (.leaf 6) .skip))) (.splitX (.leaf 5) (.splitY (.splitX (.leaf 6) .skip) (.splitX (.leaf 6) .skip))))
private theorem s1c_c31 : checkStage1cTree (1046528) (53248) (2048) (4096) s1c_t31 = true := by decide +kernel
private def s1c_t32 : CertTree2D := .splitX s1c_t30 s1c_t31
private theorem s1c_c32 : checkStage1cTree (1044480) (53248) (4096) (4096) s1c_t32 = true := s1c_combineX (by decide) s1c_c30 s1c_c31
private def s1c_t33 : CertTree2D := (.leaf 5)
private theorem s1c_c33 : checkStage1cTree (1042432) (61440) (2048) (4096) s1c_t33 = true := by decide +kernel
private def s1c_t34 : CertTree2D := (.splitY (.splitX (.leaf 5) (.splitY (.splitX (.leaf 6) .skip) (.splitX (.leaf 6) .skip))) (.splitX (.leaf 6) (.splitY (.splitX (.leaf 6) .skip) (.splitX (.leaf 6) .skip))))
private theorem s1c_c34 : checkStage1cTree (1046528) (61440) (2048) (4096) s1c_t34 = true := by decide +kernel
private def s1c_t35 : CertTree2D := .splitX s1c_t33 s1c_t34
private theorem s1c_c35 : checkStage1cTree (1044480) (61440) (4096) (4096) s1c_t35 = true := s1c_combineX (by decide) s1c_c33 s1c_c34
private def s1c_t36 : CertTree2D := .splitY s1c_t32 s1c_t35
private theorem s1c_c36 : checkStage1cTree (1044480) (57344) (4096) (8192) s1c_t36 = true := s1c_combineY (by decide) s1c_c32 s1c_c35
private def s1c_t37 : CertTree2D := .splitX s1c_t29 s1c_t36
private theorem s1c_c37 : checkStage1cTree (1040384) (57344) (8192) (8192) s1c_t37 = true := s1c_combineX (by decide) s1c_c29 s1c_c36
private def s1c_t38 : CertTree2D := .splitY s1c_t28 s1c_t37
private theorem s1c_c38 : checkStage1cTree (1040384) (49152) (8192) (16384) s1c_t38 = true := s1c_combineY (by decide) s1c_c28 s1c_c37
private def s1c_t39 : CertTree2D := .splitX s1c_t11 s1c_t38
private theorem s1c_c39 : checkStage1cTree (1032192) (49152) (16384) (16384) s1c_t39 = true := s1c_combineX (by decide) s1c_c11 s1c_c38
private def s1c_t40 : CertTree2D := .splitY s1c_t10 s1c_t39
private theorem s1c_c40 : checkStage1cTree (1032192) (32768) (16384) (32768) s1c_t40 = true := s1c_combineY (by decide) s1c_c10 s1c_c39
private def s1c_t41 : CertTree2D := .splitX s1c_t9 s1c_t40
private theorem s1c_c41 : checkStage1cTree (1015808) (32768) (32768) (32768) s1c_t41 = true := s1c_combineX (by decide) s1c_c9 s1c_c40
private def s1c_t42 : CertTree2D := (.leaf 4)
private theorem s1c_c42 : checkStage1cTree (999424) (98304) (16384) (32768) s1c_t42 = true := by decide +kernel
private def s1c_t43 : CertTree2D := (.leaf 5)
private theorem s1c_c43 : checkStage1cTree (1024000) (81920) (8192) (16384) s1c_t43 = true := by decide +kernel
private def s1c_t44 : CertTree2D := (.leaf 5)
private theorem s1c_c44 : checkStage1cTree (1036288) (73728) (4096) (8192) s1c_t44 = true := by decide +kernel
private def s1c_t45 : CertTree2D := (.splitY (.splitX (.leaf 5) (.splitY (.splitX (.leaf 6) .skip) (.splitX (.leaf 6) .skip))) (.splitX (.leaf 5) (.splitY (.splitX (.leaf 6) .skip) (.splitX (.leaf 6) .skip))))
private theorem s1c_c45 : checkStage1cTree (1044480) (73728) (4096) (8192) s1c_t45 = true := by decide +kernel
private def s1c_t46 : CertTree2D := .splitX s1c_t44 s1c_t45
private theorem s1c_c46 : checkStage1cTree (1040384) (73728) (8192) (8192) s1c_t46 = true := s1c_combineX (by decide) s1c_c44 s1c_c45
private def s1c_t47 : CertTree2D := (.splitX (.leaf 5) (.splitY (.splitX (.leaf 5) (.splitY (.splitX (.leaf 6) .skip) (.splitX (.leaf 6) .skip))) (.splitX (.leaf 5) (.splitY (.splitX (.leaf 6) .skip) .skip))))
private theorem s1c_c47 : checkStage1cTree (1040384) (90112) (8192) (8192) s1c_t47 = true := by decide +kernel
private def s1c_t48 : CertTree2D := .splitY s1c_t46 s1c_t47
private theorem s1c_c48 : checkStage1cTree (1040384) (81920) (8192) (16384) s1c_t48 = true := s1c_combineY (by decide) s1c_c46 s1c_c47
private def s1c_t49 : CertTree2D := .splitX s1c_t43 s1c_t48
private theorem s1c_c49 : checkStage1cTree (1032192) (81920) (16384) (16384) s1c_t49 = true := s1c_combineX (by decide) s1c_c43 s1c_c48
private def s1c_t50 : CertTree2D := (.leaf 5)
private theorem s1c_c50 : checkStage1cTree (1024000) (114688) (8192) (16384) s1c_t50 = true := by decide +kernel
private def s1c_t51 : CertTree2D := (.splitY (.splitX (.leaf 5) (.splitY (.splitX (.leaf 5) .skip) (.splitX (.leaf 5) .skip))) (.splitX (.leaf 5) (.splitY (.splitX (.leaf 6) .skip) (.splitX (.leaf 6) .skip))))
private theorem s1c_c51 : checkStage1cTree (1040384) (114688) (8192) (16384) s1c_t51 = true := by decide +kernel
private def s1c_t52 : CertTree2D := .splitX s1c_t50 s1c_t51
private theorem s1c_c52 : checkStage1cTree (1032192) (114688) (16384) (16384) s1c_t52 = true := s1c_combineX (by decide) s1c_c50 s1c_c51
private def s1c_t53 : CertTree2D := .splitY s1c_t49 s1c_t52
private theorem s1c_c53 : checkStage1cTree (1032192) (98304) (16384) (32768) s1c_t53 = true := s1c_combineY (by decide) s1c_c49 s1c_c52
private def s1c_t54 : CertTree2D := .splitX s1c_t42 s1c_t53
private theorem s1c_c54 : checkStage1cTree (1015808) (98304) (32768) (32768) s1c_t54 = true := s1c_combineX (by decide) s1c_c42 s1c_c53
private def s1c_t55 : CertTree2D := .splitY s1c_t41 s1c_t54
private theorem s1c_c55 : checkStage1cTree (1015808) (65536) (32768) (65536) s1c_t55 = true := s1c_combineY (by decide) s1c_c41 s1c_c54
private def s1c_t56 : CertTree2D := .splitX s1c_t8 s1c_t55
private theorem s1c_c56 : checkStage1cTree (983040) (65536) (65536) (65536) s1c_t56 = true := s1c_combineX (by decide) s1c_c8 s1c_c55
private def s1c_t57 : CertTree2D := (.leaf 5)
private theorem s1c_c57 : checkStage1cTree (950272) (196608) (32768) (65536) s1c_t57 = true := by decide +kernel
private def s1c_t58 : CertTree2D := (.leaf 4)
private theorem s1c_c58 : checkStage1cTree (999424) (163840) (16384) (32768) s1c_t58 = true := by decide +kernel
private def s1c_t59 : CertTree2D := (.splitY (.splitX (.leaf 5) (.splitY (.splitX (.leaf 5) .skip) (.splitX (.leaf 5) .skip))) (.splitX (.leaf 5) (.splitY (.splitX (.leaf 5) .skip) (.splitX (.leaf 6) .skip))))
private theorem s1c_c59 : checkStage1cTree (1032192) (163840) (16384) (32768) s1c_t59 = true := by decide +kernel
private def s1c_t60 : CertTree2D := .splitX s1c_t58 s1c_t59
private theorem s1c_c60 : checkStage1cTree (1015808) (163840) (32768) (32768) s1c_t60 = true := s1c_combineX (by decide) s1c_c58 s1c_c59
private def s1c_t61 : CertTree2D := (.splitX (.leaf 5) (.splitY (.splitX (.leaf 5) .skip) (.splitX (.leaf 5) .skip)))
private theorem s1c_c61 : checkStage1cTree (1015808) (229376) (32768) (32768) s1c_t61 = true := by decide +kernel
private def s1c_t62 : CertTree2D := .splitY s1c_t60 s1c_t61
private theorem s1c_c62 : checkStage1cTree (1015808) (196608) (32768) (65536) s1c_t62 = true := s1c_combineY (by decide) s1c_c60 s1c_c61
private def s1c_t63 : CertTree2D := .splitX s1c_t57 s1c_t62
private theorem s1c_c63 : checkStage1cTree (983040) (196608) (65536) (65536) s1c_t63 = true := s1c_combineX (by decide) s1c_c57 s1c_c62
private def s1c_t64 : CertTree2D := .splitY s1c_t56 s1c_t63
private theorem s1c_c64 : checkStage1cTree (983040) (131072) (65536) (131072) s1c_t64 = true := s1c_combineY (by decide) s1c_c56 s1c_c63
private def s1c_t65 : CertTree2D := .splitX s1c_t7 s1c_t64
private theorem s1c_c65 : checkStage1cTree (917504) (131072) (131072) (131072) s1c_t65 = true := s1c_combineX (by decide) s1c_c7 s1c_c64
private def s1c_t66 : CertTree2D := .skip
private theorem s1c_c66 : checkStage1cTree (851968) (393216) (65536) (131072) s1c_t66 = true := by decide +kernel
private def s1c_t67 : CertTree2D := (.splitY (.splitX (.splitY (.leaf 5) .skip) (.leaf 6)) .skip)
private theorem s1c_c67 : checkStage1cTree (933888) (294912) (16384) (32768) s1c_t67 = true := by decide +kernel
private def s1c_t68 : CertTree2D := (.splitY (.leaf 4) (.splitX (.splitY (.splitX (.splitY (.leaf 4) .skip) (.leaf 4)) .skip) (.splitY (.leaf 4) (.splitX (.splitY (.leaf 4) .skip) (.leaf 5)))))
private theorem s1c_c68 : checkStage1cTree (966656) (294912) (16384) (32768) s1c_t68 = true := by decide +kernel
private def s1c_t69 : CertTree2D := .splitX s1c_t67 s1c_t68
private theorem s1c_c69 : checkStage1cTree (950272) (294912) (32768) (32768) s1c_t69 = true := s1c_combineX (by decide) s1c_c67 s1c_c68
private def s1c_t70 : CertTree2D := .skip
private theorem s1c_c70 : checkStage1cTree (950272) (360448) (32768) (32768) s1c_t70 = true := by decide +kernel
private def s1c_t71 : CertTree2D := .splitY s1c_t69 s1c_t70
private theorem s1c_c71 : checkStage1cTree (950272) (327680) (32768) (65536) s1c_t71 = true := s1c_combineY (by decide) s1c_c69 s1c_c70
private def s1c_t72 : CertTree2D := (.splitY (.splitX (.leaf 5) .skip) (.splitX (.splitY (.splitX (.splitY (.splitX (.splitY (.splitX (.splitY (.leaf 4) .skip) (.leaf 4)) .skip) (.splitY (.leaf 4) (.splitX (.splitY (.leaf 5) .skip) .skip))) .skip) .skip) .skip) .skip))
private theorem s1c_c72 : checkStage1cTree (1015808) (327680) (32768) (65536) s1c_t72 = true := by decide +kernel
private def s1c_t73 : CertTree2D := .splitX s1c_t71 s1c_t72
private theorem s1c_c73 : checkStage1cTree (983040) (327680) (65536) (65536) s1c_t73 = true := s1c_combineX (by decide) s1c_c71 s1c_c72
private def s1c_t74 : CertTree2D := .skip
private theorem s1c_c74 : checkStage1cTree (983040) (458752) (65536) (65536) s1c_t74 = true := by decide +kernel
private def s1c_t75 : CertTree2D := .splitY s1c_t73 s1c_t74
private theorem s1c_c75 : checkStage1cTree (983040) (393216) (65536) (131072) s1c_t75 = true := s1c_combineY (by decide) s1c_c73 s1c_c74
private def s1c_t76 : CertTree2D := .splitX s1c_t66 s1c_t75
private theorem s1c_c76 : checkStage1cTree (917504) (393216) (131072) (131072) s1c_t76 = true := s1c_combineX (by decide) s1c_c66 s1c_c75
private def s1c_t77 : CertTree2D := .splitY s1c_t65 s1c_t76
private theorem s1c_c77 : checkStage1cTree (917504) (262144) (131072) (262144) s1c_t77 = true := s1c_combineY (by decide) s1c_c65 s1c_c76
private def s1c_t78 : CertTree2D := .splitX s1c_t2 s1c_t77
private theorem s1c_c78 : checkStage1cTree (786432) (262144) (262144) (262144) s1c_t78 = true := s1c_combineX (by decide) s1c_c2 s1c_c77
private def s1c_t79 : CertTree2D := .skip
private theorem s1c_c79 : checkStage1cTree (786432) (786432) (262144) (262144) s1c_t79 = true := by decide +kernel
private def s1c_t80 : CertTree2D := .splitY s1c_t78 s1c_t79
private theorem s1c_c80 : checkStage1cTree (786432) (524288) (262144) (524288) s1c_t80 = true := s1c_combineY (by decide) s1c_c78 s1c_c79
private def s1c_t81 : CertTree2D := .splitX s1c_t1 s1c_t80
private theorem s1c_c81 : checkStage1cTree (524288) (524288) (524288) (524288) s1c_t81 = true := s1c_combineX (by decide) s1c_c1 s1c_c80
private def s1c_t82 : CertTree2D := .splitX s1c_t0 s1c_t81
private theorem s1c_c82 : checkStage1cTree (0) (524288) (1048576) (524288) s1c_t82 = true := s1c_combineX (by decide) s1c_c0 s1c_c81
def stage1cTree : CertTree2D := s1c_t82
theorem stage1c_cert : checkStage1cTree 0 524288 1048576 524288 stage1cTree = true := s1c_c82

end DualSmale
