import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨200,4⟩ ⟨0,0⟩ ⟨5,-4⟩ 2) .skip) .skip) (.splitX3 (.splitY3 (.leaf ⟨192,-16⟩ ⟨7,-3⟩ ⟨0,0⟩ 4) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) .skip))) (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) .skip) .skip)) (.splitY2 .skip (.splitX2 .skip .skip)))))) (.splitY2 (.splitX2 .skip .skip) (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) .skip)) (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) .skip))) (.splitY3 (.splitY2 .skip (.splitX2 .skip .skip)) .skip))))) .skip))
private theorem c_0 : checkTwoVarTree true (786432) (131072) (262144) (131072) (917504) (589824) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) .skip) .skip))) .skip) .skip)
private theorem c_1 : checkTwoVarTree true (655360) (393216) (131072) (131072) (917504) (589824) (131072) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨200,4⟩ ⟨0,0⟩ ⟨5,-4⟩ 2) (.splitY2 (.leaf ⟨200,0⟩ ⟨0,0⟩ ⟨9,-7⟩ 3) (.leaf ⟨200,0⟩ ⟨0,0⟩ ⟨9,-7⟩ 3))) .skip)
private theorem c_2 : checkTwoVarTree true (851968) (327680) (65536) (65536) (851968) (557056) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.leaf ⟨176,0⟩ ⟨11,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨14,-5⟩ ⟨0,0⟩ 3))
private theorem c_3 : checkTwoVarTree true (983040) (327680) (65536) (65536) (819200) (540672) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨200,0⟩ ⟨0,0⟩ ⟨9,-7⟩ 3) (.splitX3 (.leaf ⟨128,0⟩ ⟨123,-36⟩ ⟨0,0⟩ 2) (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip)) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip))))) (.splitX2 (.leaf ⟨184,-4⟩ ⟨10,-5⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip) (.splitX2 (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 2) .skip))))
private theorem c_4 : checkTwoVarTree true (983040) (327680) (65536) (65536) (819200) (573440) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (983040) (327680) (65536) (65536) (819200) (557056) (32768) (32768) t_5 = true := combine_splitY3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨13,-8⟩ 3) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,-8⟩ 3) .skip)) (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip))) (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) .skip)) (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) .skip)))))
private theorem c_6 : checkTwoVarTree true (983040) (294912) (65536) (32768) (884736) (540672) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX3 (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨13,-8⟩ 3) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,-8⟩ 4) (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)))))
private theorem c_7 : checkTwoVarTree true (950272) (360448) (32768) (32768) (884736) (540672) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨6,3⟩ ⟨184,4⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨14,5⟩ ⟨144,0⟩ ⟨0,0⟩ 2)))) .skip) (.splitX2 (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 2) .skip)))
private theorem c_8 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (868352) (540672) (16384) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) .skip) (.leaf ⟨14,5⟩ ⟨144,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.leaf ⟨14,5⟩ ⟨144,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitY2 (.leafQ3 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-3⟩ 3)) (.splitY2 (.leafQ3 3) (.leafQ3 3)))) .skip)
private theorem c_9 : checkTwoVarTree true (1015808) (344064) (32768) (16384) (901120) (532480) (16384) (8192) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨15,-3⟩ 3)) .skip)
private theorem c_10 : checkTwoVarTree true (1015808) (376832) (32768) (16384) (901120) (532480) (16384) (8192) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (901120) (532480) (16384) (8192) t_11 = true := combine_splitY2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) .skip) (.leaf ⟨14,5⟩ ⟨144,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leafQ3 3) (.leafQ3 4))) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 3) .skip) .skip))
private theorem c_12 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (901120) (548864) (16384) (8192) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY3 t_11 t_12
private theorem c_13 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (901120) (540672) (16384) (16384) t_13 = true := combine_splitY3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitX3 t_8 t_13
private theorem c_14 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (884736) (540672) (32768) (16384) t_14 = true := combine_splitX3 (by decide) c_8 c_13
private def t_15 : TwoVarTree := .splitX2 t_7 t_14
private theorem c_15 : checkTwoVarTree true (983040) (360448) (65536) (32768) (884736) (540672) (32768) (16384) t_15 = true := combine_splitX2 (by decide) c_7 c_14
private def t_16 : TwoVarTree := .splitY2 t_6 t_15
private theorem c_16 : checkTwoVarTree true (983040) (327680) (65536) (65536) (884736) (540672) (32768) (16384) t_16 = true := combine_splitY2 (by decide) c_6 c_15
private def t_17 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,-8⟩ 3) .skip) (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip))) (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨15,4⟩ ⟨144,0⟩ 3) .skip) .skip)) .skip)))
private theorem c_17 : checkTwoVarTree true (983040) (294912) (65536) (32768) (884736) (573440) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨160,0⟩ ⟨0,0⟩ ⟨13,-8⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,-9⟩ 3)) (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 3) .skip)) (.splitX2 .skip (.splitX3 (.leafQ3 4) .skip))) .skip))
private theorem c_18 : checkTwoVarTree true (950272) (360448) (32768) (32768) (884736) (573440) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.leaf ⟨14,5⟩ ⟨144,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leafQ3 4) (.leafQ3 8)))) .skip) (.splitX2 (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 3) .skip))
private theorem c_19 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (868352) (565248) (16384) (8192) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leafQ3 4) (.leaf ⟨14,5⟩ ⟨144,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leafQ3 5) (.leafQ3 3))) .skip) (.splitX2 (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 3) .skip))
private theorem c_20 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (868352) (581632) (16384) (8192) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitY3 t_19 t_20
private theorem c_21 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (868352) (573440) (16384) (16384) t_21 = true := combine_splitY3 (by decide) c_19 c_20
private def t_22 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) .skip) .skip) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-3⟩ 5) .skip)) .skip)
private theorem c_22 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (901120) (573440) (16384) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX3 t_21 t_22
private theorem c_23 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (884736) (573440) (32768) (16384) t_23 = true := combine_splitX3 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitX2 t_18 t_23
private theorem c_24 : checkTwoVarTree true (983040) (360448) (65536) (32768) (884736) (573440) (32768) (16384) t_24 = true := combine_splitX2 (by decide) c_18 c_23
private def t_25 : TwoVarTree := .splitY2 t_17 t_24
private theorem c_25 : checkTwoVarTree true (983040) (327680) (65536) (65536) (884736) (573440) (32768) (16384) t_25 = true := combine_splitY2 (by decide) c_17 c_24
private def t_26 : TwoVarTree := .splitY3 t_16 t_25
private theorem c_26 : checkTwoVarTree true (983040) (327680) (65536) (65536) (884736) (557056) (32768) (32768) t_26 = true := combine_splitY3 (by decide) c_16 c_25
private def t_27 : TwoVarTree := .splitX3 t_5 t_26
private theorem c_27 : checkTwoVarTree true (983040) (327680) (65536) (65536) (851968) (557056) (65536) (32768) t_27 = true := combine_splitX3 (by decide) c_5 c_26
private def t_28 : TwoVarTree := .splitX2 t_2 t_27
private theorem c_28 : checkTwoVarTree true (917504) (327680) (131072) (65536) (851968) (557056) (65536) (32768) t_28 = true := combine_splitX2 (by decide) c_2 c_27
private def t_29 : TwoVarTree := (.splitY3 (.leaf ⟨200,4⟩ ⟨0,0⟩ ⟨5,-4⟩ 3) (.splitY2 (.leaf ⟨200,0⟩ ⟨0,0⟩ ⟨9,-7⟩ 5) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨192,0⟩ ⟨11,-7⟩ ⟨0,0⟩ 2))))
private theorem c_29 : checkTwoVarTree true (851968) (458752) (65536) (65536) (819200) (557056) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) .skip)) (.splitX2 (.leaf ⟨160,0⟩ ⟨0,0⟩ ⟨13,-8⟩ 3) (.splitX3 (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨13,-8⟩ 3) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,-8⟩ 3) (.splitY2 (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨109,-67⟩ 3)) (.splitX2 .skip (.splitX3 (.leafQ3 4) .skip)))))))
private theorem c_30 : checkTwoVarTree true (851968) (458752) (65536) (65536) (884736) (540672) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,-8⟩ 3) .skip)) (.splitX2 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,-8⟩ 3) (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨13,8⟩ ⟨0,0⟩ ⟨128,0⟩ 6))) .skip))))
private theorem c_31 : checkTwoVarTree true (851968) (458752) (65536) (65536) (884736) (573440) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY3 t_30 t_31
private theorem c_32 : checkTwoVarTree true (851968) (458752) (65536) (65536) (884736) (557056) (32768) (32768) t_32 = true := combine_splitY3 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitX3 t_29 t_32
private theorem c_33 : checkTwoVarTree true (851968) (458752) (65536) (65536) (851968) (557056) (65536) (32768) t_33 = true := combine_splitX3 (by decide) c_29 c_32
private def t_34 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨80,0⟩ ⟨7,-3⟩ ⟨0,0⟩ 4) .skip) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨128,0⟩ ⟨112,-61⟩ ⟨0,0⟩ 2) .skip)) .skip))
private theorem c_34 : checkTwoVarTree true (983040) (458752) (65536) (65536) (819200) (557056) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.leaf ⟨80,0⟩ ⟨7,-3⟩ ⟨0,0⟩ 3)
private theorem c_35 : checkTwoVarTree true (950272) (425984) (32768) (32768) (868352) (540672) (16384) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,-8⟩ 3) (.leaf ⟨64,0⟩ ⟨7,-3⟩ ⟨0,0⟩ 3))
private theorem c_36 : checkTwoVarTree true (950272) (425984) (32768) (32768) (901120) (532480) (16384) (8192) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨109,-67⟩ 4) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.leafQ3 4)) .skip))
private theorem c_37 : checkTwoVarTree true (950272) (409600) (32768) (16384) (901120) (548864) (16384) (8192) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 6) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.leafQ3 3) (.leafQ3 3))) .skip))
private theorem c_38 : checkTwoVarTree true (950272) (442368) (32768) (16384) (901120) (548864) (16384) (8192) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (950272) (425984) (32768) (32768) (901120) (548864) (16384) (8192) t_39 = true := combine_splitY2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitY3 t_36 t_39
private theorem c_40 : checkTwoVarTree true (950272) (425984) (32768) (32768) (901120) (540672) (16384) (16384) t_40 = true := combine_splitY3 (by decide) c_36 c_39
private def t_41 : TwoVarTree := .splitX3 t_35 t_40
private theorem c_41 : checkTwoVarTree true (950272) (425984) (32768) (32768) (884736) (540672) (32768) (16384) t_41 = true := combine_splitX3 (by decide) c_35 c_40
private def t_42 : TwoVarTree := .skip
private theorem c_42 : checkTwoVarTree true (1015808) (425984) (32768) (32768) (884736) (540672) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX2 t_41 t_42
private theorem c_43 : checkTwoVarTree true (983040) (425984) (65536) (32768) (884736) (540672) (32768) (16384) t_43 = true := combine_splitX2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨13,7⟩ ⟨160,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨13,7⟩ ⟨160,0⟩ ⟨0,0⟩ 3)) .skip)))
private theorem c_44 : checkTwoVarTree true (950272) (491520) (32768) (32768) (868352) (540672) (16384) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨13,7⟩ ⟨160,0⟩ ⟨0,0⟩ 4) (.splitY2 (.leafQ3 4) .skip)) (.splitY3 (.leafQ3 4) (.leafQ3 3))) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.leafQ3 4)) .skip) .skip)))
private theorem c_45 : checkTwoVarTree true (950272) (491520) (32768) (32768) (901120) (540672) (16384) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX3 t_44 t_45
private theorem c_46 : checkTwoVarTree true (950272) (491520) (32768) (32768) (884736) (540672) (32768) (16384) t_46 = true := combine_splitX3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .skip
private theorem c_47 : checkTwoVarTree true (1015808) (491520) (32768) (32768) (884736) (540672) (32768) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (983040) (491520) (65536) (32768) (884736) (540672) (32768) (16384) t_48 = true := combine_splitX2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitY2 t_43 t_48
private theorem c_49 : checkTwoVarTree true (983040) (458752) (65536) (65536) (884736) (540672) (32768) (16384) t_49 = true := combine_splitY2 (by decide) c_43 c_48
private def t_50 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨80,0⟩ ⟨7,-3⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,-9⟩ 4)) (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨15,3⟩ ⟨128,0⟩ 3) .skip)) (.splitX2 (.splitX3 (.leafQ3 3) .skip) (.splitX3 (.splitY3 (.leafQ3 4) .skip) .skip))) .skip)) .skip)
private theorem c_50 : checkTwoVarTree true (983040) (425984) (65536) (32768) (884736) (573440) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.splitX3 (.leaf ⟨13,7⟩ ⟨160,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨13,7⟩ ⟨160,0⟩ ⟨0,0⟩ 5) (.leafQ3 4))) .skip)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.splitX3 (.leaf ⟨13,7⟩ ⟨160,0⟩ ⟨0,0⟩ 4) (.splitY3 (.leafQ3 3) (.leafQ3 3))) .skip)))
private theorem c_51 : checkTwoVarTree true (950272) (491520) (32768) (32768) (868352) (573440) (16384) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 4) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) .skip) .skip) .skip)) .skip)
private theorem c_52 : checkTwoVarTree true (950272) (491520) (32768) (32768) (901120) (573440) (16384) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX3 t_51 t_52
private theorem c_53 : checkTwoVarTree true (950272) (491520) (32768) (32768) (884736) (573440) (32768) (16384) t_53 = true := combine_splitX3 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .skip
private theorem c_54 : checkTwoVarTree true (1015808) (491520) (32768) (32768) (884736) (573440) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (983040) (491520) (65536) (32768) (884736) (573440) (32768) (16384) t_55 = true := combine_splitX2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitY2 t_50 t_55
private theorem c_56 : checkTwoVarTree true (983040) (458752) (65536) (65536) (884736) (573440) (32768) (16384) t_56 = true := combine_splitY2 (by decide) c_50 c_55
private def t_57 : TwoVarTree := .splitY3 t_49 t_56
private theorem c_57 : checkTwoVarTree true (983040) (458752) (65536) (65536) (884736) (557056) (32768) (32768) t_57 = true := combine_splitY3 (by decide) c_49 c_56
private def t_58 : TwoVarTree := .splitX3 t_34 t_57
private theorem c_58 : checkTwoVarTree true (983040) (458752) (65536) (65536) (851968) (557056) (65536) (32768) t_58 = true := combine_splitX3 (by decide) c_34 c_57
private def t_59 : TwoVarTree := .splitX2 t_33 t_58
private theorem c_59 : checkTwoVarTree true (917504) (458752) (131072) (65536) (851968) (557056) (65536) (32768) t_59 = true := combine_splitX2 (by decide) c_33 c_58
private def t_60 : TwoVarTree := .splitY2 t_28 t_59
private theorem c_60 : checkTwoVarTree true (917504) (393216) (131072) (131072) (851968) (557056) (65536) (32768) t_60 = true := combine_splitY2 (by decide) c_28 c_59
private def t_61 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨12,-9⟩ 4))) .skip) .skip)
private theorem c_61 : checkTwoVarTree true (851968) (327680) (65536) (65536) (851968) (622592) (65536) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨12,-9⟩ 3)) (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨15,5⟩ ⟨176,0⟩ ⟨0,0⟩ 3)) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip))) (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)))))
private theorem c_62 : checkTwoVarTree true (983040) (294912) (65536) (32768) (819200) (606208) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨12,-9⟩ 3))
private theorem c_63 : checkTwoVarTree true (950272) (360448) (32768) (32768) (819200) (606208) (32768) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY3 (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨11,5⟩ ⟨176,4⟩ ⟨0,0⟩ 3) (.leaf ⟨6,3⟩ ⟨184,4⟩ ⟨0,0⟩ 2)))
private theorem c_64 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (802816) (606208) (16384) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) .skip) (.splitX2 (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3))) .skip) (.splitX2 (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 2) .skip)))
private theorem c_65 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (835584) (606208) (16384) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitX3 t_64 t_65
private theorem c_66 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (819200) (606208) (32768) (16384) t_66 = true := combine_splitX3 (by decide) c_64 c_65
private def t_67 : TwoVarTree := .splitX2 t_63 t_66
private theorem c_67 : checkTwoVarTree true (983040) (360448) (65536) (32768) (819200) (606208) (32768) (16384) t_67 = true := combine_splitX2 (by decide) c_63 c_66
private def t_68 : TwoVarTree := .splitY2 t_62 t_67
private theorem c_68 : checkTwoVarTree true (983040) (327680) (65536) (65536) (819200) (606208) (32768) (16384) t_68 = true := combine_splitY2 (by decide) c_62 c_67
private def t_69 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip)) (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip))) (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) .skip) .skip)))))
private theorem c_69 : checkTwoVarTree true (983040) (294912) (65536) (32768) (819200) (638976) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitX3 (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨6,-5⟩ 3) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨12,-9⟩ 3) (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 2) .skip)) (.splitX2 .skip (.splitX3 (.leafQ3 3) .skip)))))
private theorem c_70 : checkTwoVarTree true (950272) (360448) (32768) (32768) (819200) (638976) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨6,3⟩ ⟨184,4⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) .skip) (.splitX2 (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 2) .skip)))
private theorem c_71 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (802816) (638976) (16384) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leafQ3 5)) .skip) (.splitX2 (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 4) .skip) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨15,-5⟩ 3) .skip)))
private theorem c_72 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (835584) (638976) (16384) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX3 t_71 t_72
private theorem c_73 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (819200) (638976) (32768) (16384) t_73 = true := combine_splitX3 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitX2 t_70 t_73
private theorem c_74 : checkTwoVarTree true (983040) (360448) (65536) (32768) (819200) (638976) (32768) (16384) t_74 = true := combine_splitX2 (by decide) c_70 c_73
private def t_75 : TwoVarTree := .splitY2 t_69 t_74
private theorem c_75 : checkTwoVarTree true (983040) (327680) (65536) (65536) (819200) (638976) (32768) (16384) t_75 = true := combine_splitY2 (by decide) c_69 c_74
private def t_76 : TwoVarTree := .splitY3 t_68 t_75
private theorem c_76 : checkTwoVarTree true (983040) (327680) (65536) (65536) (819200) (622592) (32768) (32768) t_76 = true := combine_splitY3 (by decide) c_68 c_75
private def t_77 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨105,-73⟩ 4))) .skip) .skip) (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) .skip)) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) .skip) .skip))) .skip))
private theorem c_77 : checkTwoVarTree true (983040) (294912) (65536) (32768) (884736) (606208) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 3) .skip)) (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip))) (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 3) .skip)) (.splitX2 .skip (.splitX3 (.leafQ3 3) .skip)))) .skip)
private theorem c_78 : checkTwoVarTree true (950272) (360448) (32768) (32768) (884736) (606208) (32768) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3)) .skip) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨15,-4⟩ 3) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 5) .skip) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 3) .skip))) .skip)
private theorem c_79 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (884736) (606208) (32768) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitX2 t_78 t_79
private theorem c_80 : checkTwoVarTree true (983040) (360448) (65536) (32768) (884736) (606208) (32768) (16384) t_80 = true := combine_splitX2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := .splitY2 t_77 t_80
private theorem c_81 : checkTwoVarTree true (983040) (327680) (65536) (65536) (884736) (606208) (32768) (16384) t_81 = true := combine_splitY2 (by decide) c_77 c_80
private def t_82 : TwoVarTree := .skip
private theorem c_82 : checkTwoVarTree true (983040) (327680) (65536) (65536) (884736) (638976) (32768) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitY3 t_81 t_82
private theorem c_83 : checkTwoVarTree true (983040) (327680) (65536) (65536) (884736) (622592) (32768) (32768) t_83 = true := combine_splitY3 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitX3 t_76 t_83
private theorem c_84 : checkTwoVarTree true (983040) (327680) (65536) (65536) (851968) (622592) (65536) (32768) t_84 = true := combine_splitX3 (by decide) c_76 c_83
private def t_85 : TwoVarTree := .splitX2 t_61 t_84
private theorem c_85 : checkTwoVarTree true (917504) (327680) (131072) (65536) (851968) (622592) (65536) (32768) t_85 = true := combine_splitX2 (by decide) c_61 c_84
private def t_86 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨12,-9⟩ 6) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨12,-9⟩ 3))))
private theorem c_86 : checkTwoVarTree true (851968) (458752) (65536) (65536) (819200) (606208) (32768) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip)) (.splitX2 .skip (.splitX3 (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨6,-5⟩ 3) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨101,-78⟩ 3) (.splitX2 .skip (.splitX3 (.leafQ3 2) .skip)))))))
private theorem c_87 : checkTwoVarTree true (851968) (458752) (65536) (65536) (819200) (638976) (32768) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitY3 t_86 t_87
private theorem c_88 : checkTwoVarTree true (851968) (458752) (65536) (65536) (819200) (622592) (32768) (32768) t_88 = true := combine_splitY3 (by decide) c_86 c_87
private def t_89 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨105,-73⟩ 3)) (.splitX2 .skip (.splitX3 (.leafQ3 3) .skip))) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨13,9⟩ ⟨0,0⟩ ⟨176,0⟩ 5)))) .skip))) .skip)
private theorem c_89 : checkTwoVarTree true (851968) (458752) (65536) (65536) (884736) (622592) (32768) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitX3 t_88 t_89
private theorem c_90 : checkTwoVarTree true (851968) (458752) (65536) (65536) (851968) (622592) (65536) (32768) t_90 = true := combine_splitX3 (by decide) c_88 c_89
private def t_91 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨80,0⟩ ⟨7,-3⟩ ⟨0,0⟩ 3)) .skip)
private theorem c_91 : checkTwoVarTree true (983040) (425984) (65536) (32768) (819200) (606208) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨14,7⟩ ⟨176,0⟩ ⟨0,0⟩ 5) (.leaf ⟨12,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.leaf ⟨12,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2)))
private theorem c_92 : checkTwoVarTree true (950272) (491520) (32768) (32768) (802816) (606208) (16384) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨13,7⟩ ⟨160,0⟩ ⟨0,0⟩ 4) .skip)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.splitX3 (.leaf ⟨13,7⟩ ⟨160,0⟩ ⟨0,0⟩ 2) (.leaf ⟨13,7⟩ ⟨160,0⟩ ⟨0,0⟩ 3)) .skip)))
private theorem c_93 : checkTwoVarTree true (950272) (491520) (32768) (32768) (835584) (606208) (16384) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX3 t_92 t_93
private theorem c_94 : checkTwoVarTree true (950272) (491520) (32768) (32768) (819200) (606208) (32768) (16384) t_94 = true := combine_splitX3 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .skip
private theorem c_95 : checkTwoVarTree true (1015808) (491520) (32768) (32768) (819200) (606208) (32768) (16384) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitX2 t_94 t_95
private theorem c_96 : checkTwoVarTree true (983040) (491520) (65536) (32768) (819200) (606208) (32768) (16384) t_96 = true := combine_splitX2 (by decide) c_94 c_95
private def t_97 : TwoVarTree := .splitY2 t_91 t_96
private theorem c_97 : checkTwoVarTree true (983040) (458752) (65536) (65536) (819200) (606208) (32768) (16384) t_97 = true := combine_splitY2 (by decide) c_91 c_96
private def t_98 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨80,0⟩ ⟨7,-3⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨12,-9⟩ 3) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 3) .skip)) (.splitX2 (.splitX3 (.leafQ3 3) .skip) (.splitX3 (.leafQ3 4) .skip))))) .skip)
private theorem c_98 : checkTwoVarTree true (983040) (425984) (65536) (32768) (819200) (638976) (32768) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨13,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨13,7⟩ ⟨160,0⟩ ⟨0,0⟩ 3) .skip)))
private theorem c_99 : checkTwoVarTree true (950272) (491520) (32768) (32768) (802816) (638976) (16384) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.splitX3 (.leaf ⟨13,7⟩ ⟨160,0⟩ ⟨0,0⟩ 3) (.leafQ3 3)) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) .skip) .skip) (.splitX2 (.splitX3 (.leafQ3 3) .skip) .skip)))
private theorem c_100 : checkTwoVarTree true (950272) (491520) (32768) (32768) (835584) (638976) (16384) (16384) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitX3 t_99 t_100
private theorem c_101 : checkTwoVarTree true (950272) (491520) (32768) (32768) (819200) (638976) (32768) (16384) t_101 = true := combine_splitX3 (by decide) c_99 c_100
private def t_102 : TwoVarTree := .skip
private theorem c_102 : checkTwoVarTree true (1015808) (491520) (32768) (32768) (819200) (638976) (32768) (16384) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitX2 t_101 t_102
private theorem c_103 : checkTwoVarTree true (983040) (491520) (65536) (32768) (819200) (638976) (32768) (16384) t_103 = true := combine_splitX2 (by decide) c_101 c_102
private def t_104 : TwoVarTree := .splitY2 t_98 t_103
private theorem c_104 : checkTwoVarTree true (983040) (458752) (65536) (65536) (819200) (638976) (32768) (16384) t_104 = true := combine_splitY2 (by decide) c_98 c_103
private def t_105 : TwoVarTree := .splitY3 t_97 t_104
private theorem c_105 : checkTwoVarTree true (983040) (458752) (65536) (65536) (819200) (622592) (32768) (32768) t_105 = true := combine_splitY3 (by decide) c_97 c_104
private def t_106 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨105,-73⟩ 3) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) .skip)) (.splitX2 (.splitX3 (.leafQ3 3) .skip) (.splitX3 (.leaf ⟨7,3⟩ ⟨112,0⟩ ⟨0,0⟩ 7) .skip))) (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 3) .skip)) (.splitX2 (.splitX3 (.leafQ3 3) .skip) (.splitX3 (.leafQ3 4) .skip)))) .skip) .skip)
private theorem c_106 : checkTwoVarTree true (983040) (425984) (65536) (32768) (884736) (606208) (32768) (16384) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨13,7⟩ ⟨128,0⟩ ⟨0,0⟩ 6) .skip) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) .skip) .skip) (.splitX2 (.splitX3 (.leafQ3 3) .skip) .skip))) .skip) .skip)
private theorem c_107 : checkTwoVarTree true (983040) (491520) (65536) (32768) (884736) (606208) (32768) (16384) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := .splitY2 t_106 t_107
private theorem c_108 : checkTwoVarTree true (983040) (458752) (65536) (65536) (884736) (606208) (32768) (16384) t_108 = true := combine_splitY2 (by decide) c_106 c_107
private def t_109 : TwoVarTree := .skip
private theorem c_109 : checkTwoVarTree true (983040) (458752) (65536) (65536) (884736) (638976) (32768) (16384) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitY3 t_108 t_109
private theorem c_110 : checkTwoVarTree true (983040) (458752) (65536) (65536) (884736) (622592) (32768) (32768) t_110 = true := combine_splitY3 (by decide) c_108 c_109
private def t_111 : TwoVarTree := .splitX3 t_105 t_110
private theorem c_111 : checkTwoVarTree true (983040) (458752) (65536) (65536) (851968) (622592) (65536) (32768) t_111 = true := combine_splitX3 (by decide) c_105 c_110
private def t_112 : TwoVarTree := .splitX2 t_90 t_111
private theorem c_112 : checkTwoVarTree true (917504) (458752) (131072) (65536) (851968) (622592) (65536) (32768) t_112 = true := combine_splitX2 (by decide) c_90 c_111
private def t_113 : TwoVarTree := .splitY2 t_85 t_112
private theorem c_113 : checkTwoVarTree true (917504) (393216) (131072) (131072) (851968) (622592) (65536) (32768) t_113 = true := combine_splitY2 (by decide) c_85 c_112
private def t_114 : TwoVarTree := .splitY3 t_60 t_113
private theorem c_114 : checkTwoVarTree true (917504) (393216) (131072) (131072) (851968) (589824) (65536) (65536) t_114 = true := combine_splitY3 (by decide) c_60 c_113
private def t_115 : TwoVarTree := .skip
private theorem c_115 : checkTwoVarTree true (917504) (393216) (131072) (131072) (983040) (589824) (65536) (65536) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := .splitX3 t_114 t_115
private theorem c_116 : checkTwoVarTree true (917504) (393216) (131072) (131072) (917504) (589824) (131072) (65536) t_116 = true := combine_splitX3 (by decide) c_114 c_115
private def t_117 : TwoVarTree := .splitX2 t_1 t_116
private theorem c_117 : checkTwoVarTree true (786432) (393216) (262144) (131072) (917504) (589824) (131072) (65536) t_117 = true := combine_splitX2 (by decide) c_1 c_116
private def t_118 : TwoVarTree := .splitY2 t_0 t_117
private theorem c_118 : checkTwoVarTree true (786432) (262144) (262144) (262144) (917504) (589824) (131072) (65536) t_118 = true := combine_splitY2 (by decide) c_0 c_117
private def t_119 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip .skip) (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip .skip)) (.splitY2 .skip (.splitX2 .skip .skip))) .skip))) .skip) .skip))
private theorem c_119 : checkTwoVarTree true (786432) (131072) (262144) (131072) (917504) (720896) (131072) (65536) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := .skip
private theorem c_120 : checkTwoVarTree true (655360) (393216) (131072) (131072) (917504) (720896) (131072) (65536) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := .skip
private theorem c_121 : checkTwoVarTree true (851968) (327680) (65536) (65536) (851968) (688128) (65536) (32768) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) .skip) (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) .skip))) .skip))
private theorem c_122 : checkTwoVarTree true (983040) (294912) (65536) (32768) (819200) (671744) (32768) (16384) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨6,-5⟩ 3) .skip) (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leafQ3 4)) .skip) (.splitX2 (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨14,-5⟩ 2) .skip))) .skip))
private theorem c_123 : checkTwoVarTree true (983040) (360448) (65536) (32768) (819200) (671744) (32768) (16384) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := .splitY2 t_122 t_123
private theorem c_124 : checkTwoVarTree true (983040) (327680) (65536) (65536) (819200) (671744) (32768) (16384) t_124 = true := combine_splitY2 (by decide) c_122 c_123
private def t_125 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) .skip) .skip)) .skip) .skip)) (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 5)) (.splitX2 .skip (.splitX3 (.leafQ3 2) .skip))) .skip) .skip) (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 2) .skip)) .skip) .skip)))
private theorem c_125 : checkTwoVarTree true (983040) (327680) (65536) (65536) (819200) (704512) (32768) (16384) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := .splitY3 t_124 t_125
private theorem c_126 : checkTwoVarTree true (983040) (327680) (65536) (65536) (819200) (688128) (32768) (32768) t_126 = true := combine_splitY3 (by decide) c_124 c_125
private def t_127 : TwoVarTree := .skip
private theorem c_127 : checkTwoVarTree true (983040) (327680) (65536) (65536) (884736) (688128) (32768) (32768) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := .splitX3 t_126 t_127
private theorem c_128 : checkTwoVarTree true (983040) (327680) (65536) (65536) (851968) (688128) (65536) (32768) t_128 = true := combine_splitX3 (by decide) c_126 c_127
private def t_129 : TwoVarTree := .splitX2 t_121 t_128
private theorem c_129 : checkTwoVarTree true (917504) (327680) (131072) (65536) (851968) (688128) (65536) (32768) t_129 = true := combine_splitX2 (by decide) c_121 c_128
private def t_130 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip)) (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨80,0⟩ ⟨0,0⟩ ⟨6,-5⟩ 4) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨98,-83⟩ 4) (.splitX2 .skip (.leaf ⟨80,0⟩ ⟨0,0⟩ ⟨98,-83⟩ 4)))) .skip))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leafQ3 4))) .skip) .skip)))) .skip)
private theorem c_130 : checkTwoVarTree true (851968) (458752) (65536) (65536) (851968) (688128) (65536) (32768) t_130 = true := by decide +kernel
private def t_131 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨6,-5⟩ 4) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨13,7⟩ ⟨160,0⟩ ⟨0,0⟩ 4) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-3⟩ 6) .skip))) .skip) .skip))
private theorem c_131 : checkTwoVarTree true (983040) (458752) (65536) (65536) (819200) (671744) (32768) (16384) t_131 = true := by decide +kernel
private def t_132 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 2) .skip)) (.splitX2 (.leafQ3 6) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 4))) .skip) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-3⟩ 4) .skip)) .skip) .skip) .skip))
private theorem c_132 : checkTwoVarTree true (983040) (458752) (65536) (65536) (819200) (704512) (32768) (16384) t_132 = true := by decide +kernel
private def t_133 : TwoVarTree := .splitY3 t_131 t_132
private theorem c_133 : checkTwoVarTree true (983040) (458752) (65536) (65536) (819200) (688128) (32768) (32768) t_133 = true := combine_splitY3 (by decide) c_131 c_132
private def t_134 : TwoVarTree := .skip
private theorem c_134 : checkTwoVarTree true (983040) (458752) (65536) (65536) (884736) (688128) (32768) (32768) t_134 = true := by decide +kernel
private def t_135 : TwoVarTree := .splitX3 t_133 t_134
private theorem c_135 : checkTwoVarTree true (983040) (458752) (65536) (65536) (851968) (688128) (65536) (32768) t_135 = true := combine_splitX3 (by decide) c_133 c_134
private def t_136 : TwoVarTree := .splitX2 t_130 t_135
private theorem c_136 : checkTwoVarTree true (917504) (458752) (131072) (65536) (851968) (688128) (65536) (32768) t_136 = true := combine_splitX2 (by decide) c_130 c_135
private def t_137 : TwoVarTree := .splitY2 t_129 t_136
private theorem c_137 : checkTwoVarTree true (917504) (393216) (131072) (131072) (851968) (688128) (65536) (32768) t_137 = true := combine_splitY2 (by decide) c_129 c_136
private def t_138 : TwoVarTree := .skip
private theorem c_138 : checkTwoVarTree true (917504) (393216) (131072) (131072) (851968) (753664) (65536) (32768) t_138 = true := by decide +kernel
private def t_139 : TwoVarTree := .splitY3 t_137 t_138
private theorem c_139 : checkTwoVarTree true (917504) (393216) (131072) (131072) (851968) (720896) (65536) (65536) t_139 = true := combine_splitY3 (by decide) c_137 c_138
private def t_140 : TwoVarTree := .skip
private theorem c_140 : checkTwoVarTree true (917504) (393216) (131072) (131072) (983040) (720896) (65536) (65536) t_140 = true := by decide +kernel
private def t_141 : TwoVarTree := .splitX3 t_139 t_140
private theorem c_141 : checkTwoVarTree true (917504) (393216) (131072) (131072) (917504) (720896) (131072) (65536) t_141 = true := combine_splitX3 (by decide) c_139 c_140
private def t_142 : TwoVarTree := .splitX2 t_120 t_141
private theorem c_142 : checkTwoVarTree true (786432) (393216) (262144) (131072) (917504) (720896) (131072) (65536) t_142 = true := combine_splitX2 (by decide) c_120 c_141
private def t_143 : TwoVarTree := .splitY2 t_119 t_142
private theorem c_143 : checkTwoVarTree true (786432) (262144) (262144) (262144) (917504) (720896) (131072) (65536) t_143 = true := combine_splitY2 (by decide) c_119 c_142
private def t_144 : TwoVarTree := .splitY3 t_118 t_143
private theorem c_144 : checkTwoVarTree true (786432) (262144) (262144) (262144) (917504) (655360) (131072) (131072) t_144 = true := combine_splitY3 (by decide) c_118 c_143

def s3_tree_181 : TwoVarTree := t_144
theorem s3_cert_181 : checkTwoVarTree true (786432) (262144) (262144) (262144) (917504) (655360) (131072) (131072) s3_tree_181 = true := c_144

end DualSmale
