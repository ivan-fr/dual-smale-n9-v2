import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨99,82⟩ ⟨0,0⟩ ⟨128,0⟩ 6) .skip) .skip))) .skip) .skip))
private theorem c_0 : checkTwoVarTree true (655360) (589824) (131072) (65536) (851968) (688128) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨11,9⟩ ⟨0,0⟩ ⟨32,0⟩ 5) .skip) .skip))) .skip) .skip)
private theorem c_1 : checkTwoVarTree true (589824) (720896) (65536) (65536) (851968) (688128) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 5))) (.splitY2 (.leaf ⟨83,71⟩ ⟨1,0⟩ ⟨176,0⟩ 2) (.splitX2 (.leafQ3 2) (.leafQ3 3)))) .skip))
private theorem c_2 : checkTwoVarTree true (720896) (688128) (65536) (32768) (819200) (671744) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.leafQ3 3) (.leafQ3 4))) .skip)
private theorem c_3 : checkTwoVarTree true (688128) (753664) (32768) (32768) (819200) (671744) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leafQ3 4) .skip)) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 3) .skip))) .skip)
private theorem c_4 : checkTwoVarTree true (753664) (753664) (32768) (32768) (819200) (671744) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (720896) (753664) (65536) (32768) (819200) (671744) (32768) (16384) t_5 = true := combine_splitX2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitY2 t_2 t_5
private theorem c_6 : checkTwoVarTree true (720896) (720896) (65536) (65536) (819200) (671744) (32768) (16384) t_6 = true := combine_splitY2 (by decide) c_2 c_5
private def t_7 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leaf ⟨6,5⟩ ⟨0,0⟩ ⟨112,0⟩ 3)) .skip) .skip)) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨6,5⟩ ⟨0,0⟩ ⟨112,0⟩ 3) .skip) .skip) (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨7,-1⟩ ⟨128,-8⟩ 5) (.splitX2 (.leafQ3 2) .skip)) .skip) .skip)))
private theorem c_7 : checkTwoVarTree true (720896) (720896) (65536) (65536) (819200) (704512) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (720896) (720896) (65536) (65536) (819200) (688128) (32768) (32768) t_8 = true := combine_splitY3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .skip
private theorem c_9 : checkTwoVarTree true (720896) (720896) (65536) (65536) (884736) (688128) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX3 t_8 t_9
private theorem c_10 : checkTwoVarTree true (720896) (720896) (65536) (65536) (851968) (688128) (65536) (32768) t_10 = true := combine_splitX3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitX2 t_1 t_10
private theorem c_11 : checkTwoVarTree true (655360) (720896) (131072) (65536) (851968) (688128) (65536) (32768) t_11 = true := combine_splitX2 (by decide) c_1 c_10
private def t_12 : TwoVarTree := .splitY2 t_0 t_11
private theorem c_12 : checkTwoVarTree true (655360) (655360) (131072) (131072) (851968) (688128) (65536) (32768) t_12 = true := combine_splitY2 (by decide) c_0 c_11
private def t_13 : TwoVarTree := .skip
private theorem c_13 : checkTwoVarTree true (655360) (655360) (131072) (131072) (851968) (753664) (65536) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY3 t_12 t_13
private theorem c_14 : checkTwoVarTree true (655360) (655360) (131072) (131072) (851968) (720896) (65536) (65536) t_14 = true := combine_splitY3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .skip
private theorem c_15 : checkTwoVarTree true (655360) (655360) (131072) (131072) (983040) (720896) (65536) (65536) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX3 t_14 t_15
private theorem c_16 : checkTwoVarTree true (655360) (655360) (131072) (131072) (917504) (720896) (131072) (65536) t_16 = true := combine_splitX3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨53,-50⟩ 2)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨92,-89⟩ 3)) .skip)
private theorem c_17 : checkTwoVarTree true (819200) (557056) (32768) (32768) (819200) (671744) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨19,-17⟩ 4) (.splitX3 (.leafQ3 3) (.leafQ3 3))) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨33,-29⟩ 4) (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 2)))
private theorem c_18 : checkTwoVarTree true (884736) (557056) (32768) (32768) (802816) (663552) (16384) (8192) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨22,-19⟩ 3) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leaf ⟨0,0⟩ ⟨176,-16⟩ ⟨7,-2⟩ 3)))
private theorem c_19 : checkTwoVarTree true (884736) (557056) (32768) (32768) (802816) (679936) (16384) (8192) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY3 t_18 t_19
private theorem c_20 : checkTwoVarTree true (884736) (557056) (32768) (32768) (802816) (671744) (16384) (16384) t_20 = true := combine_splitY3 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .skip
private theorem c_21 : checkTwoVarTree true (884736) (557056) (32768) (32768) (835584) (671744) (16384) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (884736) (557056) (32768) (32768) (819200) (671744) (32768) (16384) t_22 = true := combine_splitX3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitX2 t_17 t_22
private theorem c_23 : checkTwoVarTree true (851968) (557056) (65536) (32768) (819200) (671744) (32768) (16384) t_23 = true := combine_splitX2 (by decide) c_17 c_22
private def t_24 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨53,-48⟩ 4)) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨78,-71⟩ 3) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_24 : checkTwoVarTree true (819200) (622592) (32768) (32768) (802816) (663552) (16384) (8192) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨94,-87⟩ 3) (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_25 : checkTwoVarTree true (819200) (622592) (32768) (32768) (802816) (679936) (16384) (8192) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (819200) (622592) (32768) (32768) (802816) (671744) (16384) (16384) t_26 = true := combine_splitY3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .skip
private theorem c_27 : checkTwoVarTree true (819200) (622592) (32768) (32768) (835584) (671744) (16384) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX3 t_26 t_27
private theorem c_28 : checkTwoVarTree true (819200) (622592) (32768) (32768) (819200) (671744) (32768) (16384) t_28 = true := combine_splitX3 (by decide) c_26 c_27
private def t_29 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) .skip) .skip) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) .skip) .skip)) .skip)
private theorem c_29 : checkTwoVarTree true (884736) (622592) (32768) (32768) (819200) (671744) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (851968) (622592) (65536) (32768) (819200) (671744) (32768) (16384) t_30 = true := combine_splitX2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitY2 t_23 t_30
private theorem c_31 : checkTwoVarTree true (851968) (589824) (65536) (65536) (819200) (671744) (32768) (16384) t_31 = true := combine_splitY2 (by decide) c_23 c_30
private def t_32 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨15,3⟩ ⟨160,0⟩ 4)) (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨11,-2⟩ 3))) .skip) .skip)) (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 3))) .skip) .skip) (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 5) .skip) .skip) .skip) .skip)))
private theorem c_32 : checkTwoVarTree true (851968) (589824) (65536) (65536) (819200) (704512) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY3 t_31 t_32
private theorem c_33 : checkTwoVarTree true (851968) (589824) (65536) (65536) (819200) (688128) (32768) (32768) t_33 = true := combine_splitY3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .skip
private theorem c_34 : checkTwoVarTree true (851968) (589824) (65536) (65536) (884736) (688128) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX3 t_33 t_34
private theorem c_35 : checkTwoVarTree true (851968) (589824) (65536) (65536) (851968) (688128) (65536) (32768) t_35 = true := combine_splitX3 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .skip
private theorem c_36 : checkTwoVarTree true (983040) (589824) (65536) (65536) (851968) (688128) (65536) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX2 t_35 t_36
private theorem c_37 : checkTwoVarTree true (917504) (589824) (131072) (65536) (851968) (688128) (65536) (32768) t_37 = true := combine_splitX2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨49,41⟩ ⟨64,0⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨1,0⟩ 3) .skip))) .skip) .skip) .skip) (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.leafQ3 3) .skip)) .skip) .skip) .skip) .skip)) .skip) .skip)
private theorem c_38 : checkTwoVarTree true (917504) (720896) (131072) (65536) (851968) (688128) (65536) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (917504) (655360) (131072) (131072) (851968) (688128) (65536) (32768) t_39 = true := combine_splitY2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .skip
private theorem c_40 : checkTwoVarTree true (917504) (655360) (131072) (131072) (851968) (753664) (65536) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY3 t_39 t_40
private theorem c_41 : checkTwoVarTree true (917504) (655360) (131072) (131072) (851968) (720896) (65536) (65536) t_41 = true := combine_splitY3 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .skip
private theorem c_42 : checkTwoVarTree true (917504) (655360) (131072) (131072) (983040) (720896) (65536) (65536) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX3 t_41 t_42
private theorem c_43 : checkTwoVarTree true (917504) (655360) (131072) (131072) (917504) (720896) (131072) (65536) t_43 = true := combine_splitX3 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitX2 t_16 t_43
private theorem c_44 : checkTwoVarTree true (786432) (655360) (262144) (131072) (917504) (720896) (131072) (65536) t_44 = true := combine_splitX2 (by decide) c_16 c_43

def s3_tree_391 : TwoVarTree := t_44
theorem s3_cert_391 : checkTwoVarTree true (786432) (655360) (262144) (131072) (917504) (720896) (131072) (65536) s3_tree_391 = true := c_44

end DualSmale
