import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 .skip (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) .skip) (.splitX3 (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) .skip)) (.splitY3 .skip (.splitX2 (.splitX3 (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) .skip) (.splitX3 (.splitY2 (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip)) .skip) .skip) .skip))))) .skip))
private theorem c_0 : checkTwoVarTree true (655360) (917504) (131072) (131072) (786432) (131072) (262144) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.leaf ⟨176,0⟩ ⟨9,-13⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨116,0⟩ ⟨8,-13⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨52,77⟩ ⟨32,0⟩ ⟨0,0⟩ 1) (.leaf ⟨88,16⟩ ⟨35,-38⟩ ⟨0,0⟩ 3))) (.leaf ⟨128,0⟩ ⟨45,-70⟩ ⟨0,0⟩ 5)) (.splitX2 (.splitY3 (.leaf ⟨128,-16⟩ ⟨22,-45⟩ ⟨0,0⟩ 1) (.leaf ⟨128,-16⟩ ⟨57,-125⟩ ⟨0,0⟩ 4)) (.leaf ⟨64,0⟩ ⟨27,-58⟩ ⟨0,0⟩ 2)))))
private theorem c_1 : checkTwoVarTree true (589824) (851968) (65536) (65536) (655360) (393216) (131072) (131072) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨85,-96⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.splitX2 (.leaf ⟨128,0⟩ ⟨67,-109⟩ ⟨0,0⟩ 2) .skip))) .skip)
private theorem c_2 : checkTwoVarTree true (720896) (851968) (65536) (65536) (655360) (393216) (131072) (131072) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (655360) (851968) (131072) (65536) (655360) (393216) (131072) (131072) t_3 = true := combine_splitX2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))
private theorem c_4 : checkTwoVarTree true (589824) (819200) (65536) (32768) (851968) (327680) (65536) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨128,-8⟩ ⟨14,-25⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX3 (.leaf ⟨128,0⟩ ⟨75,-104⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6)) .skip)))
private theorem c_5 : checkTwoVarTree true (589824) (884736) (65536) (32768) (851968) (327680) (65536) (65536) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (589824) (851968) (65536) (65536) (851968) (327680) (65536) (65536) t_6 = true := combine_splitY2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨83,-97⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨5,6⟩ ⟨96,0⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨83,-97⟩ ⟨0,0⟩ 3))) .skip) .skip) .skip)
private theorem c_7 : checkTwoVarTree true (720896) (851968) (65536) (65536) (851968) (327680) (65536) (65536) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (655360) (851968) (131072) (65536) (851968) (327680) (65536) (65536) t_8 = true := combine_splitX2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨128,0⟩ ⟨8,-13⟩ ⟨0,0⟩ 3) (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))))
private theorem c_9 : checkTwoVarTree true (589824) (851968) (65536) (65536) (950272) (294912) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY3 .skip (.splitY2 (.splitX2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨61,-19⟩ 3) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX3 (.splitY3 .skip (.splitY2 (.leafQ3 3) .skip)) .skip))))
private theorem c_10 : checkTwoVarTree true (589824) (851968) (65536) (65536) (1015808) (294912) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (589824) (851968) (65536) (65536) (983040) (294912) (65536) (32768) t_11 = true := combine_splitX3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY3 .skip (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨32,0⟩ ⟨21,-24⟩ ⟨0,0⟩ 2)) .skip))) .skip) (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨128,0⟩ ⟨83,-97⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨32,0⟩ ⟨21,-24⟩ ⟨0,0⟩ 2)) .skip) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨22,31⟩ ⟨64,0⟩ ⟨0,0⟩ 6)) .skip))) .skip)) .skip)
private theorem c_12 : checkTwoVarTree true (720896) (851968) (65536) (65536) (950272) (294912) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY3 .skip (.splitY2 (.splitX2 (.splitX3 (.splitY3 .skip (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) .skip)) .skip) .skip) .skip))
private theorem c_13 : checkTwoVarTree true (720896) (851968) (65536) (65536) (1015808) (294912) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX3 t_12 t_13
private theorem c_14 : checkTwoVarTree true (720896) (851968) (65536) (65536) (983040) (294912) (65536) (32768) t_14 = true := combine_splitX3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitX2 t_11 t_14
private theorem c_15 : checkTwoVarTree true (655360) (851968) (131072) (65536) (983040) (294912) (65536) (32768) t_15 = true := combine_splitX2 (by decide) c_11 c_14
private def t_16 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨200,-4⟩ ⟨0,0⟩ ⟨6,-3⟩ 4) (.leaf ⟨176,0⟩ ⟨9,-12⟩ ⟨0,0⟩ 5)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨176,0⟩ ⟨17,-27⟩ ⟨13,-5⟩ 4)) (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨22,0⟩ ⟨9,-13⟩ ⟨0,0⟩ 3) .skip) .skip) (.splitY2 (.splitX2 (.leaf ⟨21,0⟩ ⟨9,-13⟩ ⟨0,0⟩ 4) .skip) .skip)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨128,0⟩ ⟨33,-46⟩ ⟨0,0⟩ 4) .skip)))))
private theorem c_16 : checkTwoVarTree true (589824) (851968) (65536) (65536) (950272) (344064) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨7,-3⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨7,-3⟩ 3)))
private theorem c_17 : checkTwoVarTree true (589824) (819200) (65536) (32768) (950272) (376832) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨36,-4⟩ ⟨3,-6⟩ ⟨0,0⟩ 2) (.leaf ⟨200,0⟩ ⟨33,-55⟩ ⟨13,-6⟩ 4)) (.splitY3 (.leaf ⟨176,0⟩ ⟨17,-27⟩ ⟨26,-11⟩ 6) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨23,-10⟩ 3))) (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨104,-8⟩ ⟨41,-70⟩ ⟨0,0⟩ 5) .skip) .skip) (.splitY2 (.splitX2 (.leafQ3 3) .skip) .skip)) (.splitY3 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,-5⟩ 2) .skip) (.splitY2 (.splitX2 (.leafQ3 2) .skip) .skip))))
private theorem c_18 : checkTwoVarTree true (589824) (884736) (65536) (32768) (950272) (376832) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (589824) (851968) (65536) (65536) (950272) (376832) (32768) (16384) t_19 = true := combine_splitY2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitY3 t_16 t_19
private theorem c_20 : checkTwoVarTree true (589824) (851968) (65536) (65536) (950272) (360448) (32768) (32768) t_20 = true := combine_splitY3 (by decide) c_16 c_19
private def t_21 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨15,5⟩ ⟨0,0⟩ ⟨128,0⟩ 2) .skip) (.splitX3 (.leaf ⟨15,5⟩ ⟨0,0⟩ ⟨128,0⟩ 4) .skip)) (.splitX2 (.splitX3 (.leaf ⟨15,5⟩ ⟨0,0⟩ ⟨128,0⟩ 3) .skip) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.splitY2 (.leafQ3 3) .skip)) .skip))) (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨12,5⟩ ⟨0,0⟩ ⟨176,0⟩ 2) .skip)) (.splitX2 (.splitX3 (.leaf ⟨12,5⟩ ⟨0,0⟩ ⟨176,0⟩ 2) .skip) (.splitX3 (.leaf ⟨14,5⟩ ⟨0,0⟩ ⟨128,0⟩ 2) .skip))))
private theorem c_21 : checkTwoVarTree true (589824) (851968) (65536) (65536) (1015808) (360448) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (589824) (851968) (65536) (65536) (983040) (360448) (65536) (32768) t_22 = true := combine_splitX3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨128,0⟩ ⟨83,-97⟩ ⟨0,0⟩ 3) .skip) (.splitY2 (.leaf ⟨128,0⟩ ⟨83,-97⟩ ⟨0,0⟩ 3) .skip)) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨32,0⟩ ⟨21,-24⟩ ⟨0,0⟩ 2)) .skip) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨32,0⟩ ⟨21,-24⟩ ⟨0,0⟩ 2)) .skip))) .skip)
private theorem c_23 : checkTwoVarTree true (720896) (819200) (65536) (32768) (950272) (344064) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨128,0⟩ ⟨83,-97⟩ ⟨0,0⟩ 4) .skip) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leafQ3 5) (.leafQ3 2))) .skip))
private theorem c_24 : checkTwoVarTree true (688128) (819200) (32768) (32768) (933888) (376832) (16384) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 2))) .skip) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 5)) .skip))
private theorem c_25 : checkTwoVarTree true (688128) (819200) (32768) (32768) (966656) (376832) (16384) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (688128) (819200) (32768) (32768) (950272) (376832) (32768) (16384) t_26 = true := combine_splitX3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .skip
private theorem c_27 : checkTwoVarTree true (753664) (819200) (32768) (32768) (950272) (376832) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (720896) (819200) (65536) (32768) (950272) (376832) (32768) (16384) t_28 = true := combine_splitX2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitY3 t_23 t_28
private theorem c_29 : checkTwoVarTree true (720896) (819200) (65536) (32768) (950272) (360448) (32768) (32768) t_29 = true := combine_splitY3 (by decide) c_23 c_28
private def t_30 : TwoVarTree := .skip
private theorem c_30 : checkTwoVarTree true (720896) (884736) (65536) (32768) (950272) (360448) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitY2 t_29 t_30
private theorem c_31 : checkTwoVarTree true (720896) (851968) (65536) (65536) (950272) (360448) (32768) (32768) t_31 = true := combine_splitY2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨15,5⟩ ⟨0,0⟩ ⟨128,0⟩ 3) .skip) (.splitY2 (.leaf ⟨0,0⟩ ⟨13,-8⟩ ⟨128,0⟩ 4) .skip)) .skip) .skip) .skip) (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨13,-7⟩ ⟨128,0⟩ 3) .skip) .skip) .skip) .skip) .skip))
private theorem c_32 : checkTwoVarTree true (720896) (851968) (65536) (65536) (1015808) (360448) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX3 t_31 t_32
private theorem c_33 : checkTwoVarTree true (720896) (851968) (65536) (65536) (983040) (360448) (65536) (32768) t_33 = true := combine_splitX3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitX2 t_22 t_33
private theorem c_34 : checkTwoVarTree true (655360) (851968) (131072) (65536) (983040) (360448) (65536) (32768) t_34 = true := combine_splitX2 (by decide) c_22 c_33
private def t_35 : TwoVarTree := .splitY3 t_15 t_34
private theorem c_35 : checkTwoVarTree true (655360) (851968) (131072) (65536) (983040) (327680) (65536) (65536) t_35 = true := combine_splitY3 (by decide) c_15 c_34
private def t_36 : TwoVarTree := .splitX3 t_8 t_35
private theorem c_36 : checkTwoVarTree true (655360) (851968) (131072) (65536) (917504) (327680) (131072) (65536) t_36 = true := combine_splitX3 (by decide) c_8 c_35
private def t_37 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨124,-2⟩ ⟨15,-25⟩ ⟨0,0⟩ 3) (.leaf ⟨46,65⟩ ⟨12,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨144,-24⟩ ⟨32,-73⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨128,0⟩ ⟨61,-113⟩ ⟨0,0⟩ 2) .skip)))
private theorem c_37 : checkTwoVarTree true (589824) (851968) (65536) (65536) (819200) (425984) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨160,-8⟩ ⟨7,-12⟩ ⟨0,0⟩ 1) (.leaf ⟨76,0⟩ ⟨0,0⟩ ⟨13,-7⟩ 2)) (.splitX3 (.leaf ⟨176,-16⟩ ⟨7,-11⟩ ⟨0,0⟩ 1) (.leaf ⟨144,0⟩ ⟨7,-11⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨36,-4⟩ ⟨5,-11⟩ ⟨0,0⟩ 1) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨38,-21⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨64,-111⟩ ⟨0,0⟩ 3) .skip) .skip)))
private theorem c_38 : checkTwoVarTree true (589824) (851968) (65536) (65536) (884736) (409600) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨33,-2⟩ ⟨0,0⟩ ⟨11,-7⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨73,-41⟩ 3)) (.splitX3 (.leaf ⟨92,125⟩ ⟨38,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨184,-8⟩ ⟨0,0⟩ ⟨45,-24⟩ 3) (.splitY2 (.leaf ⟨32,0⟩ ⟨7,-10⟩ ⟨0,0⟩ 4) (.leaf ⟨144,-24⟩ ⟨35,-67⟩ ⟨0,0⟩ 2)))))
private theorem c_39 : checkTwoVarTree true (589824) (819200) (65536) (32768) (884736) (442368) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX3 (.leaf ⟨43,70⟩ ⟨48,0⟩ ⟨0,0⟩ 6) (.splitY3 (.splitY2 (.leaf ⟨160,-16⟩ ⟨37,-70⟩ ⟨0,0⟩ 6) (.splitX2 (.leafQ3 2) (.leafQ3 4))) (.splitY2 (.leaf ⟨115,57⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.splitX2 (.leafQ3 2) (.leafQ3 3)))))
private theorem c_40 : checkTwoVarTree true (557056) (884736) (32768) (32768) (884736) (442368) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨65,-110⟩ ⟨0,0⟩ 3) (.splitY3 (.splitY2 (.leaf ⟨128,0⟩ ⟨56,-115⟩ ⟨0,0⟩ 3) .skip) (.splitY2 (.leaf ⟨128,0⟩ ⟨57,-115⟩ ⟨0,0⟩ 4) .skip)))
private theorem c_41 : checkTwoVarTree true (622592) (884736) (32768) (32768) (884736) (442368) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (589824) (884736) (65536) (32768) (884736) (442368) (32768) (16384) t_42 = true := combine_splitX2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitY2 t_39 t_42
private theorem c_43 : checkTwoVarTree true (589824) (851968) (65536) (65536) (884736) (442368) (32768) (16384) t_43 = true := combine_splitY2 (by decide) c_39 c_42
private def t_44 : TwoVarTree := .splitY3 t_38 t_43
private theorem c_44 : checkTwoVarTree true (589824) (851968) (65536) (65536) (884736) (425984) (32768) (32768) t_44 = true := combine_splitY3 (by decide) c_38 c_43
private def t_45 : TwoVarTree := .splitX3 t_37 t_44
private theorem c_45 : checkTwoVarTree true (589824) (851968) (65536) (65536) (851968) (425984) (65536) (32768) t_45 = true := combine_splitX3 (by decide) c_37 c_44
private def t_46 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨128,0⟩ ⟨73,-105⟩ ⟨0,0⟩ 1) (.splitY3 (.splitX2 (.leaf ⟨128,-8⟩ ⟨8,-11⟩ ⟨0,0⟩ 2) (.leaf ⟨5,6⟩ ⟨112,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨128,0⟩ ⟨77,-102⟩ ⟨0,0⟩ 1) (.splitY3 (.splitX2 (.leaf ⟨128,-8⟩ ⟨16,-21⟩ ⟨0,0⟩ 1) (.leaf ⟨5,6⟩ ⟨112,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨56,-8⟩ ⟨7,-11⟩ ⟨0,0⟩ 2) (.leaf ⟨5,6⟩ ⟨112,0⟩ ⟨0,0⟩ 2)))))) .skip) .skip) .skip)
private theorem c_46 : checkTwoVarTree true (720896) (851968) (65536) (65536) (851968) (425984) (65536) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX2 t_45 t_46
private theorem c_47 : checkTwoVarTree true (655360) (851968) (131072) (65536) (851968) (425984) (65536) (32768) t_47 = true := combine_splitX2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨62,-8⟩ ⟨11,-23⟩ ⟨0,0⟩ 1) (.splitY3 (.leaf ⟨124,-14⟩ ⟨23,-45⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨136,4⟩ ⟨28,-44⟩ ⟨12,-9⟩ 2) (.leaf ⟨83,133⟩ ⟨96,0⟩ ⟨0,0⟩ 2)))) (.leaf ⟨97,129⟩ ⟨76,0⟩ ⟨0,0⟩ 7))
private theorem c_48 : checkTwoVarTree true (589824) (819200) (65536) (32768) (819200) (475136) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨130,-12⟩ ⟨37,-74⟩ ⟨0,0⟩ 2) (.leaf ⟨87,140⟩ ⟨128,2⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitY2 (.leaf ⟨128,0⟩ ⟨39,-72⟩ ⟨0,0⟩ 7) (.leaf ⟨77,121⟩ ⟨112,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨105,67⟩ ⟨0,0⟩ ⟨112,0⟩ 2) (.splitX2 (.leafQ3 3) (.leaf ⟨77,119⟩ ⟨128,0⟩ ⟨0,0⟩ 1)))))
private theorem c_49 : checkTwoVarTree true (557056) (819200) (32768) (32768) (819200) (507904) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitX3 (.leaf ⟨39,51⟩ ⟨38,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨77,102⟩ ⟨76,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨102,133⟩ ⟨112,0⟩ ⟨0,0⟩ 3) (.leaf ⟨77,103⟩ ⟨104,0⟩ ⟨0,0⟩ 2))))
private theorem c_50 : checkTwoVarTree true (622592) (819200) (32768) (32768) (819200) (507904) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitX2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (589824) (819200) (65536) (32768) (819200) (507904) (32768) (16384) t_51 = true := combine_splitX2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitY3 t_48 t_51
private theorem c_52 : checkTwoVarTree true (589824) (819200) (65536) (32768) (819200) (491520) (32768) (32768) t_52 = true := combine_splitY3 (by decide) c_48 c_51
private def t_53 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨152,-20⟩ ⟨50,-107⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨27,42⟩ ⟨46,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨37,57⟩ ⟨62,0⟩ ⟨0,0⟩ 3) (.leaf ⟨64,0⟩ ⟨20,-61⟩ ⟨0,0⟩ 4)))) (.splitX2 (.leaf ⟨19,54⟩ ⟨64,0⟩ ⟨0,0⟩ 7) (.leaf ⟨128,0⟩ ⟨37,-123⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX2 (.leaf ⟨56,-16⟩ ⟨61,-168⟩ ⟨0,0⟩ 7) .skip) .skip))
private theorem c_53 : checkTwoVarTree true (589824) (884736) (65536) (32768) (819200) (491520) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitY2 t_52 t_53
private theorem c_54 : checkTwoVarTree true (589824) (851968) (65536) (65536) (819200) (491520) (32768) (32768) t_54 = true := combine_splitY2 (by decide) c_52 c_53
private def t_55 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨72,0⟩ ⟨0,0⟩ ⟨35,-23⟩ 2) (.leaf ⟨72,45⟩ ⟨0,0⟩ ⟨64,2⟩ 3)) (.splitY3 (.leaf ⟨114,59⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.splitY2 (.leafQ3 3) (.leafQ3 3))))
private theorem c_55 : checkTwoVarTree true (557056) (819200) (32768) (32768) (884736) (475136) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨58,-4⟩ ⟨13,-20⟩ ⟨0,0⟩ 7) (.splitY2 (.leaf ⟨121,161⟩ ⟨96,0⟩ ⟨0,0⟩ 4) (.leaf ⟨81,110⟩ ⟨80,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitY2 (.leaf ⟨172,-20⟩ ⟨0,0⟩ ⟨65,-45⟩ 5) (.splitX2 (.leafQ3 3) (.leaf ⟨112,-16⟩ ⟨63,-112⟩ ⟨0,0⟩ 2))) (.leaf ⟨113,60⟩ ⟨0,0⟩ ⟨128,0⟩ 3)))
private theorem c_56 : checkTwoVarTree true (622592) (819200) (32768) (32768) (884736) (475136) (32768) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitX2 t_55 t_56
private theorem c_57 : checkTwoVarTree true (589824) (819200) (65536) (32768) (884736) (475136) (32768) (16384) t_57 = true := combine_splitX2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨168,-16⟩ ⟨55,-105⟩ ⟨0,0⟩ 5) (.splitX2 (.leafQ3 4) (.leaf ⟨104,-16⟩ ⟨63,-145⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 4)) (.splitX2 (.leafQ3 3) (.leaf ⟨24,-4⟩ ⟨15,-35⟩ ⟨0,0⟩ 4))))
private theorem c_58 : checkTwoVarTree true (557056) (884736) (32768) (32768) (868352) (475136) (16384) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨114,59⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_59 : checkTwoVarTree true (557056) (884736) (32768) (32768) (901120) (475136) (16384) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (557056) (884736) (32768) (32768) (884736) (475136) (32768) (16384) t_60 = true := combine_splitX3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨64,0⟩ ⟨27,-58⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) .skip) (.splitY2 (.splitX2 (.leafQ3 3) .skip) .skip)))
private theorem c_61 : checkTwoVarTree true (622592) (884736) (32768) (32768) (884736) (475136) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX2 t_60 t_61
private theorem c_62 : checkTwoVarTree true (589824) (884736) (65536) (32768) (884736) (475136) (32768) (16384) t_62 = true := combine_splitX2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .splitY2 t_57 t_62
private theorem c_63 : checkTwoVarTree true (589824) (851968) (65536) (65536) (884736) (475136) (32768) (16384) t_63 = true := combine_splitY2 (by decide) c_57 c_62
private def t_64 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨111,64⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨79,47⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitY3 (.splitY2 .skip (.leafQ3 3)) (.leafQ3 4)))
private theorem c_64 : checkTwoVarTree true (557056) (819200) (32768) (32768) (884736) (507904) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨11,14⟩ ⟨10,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leafQ3 5) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_65 : checkTwoVarTree true (622592) (819200) (32768) (32768) (868352) (499712) (16384) (8192) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 6)) (.splitX2 (.leafQ3 3) (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 8)))
private theorem c_66 : checkTwoVarTree true (622592) (819200) (32768) (32768) (868352) (516096) (16384) (8192) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY3 t_65 t_66
private theorem c_67 : checkTwoVarTree true (622592) (819200) (32768) (32768) (868352) (507904) (16384) (16384) t_67 = true := combine_splitY3 (by decide) c_65 c_66
private def t_68 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨56,31⟩ ⟨0,0⟩ ⟨64,0⟩ 3) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.leafQ3 5) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_68 : checkTwoVarTree true (622592) (819200) (32768) (32768) (901120) (507904) (16384) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitX3 t_67 t_68
private theorem c_69 : checkTwoVarTree true (622592) (819200) (32768) (32768) (884736) (507904) (32768) (16384) t_69 = true := combine_splitX3 (by decide) c_67 c_68
private def t_70 : TwoVarTree := .splitX2 t_64 t_69
private theorem c_70 : checkTwoVarTree true (589824) (819200) (65536) (32768) (884736) (507904) (32768) (16384) t_70 = true := combine_splitX2 (by decide) c_64 c_69
private def t_71 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_71 : checkTwoVarTree true (557056) (884736) (32768) (32768) (868352) (507904) (16384) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.leaf ⟨49,28⟩ ⟨0,0⟩ ⟨128,0⟩ 5))
private theorem c_72 : checkTwoVarTree true (557056) (884736) (32768) (32768) (901120) (507904) (16384) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX3 t_71 t_72
private theorem c_73 : checkTwoVarTree true (557056) (884736) (32768) (32768) (884736) (507904) (32768) (16384) t_73 = true := combine_splitX3 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨56,-16⟩ ⟨53,-149⟩ ⟨0,0⟩ 6) .skip) .skip) (.splitY2 (.splitX2 (.leafQ3 4) .skip) .skip)) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) .skip) .skip) (.splitY2 (.splitX2 (.leafQ3 2) .skip) .skip)))
private theorem c_74 : checkTwoVarTree true (622592) (884736) (32768) (32768) (884736) (507904) (32768) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX2 t_73 t_74
private theorem c_75 : checkTwoVarTree true (589824) (884736) (65536) (32768) (884736) (507904) (32768) (16384) t_75 = true := combine_splitX2 (by decide) c_73 c_74
private def t_76 : TwoVarTree := .splitY2 t_70 t_75
private theorem c_76 : checkTwoVarTree true (589824) (851968) (65536) (65536) (884736) (507904) (32768) (16384) t_76 = true := combine_splitY2 (by decide) c_70 c_75
private def t_77 : TwoVarTree := .splitY3 t_63 t_76
private theorem c_77 : checkTwoVarTree true (589824) (851968) (65536) (65536) (884736) (491520) (32768) (32768) t_77 = true := combine_splitY3 (by decide) c_63 c_76
private def t_78 : TwoVarTree := .splitX3 t_54 t_77
private theorem c_78 : checkTwoVarTree true (589824) (851968) (65536) (65536) (851968) (491520) (65536) (32768) t_78 = true := combine_splitX3 (by decide) c_54 c_77
private def t_79 : TwoVarTree := (.splitY2 (.leaf ⟨128,0⟩ ⟨64,-111⟩ ⟨0,0⟩ 3) .skip)
private theorem c_79 : checkTwoVarTree true (688128) (819200) (32768) (32768) (819200) (491520) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨41,49⟩ ⟨24,0⟩ ⟨0,0⟩ 1) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨41,49⟩ ⟨24,0⟩ ⟨0,0⟩ 2) (.leaf ⟨5,6⟩ ⟨112,0⟩ ⟨0,0⟩ 1))) .skip) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨41,49⟩ ⟨24,0⟩ ⟨0,0⟩ 2) (.leaf ⟨5,6⟩ ⟨112,0⟩ ⟨0,0⟩ 2)) .skip) (.splitY2 (.splitX2 (.leaf ⟨41,49⟩ ⟨32,0⟩ ⟨0,0⟩ 3) (.leaf ⟨5,6⟩ ⟨112,0⟩ ⟨0,0⟩ 3)) .skip)))
private theorem c_80 : checkTwoVarTree true (688128) (819200) (32768) (32768) (884736) (475136) (32768) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨41,49⟩ ⟨32,0⟩ ⟨0,0⟩ 2) (.leaf ⟨5,6⟩ ⟨112,0⟩ ⟨0,0⟩ 2)) .skip) (.splitY2 (.splitX2 (.leaf ⟨41,49⟩ ⟨48,0⟩ ⟨0,0⟩ 2) (.leaf ⟨5,6⟩ ⟨112,0⟩ ⟨0,0⟩ 2)) .skip))
private theorem c_81 : checkTwoVarTree true (688128) (819200) (32768) (32768) (868352) (507904) (16384) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 2))) .skip) (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 2))) .skip))
private theorem c_82 : checkTwoVarTree true (688128) (819200) (32768) (32768) (901120) (507904) (16384) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitX3 t_81 t_82
private theorem c_83 : checkTwoVarTree true (688128) (819200) (32768) (32768) (884736) (507904) (32768) (16384) t_83 = true := combine_splitX3 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitY3 t_80 t_83
private theorem c_84 : checkTwoVarTree true (688128) (819200) (32768) (32768) (884736) (491520) (32768) (32768) t_84 = true := combine_splitY3 (by decide) c_80 c_83
private def t_85 : TwoVarTree := .splitX3 t_79 t_84
private theorem c_85 : checkTwoVarTree true (688128) (819200) (32768) (32768) (851968) (491520) (65536) (32768) t_85 = true := combine_splitX3 (by decide) c_79 c_84
private def t_86 : TwoVarTree := .skip
private theorem c_86 : checkTwoVarTree true (753664) (819200) (32768) (32768) (851968) (491520) (65536) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitX2 t_85 t_86
private theorem c_87 : checkTwoVarTree true (720896) (819200) (65536) (32768) (851968) (491520) (65536) (32768) t_87 = true := combine_splitX2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := .skip
private theorem c_88 : checkTwoVarTree true (720896) (884736) (65536) (32768) (851968) (491520) (65536) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitY2 t_87 t_88
private theorem c_89 : checkTwoVarTree true (720896) (851968) (65536) (65536) (851968) (491520) (65536) (32768) t_89 = true := combine_splitY2 (by decide) c_87 c_88
private def t_90 : TwoVarTree := .splitX2 t_78 t_89
private theorem c_90 : checkTwoVarTree true (655360) (851968) (131072) (65536) (851968) (491520) (65536) (32768) t_90 = true := combine_splitX2 (by decide) c_78 c_89
private def t_91 : TwoVarTree := .splitY3 t_47 t_90
private theorem c_91 : checkTwoVarTree true (655360) (851968) (131072) (65536) (851968) (458752) (65536) (65536) t_91 = true := combine_splitY3 (by decide) c_47 c_90
private def t_92 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨23,-11⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨116,-51⟩ 2)) (.splitX3 (.splitY3 (.leaf ⟨80,-4⟩ ⟨0,0⟩ ⟨6,-3⟩ 4) (.splitY2 (.leaf ⟨200,0⟩ ⟨0,0⟩ ⟨25,-12⟩ 3) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨21,-12⟩ 2))) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨59,-25⟩ 2)))
private theorem c_92 : checkTwoVarTree true (589824) (819200) (65536) (32768) (950272) (409600) (32768) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨76,-37⟩ 3) (.splitY2 (.leafQ3 4) (.leaf ⟨117,52⟩ ⟨0,0⟩ ⟨128,0⟩ 2))) (.splitY3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_93 : checkTwoVarTree true (557056) (884736) (32768) (32768) (950272) (409600) (32768) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) .skip) (.splitY2 (.splitX2 (.leafQ3 2) .skip) .skip)) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) .skip) .skip) (.splitY2 (.leafQ3 3) .skip)))
private theorem c_94 : checkTwoVarTree true (622592) (884736) (32768) (32768) (950272) (409600) (32768) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitX2 t_93 t_94
private theorem c_95 : checkTwoVarTree true (589824) (884736) (65536) (32768) (950272) (409600) (32768) (16384) t_95 = true := combine_splitX2 (by decide) c_93 c_94
private def t_96 : TwoVarTree := .splitY2 t_92 t_95
private theorem c_96 : checkTwoVarTree true (589824) (851968) (65536) (65536) (950272) (409600) (32768) (16384) t_96 = true := combine_splitY2 (by decide) c_92 c_95
private def t_97 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨116,55⟩ ⟨0,0⟩ ⟨128,0⟩ 3) .skip) (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨41,-24⟩ 3) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨33,-20⟩ 4)) (.leaf ⟨7,3⟩ ⟨0,0⟩ ⟨112,0⟩ 4)))
private theorem c_97 : checkTwoVarTree true (589824) (819200) (65536) (32768) (950272) (442368) (32768) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.splitY2 (.leafQ3 3) (.leafQ3 3))) (.leaf ⟨7,3⟩ ⟨0,0⟩ ⟨112,0⟩ 3))
private theorem c_98 : checkTwoVarTree true (557056) (884736) (32768) (32768) (950272) (442368) (32768) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) .skip) .skip) (.splitY2 (.splitX2 (.leafQ3 2) .skip) .skip)) (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.splitY2 (.leafQ3 3) .skip)))
private theorem c_99 : checkTwoVarTree true (622592) (884736) (32768) (32768) (950272) (442368) (32768) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitX2 t_98 t_99
private theorem c_100 : checkTwoVarTree true (589824) (884736) (65536) (32768) (950272) (442368) (32768) (16384) t_100 = true := combine_splitX2 (by decide) c_98 c_99
private def t_101 : TwoVarTree := .splitY2 t_97 t_100
private theorem c_101 : checkTwoVarTree true (589824) (851968) (65536) (65536) (950272) (442368) (32768) (16384) t_101 = true := combine_splitY2 (by decide) c_97 c_100
private def t_102 : TwoVarTree := .splitY3 t_96 t_101
private theorem c_102 : checkTwoVarTree true (589824) (851968) (65536) (65536) (950272) (425984) (32768) (32768) t_102 = true := combine_splitY3 (by decide) c_96 c_101
private def t_103 : TwoVarTree := .skip
private theorem c_103 : checkTwoVarTree true (589824) (851968) (65536) (65536) (1015808) (425984) (32768) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitX3 t_102 t_103
private theorem c_104 : checkTwoVarTree true (589824) (851968) (65536) (65536) (983040) (425984) (65536) (32768) t_104 = true := combine_splitX3 (by decide) c_102 c_103
private def t_105 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leafQ3 3) (.leafQ3 2))) .skip) (.splitY2 (.splitX2 (.leaf ⟨64,0⟩ ⟨4,-5⟩ ⟨0,0⟩ 2) (.splitX3 (.leafQ3 3) (.leafQ3 2))) .skip))
private theorem c_105 : checkTwoVarTree true (688128) (819200) (32768) (32768) (933888) (409600) (16384) (16384) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) .skip) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) .skip))
private theorem c_106 : checkTwoVarTree true (688128) (819200) (32768) (32768) (966656) (409600) (16384) (16384) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitX3 t_105 t_106
private theorem c_107 : checkTwoVarTree true (688128) (819200) (32768) (32768) (950272) (409600) (32768) (16384) t_107 = true := combine_splitX3 (by decide) c_105 c_106
private def t_108 : TwoVarTree := .skip
private theorem c_108 : checkTwoVarTree true (753664) (819200) (32768) (32768) (950272) (409600) (32768) (16384) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitX2 t_107 t_108
private theorem c_109 : checkTwoVarTree true (720896) (819200) (65536) (32768) (950272) (409600) (32768) (16384) t_109 = true := combine_splitX2 (by decide) c_107 c_108
private def t_110 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) (.splitX3 (.leafQ3 2) (.leafQ3 2))) .skip) (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 2))) .skip)) (.splitY3 (.splitY2 (.leaf ⟨7,3⟩ ⟨0,0⟩ ⟨112,0⟩ 3) .skip) (.splitY2 (.leaf ⟨0,0⟩ ⟨7,-3⟩ ⟨96,0⟩ 2) .skip))) .skip)
private theorem c_110 : checkTwoVarTree true (720896) (819200) (65536) (32768) (950272) (442368) (32768) (16384) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitY3 t_109 t_110
private theorem c_111 : checkTwoVarTree true (720896) (819200) (65536) (32768) (950272) (425984) (32768) (32768) t_111 = true := combine_splitY3 (by decide) c_109 c_110
private def t_112 : TwoVarTree := .skip
private theorem c_112 : checkTwoVarTree true (720896) (884736) (65536) (32768) (950272) (425984) (32768) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitY2 t_111 t_112
private theorem c_113 : checkTwoVarTree true (720896) (851968) (65536) (65536) (950272) (425984) (32768) (32768) t_113 = true := combine_splitY2 (by decide) c_111 c_112
private def t_114 : TwoVarTree := .skip
private theorem c_114 : checkTwoVarTree true (720896) (851968) (65536) (65536) (1015808) (425984) (32768) (32768) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := .splitX3 t_113 t_114
private theorem c_115 : checkTwoVarTree true (720896) (851968) (65536) (65536) (983040) (425984) (65536) (32768) t_115 = true := combine_splitX3 (by decide) c_113 c_114
private def t_116 : TwoVarTree := .splitX2 t_104 t_115
private theorem c_116 : checkTwoVarTree true (655360) (851968) (131072) (65536) (983040) (425984) (65536) (32768) t_116 = true := combine_splitX2 (by decide) c_104 c_115
private def t_117 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨57,29⟩ ⟨0,0⟩ ⟨64,0⟩ 3) .skip) (.splitX3 (.leaf ⟨57,29⟩ ⟨0,0⟩ ⟨64,0⟩ 3) .skip)) (.splitX2 (.splitX3 (.leaf ⟨85,43⟩ ⟨0,0⟩ ⟨128,0⟩ 4) .skip) (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) .skip) .skip) (.splitY2 (.leafQ3 4) .skip)) .skip))) (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨14,7⟩ ⟨0,0⟩ ⟨144,0⟩ 3) .skip) .skip)) (.splitX2 (.splitX3 (.leaf ⟨13,7⟩ ⟨0,0⟩ ⟨160,0⟩ 3) .skip) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) .skip) .skip) .skip)))) .skip)
private theorem c_117 : checkTwoVarTree true (589824) (851968) (65536) (65536) (983040) (491520) (65536) (32768) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 4)) .skip) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) .skip)) .skip) .skip) .skip) (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) .skip) .skip) .skip) .skip) .skip)) .skip)
private theorem c_118 : checkTwoVarTree true (720896) (851968) (65536) (65536) (983040) (491520) (65536) (32768) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := .splitX2 t_117 t_118
private theorem c_119 : checkTwoVarTree true (655360) (851968) (131072) (65536) (983040) (491520) (65536) (32768) t_119 = true := combine_splitX2 (by decide) c_117 c_118
private def t_120 : TwoVarTree := .splitY3 t_116 t_119
private theorem c_120 : checkTwoVarTree true (655360) (851968) (131072) (65536) (983040) (458752) (65536) (65536) t_120 = true := combine_splitY3 (by decide) c_116 c_119
private def t_121 : TwoVarTree := .splitX3 t_91 t_120
private theorem c_121 : checkTwoVarTree true (655360) (851968) (131072) (65536) (917504) (458752) (131072) (65536) t_121 = true := combine_splitX3 (by decide) c_91 c_120
private def t_122 : TwoVarTree := .splitY3 t_36 t_121
private theorem c_122 : checkTwoVarTree true (655360) (851968) (131072) (65536) (917504) (393216) (131072) (131072) t_122 = true := combine_splitY3 (by decide) c_36 c_121
private def t_123 : TwoVarTree := .splitX3 t_3 t_122
private theorem c_123 : checkTwoVarTree true (655360) (851968) (131072) (65536) (786432) (393216) (262144) (131072) t_123 = true := combine_splitX3 (by decide) c_3 c_122
private def t_124 : TwoVarTree := .skip
private theorem c_124 : checkTwoVarTree true (655360) (983040) (131072) (65536) (786432) (393216) (262144) (131072) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := .splitY2 t_123 t_124
private theorem c_125 : checkTwoVarTree true (655360) (917504) (131072) (131072) (786432) (393216) (262144) (131072) t_125 = true := combine_splitY2 (by decide) c_123 c_124
private def t_126 : TwoVarTree := .splitY3 t_0 t_125
private theorem c_126 : checkTwoVarTree true (655360) (917504) (131072) (131072) (786432) (262144) (262144) (262144) t_126 = true := combine_splitY3 (by decide) c_0 c_125
private def t_127 : TwoVarTree := .skip
private theorem c_127 : checkTwoVarTree true (917504) (917504) (131072) (131072) (786432) (262144) (262144) (262144) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := .splitX2 t_126 t_127
private theorem c_128 : checkTwoVarTree true (786432) (917504) (262144) (131072) (786432) (262144) (262144) (262144) t_128 = true := combine_splitX2 (by decide) c_126 c_127

def s3_tree_325 : TwoVarTree := t_128
theorem s3_cert_325 : checkTwoVarTree true (786432) (917504) (262144) (131072) (786432) (262144) (262144) (262144) s3_tree_325 = true := c_128

end DualSmale
