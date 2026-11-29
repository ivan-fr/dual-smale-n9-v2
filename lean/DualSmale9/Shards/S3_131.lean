import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (393216) (589824) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 .skip (.splitY2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))))
private theorem c_1 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (327680) (720896) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leafQ3 4))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leafQ3 3))))))))
private theorem c_2 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (327680) (720896) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (327680) (720896) (65536) (65536) t_3 = true := combine_splitX2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨-29,-41⟩ ⟨0,0⟩ 3)))) (.splitY3 .skip (.splitX3 (.leaf ⟨96,4⟩ ⟨-59,-143⟩ ⟨0,0⟩ 6) (.splitX2 (.leaf ⟨128,0⟩ ⟨-17,-127⟩ ⟨0,0⟩ 4) (.leaf ⟨-45,98⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))))
private theorem c_4 : checkTwoVarTree true (-229376) (950272) (32768) (32768) (327680) (720896) (65536) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨-53,102⟩ ⟨128,8⟩ ⟨0,0⟩ 4) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨80,2⟩ ⟨-22,-51⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨-46,-71⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨-45,-70⟩ ⟨0,0⟩ 5)) (.leaf ⟨128,0⟩ ⟨-43,-73⟩ ⟨0,0⟩ 3)))) (.splitY3 .skip (.splitX3 (.leaf ⟨48,10⟩ ⟨-17,-83⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨112,-4⟩ ⟨-69,-116⟩ ⟨0,0⟩ 3) (.leaf ⟨-59,99⟩ ⟨144,8⟩ ⟨0,0⟩ 4)))))
private theorem c_5 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (327680) (720896) (65536) (65536) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (327680) (720896) (65536) (65536) t_6 = true := combine_splitX2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨72,0⟩ ⟨-81,-170⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨-14,-127⟩ ⟨0,0⟩ 3))) (.splitY3 .skip (.leaf ⟨-12,27⟩ ⟨102,2⟩ ⟨0,0⟩ 5))) (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨32,0⟩ ⟨-35,-89⟩ ⟨0,0⟩ 3) (.leaf ⟨-33,70⟩ ⟨128,0⟩ ⟨0,0⟩ 5))) (.splitY3 .skip (.splitX3 (.leaf ⟨-2,7⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-9,27⟩ ⟨88,0⟩ ⟨0,0⟩ 3)))))
private theorem c_7 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (327680) (720896) (65536) (65536) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (327680) (720896) (65536) (65536) t_8 = true := combine_splitY2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨-10,25⟩ ⟨38,2⟩ ⟨0,0⟩ 7) (.splitY3 (.leaf ⟨-69,132⟩ ⟨136,16⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨64,2⟩ ⟨-29,-65⟩ ⟨0,0⟩ 5) (.leafQ3 4))))) (.splitY3 .skip (.splitX3 (.leaf ⟨-36,59⟩ ⟨144,30⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨-48,79⟩ ⟨128,16⟩ ⟨0,0⟩ 4) (.leaf ⟨-43,86⟩ ⟨144,12⟩ ⟨0,0⟩ 4)))))
private theorem c_9 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (327680) (720896) (65536) (65536) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨64,0⟩ ⟨-25,-59⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨-17,49⟩ ⟨62,2⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨-30,99⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leafQ3 3))))) (.splitY3 .skip (.splitX3 (.leaf ⟨-10,47⟩ ⟨154,-8⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨96,2⟩ ⟨-53,-154⟩ ⟨0,0⟩ 4) (.leaf ⟨40,-8⟩ ⟨-37,-76⟩ ⟨0,0⟩ 5)))))
private theorem c_10 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (327680) (720896) (65536) (65536) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (327680) (720896) (65536) (65536) t_11 = true := combine_splitX2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨-7,27⟩ ⟨116,0⟩ ⟨0,0⟩ 3) (.leaf ⟨80,-16⟩ ⟨-91,-155⟩ ⟨0,0⟩ 8))) (.splitY3 .skip (.leaf ⟨-2,7⟩ ⟨34,0⟩ ⟨0,0⟩ 7))) (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨-1,7⟩ ⟨46,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-10,47⟩ ⟨136,-8⟩ ⟨0,0⟩ 8))) (.splitY3 .skip (.leaf ⟨-1,7⟩ ⟨47,0⟩ ⟨0,0⟩ 4))))
private theorem c_12 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (327680) (720896) (65536) (65536) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (327680) (720896) (65536) (65536) t_13 = true := combine_splitY2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitX2 t_8 t_13
private theorem c_14 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (327680) (720896) (65536) (65536) t_14 = true := combine_splitX2 (by decide) c_8 c_13
private def t_15 : TwoVarTree := .splitY2 t_3 t_14
private theorem c_15 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (327680) (720896) (65536) (65536) t_15 = true := combine_splitY2 (by decide) c_3 c_14
private def t_16 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))
private theorem c_16 : checkTwoVarTree true (-196608) (819200) (65536) (32768) (458752) (688128) (65536) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨128,0⟩ ⟨-15,-27⟩ ⟨0,0⟩ 5) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨9,18⟩ ⟨0,0⟩ ⟨64,0⟩ 4))))))
private theorem c_17 : checkTwoVarTree true (-196608) (884736) (65536) (32768) (458752) (688128) (65536) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitY2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (458752) (688128) (65536) (32768) t_18 = true := combine_splitY2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨-12,-29⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨23,61⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.leaf ⟨19,36⟩ ⟨0,0⟩ ⟨128,0⟩ 3))) (.splitX3 (.leaf ⟨128,0⟩ ⟨-9,-30⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨47,-119⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨46,-119⟩ 3)))))))
private theorem c_19 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (458752) (688128) (65536) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (458752) (688128) (65536) (32768) t_20 = true := combine_splitX2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨-23,-49⟩ ⟨0,0⟩ 3)
private theorem c_21 : checkTwoVarTree true (-229376) (950272) (32768) (32768) (425984) (688128) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨69,0⟩ ⟨-16,-25⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨-27,-41⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨-26,-43⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leafQ3 6))) (.splitY3 (.leaf ⟨94,0⟩ ⟨-29,-49⟩ ⟨0,0⟩ 2) (.leaf ⟨30,-2⟩ ⟨-12,-17⟩ ⟨0,0⟩ 5))))
private theorem c_22 : checkTwoVarTree true (-229376) (950272) (32768) (32768) (491520) (688128) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX3 t_21 t_22
private theorem c_23 : checkTwoVarTree true (-229376) (950272) (32768) (32768) (458752) (688128) (65536) (32768) t_23 = true := combine_splitX3 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨-26,-47⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨128,0⟩ ⟨-24,-47⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨128,0⟩ ⟨-23,-45⟩ ⟨0,0⟩ 5) (.leafQ3 5)))))
private theorem c_24 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (458752) (688128) (65536) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (458752) (688128) (65536) (32768) t_25 = true := combine_splitX2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨128,-24⟩ ⟨-88,-123⟩ ⟨0,0⟩ 2) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨-15,127⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-68,127⟩ ⟨128,-16⟩ ⟨16,20⟩ 2)) (.leaf ⟨-12,127⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨-60,113⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitX3 (.leaf ⟨-20,49⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨56,1⟩ ⟨-34,-70⟩ ⟨0,0⟩ 2) (.leaf ⟨112,-8⟩ ⟨-76,-127⟩ ⟨0,0⟩ 2))))
private theorem c_26 : checkTwoVarTree true (-229376) (1015808) (32768) (32768) (458752) (688128) (65536) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨72,2⟩ ⟨-31,-78⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨-63,123⟩ ⟨128,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨-53,-107⟩ ⟨0,0⟩ 4))) (.leaf ⟨128,0⟩ ⟨-59,-113⟩ ⟨0,0⟩ 4))
private theorem c_27 : checkTwoVarTree true (-163840) (1015808) (32768) (32768) (458752) (688128) (65536) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (458752) (688128) (65536) (32768) t_28 = true := combine_splitX2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitY2 t_25 t_28
private theorem c_29 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (458752) (688128) (65536) (32768) t_29 = true := combine_splitY2 (by decide) c_25 c_28
private def t_30 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_30 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (425984) (688128) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨128,0⟩ ⟨-19,-47⟩ ⟨0,0⟩ 4) (.leafQ3 3))) (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-37,135⟩ ⟨128,-4⟩ ⟨0,0⟩ 4)) (.splitY3 (.leafQ3 5) (.leafQ3 3)))))
private theorem c_31 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (491520) (688128) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX3 t_30 t_31
private theorem c_32 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (458752) (688128) (65536) (32768) t_32 = true := combine_splitX3 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨112,0⟩ ⟨-52,-133⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨68,-4⟩ ⟨-33,-59⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨-47,-120⟩ ⟨0,0⟩ 4))) (.leaf ⟨128,0⟩ ⟨-49,-118⟩ ⟨0,0⟩ 4))
private theorem c_33 : checkTwoVarTree true (-98304) (1015808) (32768) (32768) (458752) (688128) (65536) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨-31,76⟩ ⟨128,12⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨-23,54⟩ ⟨64,6⟩ ⟨0,0⟩ 4) (.leaf ⟨112,-8⟩ ⟨-50,-123⟩ ⟨0,0⟩ 4))) (.splitX3 (.leaf ⟨-9,41⟩ ⟨108,4⟩ ⟨0,0⟩ 2) (.leaf ⟨-30,75⟩ ⟨128,12⟩ ⟨0,0⟩ 5)))
private theorem c_34 : checkTwoVarTree true (-32768) (1015808) (32768) (32768) (458752) (688128) (65536) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (458752) (688128) (65536) (32768) t_35 = true := combine_splitX2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitY2 t_32 t_35
private theorem c_36 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (458752) (688128) (65536) (32768) t_36 = true := combine_splitY2 (by decide) c_32 c_35
private def t_37 : TwoVarTree := .splitX2 t_29 t_36
private theorem c_37 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (458752) (688128) (65536) (32768) t_37 = true := combine_splitX2 (by decide) c_29 c_36
private def t_38 : TwoVarTree := .splitY2 t_20 t_37
private theorem c_38 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (458752) (688128) (65536) (32768) t_38 = true := combine_splitY2 (by decide) c_20 c_37
private def t_39 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_39 : checkTwoVarTree true (-196608) (819200) (65536) (32768) (425984) (737280) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨-17,-25⟩ ⟨0,0⟩ 4) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY2 (.leaf ⟨15,48⟩ ⟨10,-14⟩ ⟨128,-8⟩ 3) (.leafQ3 4))) (.leaf ⟨128,0⟩ ⟨-29,-44⟩ ⟨0,0⟩ 4))) (.splitX3 (.leaf ⟨128,0⟩ ⟨-16,-27⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨128,0⟩ ⟨-15,-27⟩ ⟨0,0⟩ 3) (.leaf ⟨15,38⟩ ⟨0,0⟩ ⟨128,0⟩ 4))))
private theorem c_40 : checkTwoVarTree true (-196608) (884736) (65536) (32768) (425984) (737280) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY2 t_39 t_40
private theorem c_41 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (425984) (737280) (32768) (16384) t_41 = true := combine_splitY2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨17,95⟩ ⟨0,0⟩ ⟨160,0⟩ 2) (.leaf ⟨10,39⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨23,-126⟩ 2) (.leaf ⟨14,39⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) .skip)
private theorem c_42 : checkTwoVarTree true (-196608) (819200) (65536) (32768) (425984) (770048) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨5,19⟩ ⟨0,0⟩ ⟨64,0⟩ 5) (.leafQ3 4)) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 3)))
private theorem c_43 : checkTwoVarTree true (-229376) (884736) (32768) (32768) (425984) (770048) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨11,39⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leafQ3 3)) (.splitY3 (.leafQ3 5) (.leafQ3 3)))
private theorem c_44 : checkTwoVarTree true (-163840) (884736) (32768) (32768) (425984) (770048) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitX2 t_43 t_44
private theorem c_45 : checkTwoVarTree true (-196608) (884736) (65536) (32768) (425984) (770048) (32768) (16384) t_45 = true := combine_splitX2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitY2 t_42 t_45
private theorem c_46 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (425984) (770048) (32768) (16384) t_46 = true := combine_splitY2 (by decide) c_42 c_45
private def t_47 : TwoVarTree := .splitY3 t_41 t_46
private theorem c_47 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (425984) (753664) (32768) (32768) t_47 = true := combine_splitY3 (by decide) c_41 c_46
private def t_48 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨11,34⟩ ⟨0,0⟩ ⟨96,0⟩ 4) (.splitY2 .skip (.leaf ⟨6,19⟩ ⟨0,0⟩ ⟨64,0⟩ 4))) (.splitY3 (.splitY2 .skip (.leaf ⟨17,36⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.leaf ⟨17,37⟩ ⟨0,0⟩ ⟨128,0⟩ 5))) .skip)
private theorem c_48 : checkTwoVarTree true (-196608) (819200) (65536) (32768) (491520) (737280) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨8,-31⟩ 2) (.leaf ⟨6,19⟩ ⟨0,0⟩ ⟨64,0⟩ 4)) (.splitY3 (.leaf ⟨17,37⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leafQ3 4)))
private theorem c_49 : checkTwoVarTree true (-229376) (884736) (32768) (32768) (491520) (737280) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨14,37⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY2 (.leafQ3 3) (.leafQ3 2))) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 3)))
private theorem c_50 : checkTwoVarTree true (-163840) (884736) (32768) (32768) (491520) (737280) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitX2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (-196608) (884736) (65536) (32768) (491520) (737280) (32768) (16384) t_51 = true := combine_splitX2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitY2 t_48 t_51
private theorem c_52 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (491520) (737280) (32768) (16384) t_52 = true := combine_splitY2 (by decide) c_48 c_51
private def t_53 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨12,39⟩ ⟨0,0⟩ ⟨128,0⟩ 5) .skip) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 2)) (.leafQ3 4)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 3))))
private theorem c_53 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (491520) (770048) (32768) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitY3 t_52 t_53
private theorem c_54 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (491520) (753664) (32768) (32768) t_54 = true := combine_splitY3 (by decide) c_52 c_53
private def t_55 : TwoVarTree := .splitX3 t_47 t_54
private theorem c_55 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (458752) (753664) (65536) (32768) t_55 = true := combine_splitX3 (by decide) c_47 c_54
private def t_56 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨128,0⟩ ⟨-13,-28⟩ ⟨0,0⟩ 2) (.splitY2 (.leafQ3 4) (.leafQ3 3)))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨31,-124⟩ 3)))))
private theorem c_56 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (425984) (737280) (32768) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .skip
private theorem c_57 : checkTwoVarTree true (-65536) (819200) (65536) (32768) (425984) (770048) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 3)) (.splitY3 (.leafQ3 4) (.leafQ3 2)))
private theorem c_58 : checkTwoVarTree true (-98304) (884736) (32768) (32768) (425984) (770048) (32768) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_59 : checkTwoVarTree true (-32768) (884736) (32768) (32768) (425984) (770048) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX2 t_58 t_59
private theorem c_60 : checkTwoVarTree true (-65536) (884736) (65536) (32768) (425984) (770048) (32768) (16384) t_60 = true := combine_splitX2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitY2 t_57 t_60
private theorem c_61 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (425984) (770048) (32768) (16384) t_61 = true := combine_splitY2 (by decide) c_57 c_60
private def t_62 : TwoVarTree := .splitY3 t_56 t_61
private theorem c_62 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (425984) (753664) (32768) (32768) t_62 = true := combine_splitY3 (by decide) c_56 c_61
private def t_63 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨7,19⟩ ⟨0,0⟩ ⟨64,0⟩ 4) (.leafQ3 4)) (.splitY3 (.leafQ3 4) (.leafQ3 3))) (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨39,-122⟩ 3) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2)))))
private theorem c_63 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (491520) (737280) (32768) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 6) (.leafQ3 3)) (.splitX3 (.leafQ3 4) (.leafQ3 2))))
private theorem c_64 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (491520) (770048) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitY3 t_63 t_64
private theorem c_65 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (491520) (753664) (32768) (32768) t_65 = true := combine_splitY3 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitX3 t_62 t_65
private theorem c_66 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (458752) (753664) (65536) (32768) t_66 = true := combine_splitX3 (by decide) c_62 c_65
private def t_67 : TwoVarTree := .splitX2 t_55 t_66
private theorem c_67 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (458752) (753664) (65536) (32768) t_67 = true := combine_splitX2 (by decide) c_55 c_66
private def t_68 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨-28,-41⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨-72,128⟩ ⟨128,-8⟩ ⟨27,26⟩ 4) (.leaf ⟨-31,63⟩ ⟨64,-4⟩ ⟨0,0⟩ 4))) (.splitX3 (.splitY2 (.leaf ⟨108,12⟩ ⟨-29,-67⟩ ⟨0,0⟩ 4) (.leaf ⟨152,0⟩ ⟨-72,-127⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitY2 (.leaf ⟨96,0⟩ ⟨-28,-51⟩ ⟨0,0⟩ 4) (.leaf ⟨-25,73⟩ ⟨64,-12⟩ ⟨0,0⟩ 3)) (.leafQ3 4))))
private theorem c_68 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (425984) (737280) (32768) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨-12,-127⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨52,0⟩ ⟨-39,-68⟩ ⟨0,0⟩ 2) (.leafQ3 3))) (.leaf ⟨-50,87⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨-12,30⟩ ⟨64,-5⟩ ⟨0,0⟩ 3)) (.leaf ⟨64,0⟩ ⟨-31,-56⟩ ⟨0,0⟩ 6))
private theorem c_69 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (425984) (737280) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitY2 t_68 t_69
private theorem c_70 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (425984) (737280) (32768) (16384) t_70 = true := combine_splitY2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2))) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 6)))
private theorem c_71 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (425984) (770048) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leafQ3 3) (.leaf ⟨-35,49⟩ ⟨128,16⟩ ⟨0,0⟩ 3)) (.splitY3 (.leafQ3 6) (.leafQ3 3))) (.splitX3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_72 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (425984) (770048) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (425984) (770048) (32768) (16384) t_73 = true := combine_splitY2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitY3 t_70 t_73
private theorem c_74 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (425984) (753664) (32768) (32768) t_74 = true := combine_splitY3 (by decide) c_70 c_73
private def t_75 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_75 : checkTwoVarTree true (-229376) (950272) (32768) (32768) (491520) (737280) (32768) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_76 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (491520) (737280) (32768) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitX2 t_75 t_76
private theorem c_77 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (491520) (737280) (32768) (16384) t_77 = true := combine_splitX2 (by decide) c_75 c_76
private def t_78 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leafQ3 5) (.leaf ⟨96,-8⟩ ⟨-79,-125⟩ ⟨0,0⟩ 4)) (.splitY3 (.splitY2 (.leafQ3 2) (.leaf ⟨-37,90⟩ ⟨128,-20⟩ ⟨0,0⟩ 6)) (.leafQ3 3))) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_78 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (491520) (737280) (32768) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitY2 t_77 t_78
private theorem c_79 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (491520) (737280) (32768) (16384) t_79 = true := combine_splitY2 (by decide) c_77 c_78
private def t_80 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 7) (.leafQ3 3)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_80 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (491520) (770048) (32768) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitY3 t_79 t_80
private theorem c_81 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (491520) (753664) (32768) (32768) t_81 = true := combine_splitY3 (by decide) c_79 c_80
private def t_82 : TwoVarTree := .splitX3 t_74 t_81
private theorem c_82 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (458752) (753664) (65536) (32768) t_82 = true := combine_splitX3 (by decide) c_74 c_81
private def t_83 : TwoVarTree := (.splitX3 (.leaf ⟨64,0⟩ ⟨-18,-39⟩ ⟨0,0⟩ 5) (.splitY3 (.splitY2 (.leaf ⟨108,8⟩ ⟨-24,-69⟩ ⟨0,0⟩ 5) (.leaf ⟨142,-18⟩ ⟨-68,-117⟩ ⟨0,0⟩ 4)) (.leafQ3 3)))
private theorem c_83 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (425984) (737280) (32768) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨-65,128⟩ ⟨128,16⟩ ⟨0,0⟩ 3) (.leaf ⟨126,-6⟩ ⟨-45,-121⟩ ⟨0,0⟩ 3)) (.leaf ⟨-28,85⟩ ⟨128,8⟩ ⟨0,0⟩ 4)) (.splitY3 (.leafQ3 5) (.leafQ3 3)))
private theorem c_84 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (425984) (737280) (32768) (16384) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitX2 t_83 t_84
private theorem c_85 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (425984) (737280) (32768) (16384) t_85 = true := combine_splitX2 (by decide) c_83 c_84
private def t_86 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨-52,-117⟩ ⟨0,0⟩ 3) (.leaf ⟨-17,47⟩ ⟨112,4⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨128,0⟩ ⟨-42,-121⟩ ⟨0,0⟩ 2) (.leaf ⟨-7,19⟩ ⟨56,5⟩ ⟨0,0⟩ 3)))
private theorem c_86 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (425984) (737280) (32768) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitY2 t_85 t_86
private theorem c_87 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (425984) (737280) (32768) (16384) t_87 = true := combine_splitY2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 4)) (.splitX3 (.leafQ3 6) (.leafQ3 3)))
private theorem c_88 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (425984) (770048) (32768) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.splitY2 (.leafQ3 2) (.leaf ⟨-7,27⟩ ⟨94,2⟩ ⟨0,0⟩ 3)) (.leafQ3 4)))
private theorem c_89 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (425984) (770048) (32768) (16384) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitY2 t_88 t_89
private theorem c_90 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (425984) (770048) (32768) (16384) t_90 = true := combine_splitY2 (by decide) c_88 c_89
private def t_91 : TwoVarTree := .splitY3 t_87 t_90
private theorem c_91 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (425984) (753664) (32768) (32768) t_91 = true := combine_splitY3 (by decide) c_87 c_90
private def t_92 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 4)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 3)))
private theorem c_92 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (491520) (737280) (32768) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 6) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)))
private theorem c_93 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (491520) (737280) (32768) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitY2 t_92 t_93
private theorem c_94 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (491520) (737280) (32768) (16384) t_94 = true := combine_splitY2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_95 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (491520) (770048) (32768) (16384) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitY3 t_94 t_95
private theorem c_96 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (491520) (753664) (32768) (32768) t_96 = true := combine_splitY3 (by decide) c_94 c_95
private def t_97 : TwoVarTree := .splitX3 t_91 t_96
private theorem c_97 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (458752) (753664) (65536) (32768) t_97 = true := combine_splitX3 (by decide) c_91 c_96
private def t_98 : TwoVarTree := .splitX2 t_82 t_97
private theorem c_98 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (458752) (753664) (65536) (32768) t_98 = true := combine_splitX2 (by decide) c_82 c_97
private def t_99 : TwoVarTree := .splitY2 t_67 t_98
private theorem c_99 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (458752) (753664) (65536) (32768) t_99 = true := combine_splitY2 (by decide) c_67 c_98
private def t_100 : TwoVarTree := .splitY3 t_38 t_99
private theorem c_100 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (458752) (720896) (65536) (65536) t_100 = true := combine_splitY3 (by decide) c_38 c_99
private def t_101 : TwoVarTree := .splitX3 t_15 t_100
private theorem c_101 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (393216) (720896) (131072) (65536) t_101 = true := combine_splitX3 (by decide) c_15 c_100
private def t_102 : TwoVarTree := .splitY3 t_0 t_101
private theorem c_102 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (393216) (655360) (131072) (131072) t_102 = true := combine_splitY3 (by decide) c_0 c_101

def s3_tree_131 : TwoVarTree := t_102
theorem s3_cert_131 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (393216) (655360) (131072) (131072) s3_tree_131 = true := c_102

end DualSmale
