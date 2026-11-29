import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨11,-10⟩ 3))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨6,-5⟩ 3))))))))
private theorem c_0 : checkTwoVarTree true (262144) (655360) (262144) (131072) (655360) (393216) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_1 : checkTwoVarTree true (131072) (851968) (131072) (65536) (655360) (327680) (131072) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .skip
private theorem c_2 : checkTwoVarTree true (131072) (851968) (131072) (65536) (589824) (458752) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.leaf ⟨208,4⟩ ⟨0,0⟩ ⟨2,-1⟩ 3)
private theorem c_3 : checkTwoVarTree true (131072) (851968) (131072) (65536) (720896) (425984) (65536) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leaf ⟨128,0⟩ ⟨-2,-15⟩ ⟨0,0⟩ 5) (.leafQ3 3))))))
private theorem c_4 : checkTwoVarTree true (65536) (851968) (65536) (65536) (720896) (491520) (65536) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip)) (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,-15⟩ ⟨0,0⟩ 2) (.leaf ⟨21,18⟩ ⟨0,0⟩ ⟨56,0⟩ 2)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨67,-68⟩ 1) (.leaf ⟨96,0⟩ ⟨1,-15⟩ ⟨126,-103⟩ 3))))))
private theorem c_5 : checkTwoVarTree true (196608) (851968) (65536) (65536) (720896) (491520) (65536) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (131072) (851968) (131072) (65536) (720896) (491520) (65536) (32768) t_6 = true := combine_splitX2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitY3 t_3 t_6
private theorem c_7 : checkTwoVarTree true (131072) (851968) (131072) (65536) (720896) (458752) (65536) (65536) t_7 = true := combine_splitY3 (by decide) c_3 c_6
private def t_8 : TwoVarTree := .splitX3 t_2 t_7
private theorem c_8 : checkTwoVarTree true (131072) (851968) (131072) (65536) (655360) (458752) (131072) (65536) t_8 = true := combine_splitX3 (by decide) c_2 c_7
private def t_9 : TwoVarTree := .splitY3 t_1 t_8
private theorem c_9 : checkTwoVarTree true (131072) (851968) (131072) (65536) (655360) (393216) (131072) (131072) t_9 = true := combine_splitY3 (by decide) c_1 c_8
private def t_10 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_10 : checkTwoVarTree true (65536) (983040) (65536) (65536) (655360) (327680) (131072) (65536) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .skip
private theorem c_11 : checkTwoVarTree true (65536) (983040) (65536) (65536) (589824) (458752) (65536) (65536) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_12 : checkTwoVarTree true (65536) (983040) (65536) (65536) (720896) (425984) (65536) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_13 : checkTwoVarTree true (65536) (983040) (65536) (65536) (688128) (491520) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨128,0⟩ ⟨-6,-27⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨-3,-27⟩ ⟨0,0⟩ 3)))
private theorem c_14 : checkTwoVarTree true (65536) (983040) (65536) (65536) (753664) (475136) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 7) (.leafQ3 2)) (.splitX3 (.leaf ⟨80,-2⟩ ⟨-2,-15⟩ ⟨102,-95⟩ 4) (.leafQ3 3)))
private theorem c_15 : checkTwoVarTree true (65536) (950272) (65536) (32768) (753664) (507904) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨88,-2⟩ ⟨-6,-27⟩ ⟨0,0⟩ 4) (.leafQ3 2)) (.leafQ3 3)) (.splitX3 (.splitY3 (.leaf ⟨132,0⟩ ⟨-7,-49⟩ ⟨0,0⟩ 4) (.leafQ3 3)) (.splitY3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_16 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (753664) (507904) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (65536) (983040) (65536) (65536) (753664) (507904) (32768) (16384) t_17 = true := combine_splitY2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitY3 t_14 t_17
private theorem c_18 : checkTwoVarTree true (65536) (983040) (65536) (65536) (753664) (491520) (32768) (32768) t_18 = true := combine_splitY3 (by decide) c_14 c_17
private def t_19 : TwoVarTree := .splitX3 t_13 t_18
private theorem c_19 : checkTwoVarTree true (65536) (983040) (65536) (65536) (720896) (491520) (65536) (32768) t_19 = true := combine_splitX3 (by decide) c_13 c_18
private def t_20 : TwoVarTree := .splitY3 t_12 t_19
private theorem c_20 : checkTwoVarTree true (65536) (983040) (65536) (65536) (720896) (458752) (65536) (65536) t_20 = true := combine_splitY3 (by decide) c_12 c_19
private def t_21 : TwoVarTree := .splitX3 t_11 t_20
private theorem c_21 : checkTwoVarTree true (65536) (983040) (65536) (65536) (655360) (458752) (131072) (65536) t_21 = true := combine_splitX3 (by decide) c_11 c_20
private def t_22 : TwoVarTree := .splitY3 t_10 t_21
private theorem c_22 : checkTwoVarTree true (65536) (983040) (65536) (65536) (655360) (393216) (131072) (131072) t_22 = true := combine_splitY3 (by decide) c_10 c_21
private def t_23 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)
private theorem c_23 : checkTwoVarTree true (196608) (983040) (65536) (65536) (655360) (327680) (131072) (65536) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .skip
private theorem c_24 : checkTwoVarTree true (196608) (983040) (65536) (65536) (589824) (458752) (65536) (65536) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨128,0⟩ ⟨1,-28⟩ ⟨0,0⟩ 2) (.leaf ⟨64,0⟩ ⟨0,-25⟩ ⟨0,0⟩ 4)))
private theorem c_25 : checkTwoVarTree true (196608) (983040) (65536) (65536) (720896) (425984) (65536) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)
private theorem c_26 : checkTwoVarTree true (196608) (983040) (65536) (65536) (688128) (491520) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨2,-29⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitX3 (.leaf ⟨128,-8⟩ ⟨-3,-50⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨140,0⟩ ⟨-2,-49⟩ ⟨0,0⟩ 4) (.leaf ⟨42,35⟩ ⟨14,-12⟩ ⟨120,0⟩ 3))) (.leaf ⟨128,0⟩ ⟨2,-47⟩ ⟨0,0⟩ 3)))
private theorem c_27 : checkTwoVarTree true (196608) (983040) (65536) (65536) (753664) (475136) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨-1,-29⟩ ⟨0,0⟩ 4) (.splitY3 (.leafQ3 3) (.leafQ3 2))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨90,-91⟩ 2) (.splitY3 (.leaf ⟨42,27⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.leafQ3 4))))
private theorem c_28 : checkTwoVarTree true (196608) (950272) (65536) (32768) (753664) (507904) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨-2,-47⟩ ⟨0,0⟩ 3) (.splitY3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_29 : checkTwoVarTree true (163840) (1015808) (32768) (32768) (753664) (507904) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨144,0⟩ ⟨3,-80⟩ ⟨0,0⟩ 3) (.leaf ⟨1,88⟩ ⟨64,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.splitY2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_30 : checkTwoVarTree true (229376) (1015808) (32768) (32768) (753664) (507904) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX2 t_29 t_30
private theorem c_31 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (753664) (507904) (32768) (16384) t_31 = true := combine_splitX2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := .splitY2 t_28 t_31
private theorem c_32 : checkTwoVarTree true (196608) (983040) (65536) (65536) (753664) (507904) (32768) (16384) t_32 = true := combine_splitY2 (by decide) c_28 c_31
private def t_33 : TwoVarTree := .splitY3 t_27 t_32
private theorem c_33 : checkTwoVarTree true (196608) (983040) (65536) (65536) (753664) (491520) (32768) (32768) t_33 = true := combine_splitY3 (by decide) c_27 c_32
private def t_34 : TwoVarTree := .splitX3 t_26 t_33
private theorem c_34 : checkTwoVarTree true (196608) (983040) (65536) (65536) (720896) (491520) (65536) (32768) t_34 = true := combine_splitX3 (by decide) c_26 c_33
private def t_35 : TwoVarTree := .splitY3 t_25 t_34
private theorem c_35 : checkTwoVarTree true (196608) (983040) (65536) (65536) (720896) (458752) (65536) (65536) t_35 = true := combine_splitY3 (by decide) c_25 c_34
private def t_36 : TwoVarTree := .splitX3 t_24 t_35
private theorem c_36 : checkTwoVarTree true (196608) (983040) (65536) (65536) (655360) (458752) (131072) (65536) t_36 = true := combine_splitX3 (by decide) c_24 c_35
private def t_37 : TwoVarTree := .splitY3 t_23 t_36
private theorem c_37 : checkTwoVarTree true (196608) (983040) (65536) (65536) (655360) (393216) (131072) (131072) t_37 = true := combine_splitY3 (by decide) c_23 c_36
private def t_38 : TwoVarTree := .splitX2 t_22 t_37
private theorem c_38 : checkTwoVarTree true (131072) (983040) (131072) (65536) (655360) (393216) (131072) (131072) t_38 = true := combine_splitX2 (by decide) c_22 c_37
private def t_39 : TwoVarTree := .splitY2 t_9 t_38
private theorem c_39 : checkTwoVarTree true (131072) (917504) (131072) (131072) (655360) (393216) (131072) (131072) t_39 = true := combine_splitY2 (by decide) c_9 c_38
private def t_40 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_40 : checkTwoVarTree true (327680) (851968) (65536) (65536) (655360) (327680) (131072) (65536) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .skip
private theorem c_41 : checkTwoVarTree true (327680) (851968) (65536) (65536) (589824) (458752) (65536) (65536) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_42 : checkTwoVarTree true (327680) (851968) (65536) (65536) (720896) (425984) (65536) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_43 : checkTwoVarTree true (327680) (851968) (65536) (65536) (688128) (491520) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)
private theorem c_44 : checkTwoVarTree true (327680) (851968) (65536) (65536) (753664) (475136) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨91,70⟩ ⟨0,0⟩ ⟨144,0⟩ 1)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨128,2⟩ ⟨0,0⟩ ⟨113,-83⟩ 1))) (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨5,-30⟩ ⟨0,0⟩ 3) (.leaf ⟨71,54⟩ ⟨12,-10⟩ ⟨136,0⟩ 3)) (.splitX3 (.leaf ⟨128,0⟩ ⟨12,-51⟩ ⟨0,0⟩ 6) (.leaf ⟨71,46⟩ ⟨0,0⟩ ⟨128,0⟩ 2))))
private theorem c_45 : checkTwoVarTree true (327680) (851968) (65536) (65536) (753664) (507904) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY3 t_44 t_45
private theorem c_46 : checkTwoVarTree true (327680) (851968) (65536) (65536) (753664) (491520) (32768) (32768) t_46 = true := combine_splitY3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitX3 t_43 t_46
private theorem c_47 : checkTwoVarTree true (327680) (851968) (65536) (65536) (720896) (491520) (65536) (32768) t_47 = true := combine_splitX3 (by decide) c_43 c_46
private def t_48 : TwoVarTree := .splitY3 t_42 t_47
private theorem c_48 : checkTwoVarTree true (327680) (851968) (65536) (65536) (720896) (458752) (65536) (65536) t_48 = true := combine_splitY3 (by decide) c_42 c_47
private def t_49 : TwoVarTree := .splitX3 t_41 t_48
private theorem c_49 : checkTwoVarTree true (327680) (851968) (65536) (65536) (655360) (458752) (131072) (65536) t_49 = true := combine_splitX3 (by decide) c_41 c_48
private def t_50 : TwoVarTree := .splitY3 t_40 t_49
private theorem c_50 : checkTwoVarTree true (327680) (851968) (65536) (65536) (655360) (393216) (131072) (131072) t_50 = true := combine_splitY3 (by decide) c_40 c_49
private def t_51 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)
private theorem c_51 : checkTwoVarTree true (458752) (851968) (65536) (65536) (655360) (327680) (131072) (65536) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .skip
private theorem c_52 : checkTwoVarTree true (458752) (819200) (65536) (32768) (589824) (458752) (65536) (65536) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨104,87⟩ ⟨0,0⟩ ⟨128,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨21,-51⟩ ⟨0,0⟩ 3))) (.splitX3 (.leaf ⟨128,0⟩ ⟨24,-59⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨128,0⟩ ⟨18,-51⟩ ⟨0,0⟩ 5) (.leaf ⟨64,0⟩ ⟨10,-25⟩ ⟨0,0⟩ 2)))))
private theorem c_53 : checkTwoVarTree true (425984) (819200) (32768) (32768) (720896) (458752) (65536) (65536) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨140,0⟩ ⟨38,-83⟩ ⟨0,0⟩ 5) (.leaf ⟨67,173⟩ ⟨112,16⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨62,0⟩ ⟨7,-14⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨112,-8⟩ ⟨21,-50⟩ ⟨0,0⟩ 1) (.leaf ⟨128,0⟩ ⟨37,-79⟩ ⟨0,0⟩ 7))))
private theorem c_54 : checkTwoVarTree true (491520) (819200) (32768) (32768) (720896) (458752) (65536) (65536) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (458752) (819200) (65536) (32768) (720896) (458752) (65536) (65536) t_55 = true := combine_splitX2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitX3 t_52 t_55
private theorem c_56 : checkTwoVarTree true (458752) (819200) (65536) (32768) (655360) (458752) (131072) (65536) t_56 = true := combine_splitX3 (by decide) c_52 c_55
private def t_57 : TwoVarTree := .skip
private theorem c_57 : checkTwoVarTree true (458752) (884736) (65536) (32768) (589824) (458752) (65536) (65536) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨20,-51⟩ ⟨0,0⟩ 6) (.splitY2 (.splitX3 (.leaf ⟨42,149⟩ ⟨112,16⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨128,0⟩ ⟨16,-49⟩ ⟨0,0⟩ 2) (.leaf ⟨64,0⟩ ⟨15,-40⟩ ⟨0,0⟩ 5))) (.splitX3 (.leaf ⟨59,131⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX2 (.splitY3 (.leaf ⟨142,0⟩ ⟨27,-82⟩ ⟨0,0⟩ 2) (.leaf ⟨34,159⟩ ⟨120,16⟩ ⟨87,75⟩ 8)) (.leaf ⟨48,-6⟩ ⟨9,-40⟩ ⟨0,0⟩ 5)))))
private theorem c_58 : checkTwoVarTree true (425984) (884736) (32768) (32768) (720896) (458752) (65536) (65536) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨138,-16⟩ ⟨20,-49⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨138,-16⟩ ⟨32,-81⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨30,141⟩ ⟨128,24⟩ ⟨0,0⟩ 4) (.leaf ⟨144,-16⟩ ⟨47,-117⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨89,166⟩ ⟨96,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨36,-4⟩ ⟨11,-26⟩ ⟨0,0⟩ 1) (.leaf ⟨120,-40⟩ ⟨20,-131⟩ ⟨0,0⟩ 7))))
private theorem c_59 : checkTwoVarTree true (491520) (884736) (32768) (32768) (720896) (458752) (65536) (65536) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX2 t_58 t_59
private theorem c_60 : checkTwoVarTree true (458752) (884736) (65536) (32768) (720896) (458752) (65536) (65536) t_60 = true := combine_splitX2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitX3 t_57 t_60
private theorem c_61 : checkTwoVarTree true (458752) (884736) (65536) (32768) (655360) (458752) (131072) (65536) t_61 = true := combine_splitX3 (by decide) c_57 c_60
private def t_62 : TwoVarTree := .splitY2 t_56 t_61
private theorem c_62 : checkTwoVarTree true (458752) (851968) (65536) (65536) (655360) (458752) (131072) (65536) t_62 = true := combine_splitY2 (by decide) c_56 c_61
private def t_63 : TwoVarTree := .splitY3 t_51 t_62
private theorem c_63 : checkTwoVarTree true (458752) (851968) (65536) (65536) (655360) (393216) (131072) (131072) t_63 = true := combine_splitY3 (by decide) c_51 c_62
private def t_64 : TwoVarTree := .splitX2 t_50 t_63
private theorem c_64 : checkTwoVarTree true (393216) (851968) (131072) (65536) (655360) (393216) (131072) (131072) t_64 = true := combine_splitX2 (by decide) c_50 c_63
private def t_65 : TwoVarTree := (.splitX3 .skip (.leaf ⟨176,0⟩ ⟨8,-29⟩ ⟨0,0⟩ 3))
private theorem c_65 : checkTwoVarTree true (327680) (983040) (65536) (65536) (655360) (327680) (131072) (65536) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .skip
private theorem c_66 : checkTwoVarTree true (327680) (983040) (65536) (65536) (589824) (458752) (65536) (65536) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨6,-29⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨128,0⟩ ⟨5,-52⟩ ⟨0,0⟩ 2) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨84,0⟩ ⟨3,-29⟩ ⟨0,0⟩ 3) (.leaf ⟨124,0⟩ ⟨8,-51⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨6,-49⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨128,0⟩ ⟨7,-49⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨42,27⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.leaf ⟨21,14⟩ ⟨0,0⟩ ⟨64,0⟩ 2))))))
private theorem c_67 : checkTwoVarTree true (294912) (950272) (32768) (32768) (720896) (458752) (65536) (65536) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨9,-50⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨116,-16⟩ ⟨11,-99⟩ ⟨0,0⟩ 7) (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨11,-49⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨40,2⟩ ⟨8,-27⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨144,32⟩ ⟨36,-80⟩ ⟨106,-55⟩ 3) (.leaf ⟨25,22⟩ ⟨18,-12⟩ ⟨36,2⟩ 5)))) (.splitX2 (.leaf ⟨128,0⟩ ⟨4,-77⟩ ⟨0,0⟩ 3) (.leaf ⟨7,80⟩ ⟨64,10⟩ ⟨0,0⟩ 4)))))
private theorem c_68 : checkTwoVarTree true (360448) (950272) (32768) (32768) (720896) (458752) (65536) (65536) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitX2 t_67 t_68
private theorem c_69 : checkTwoVarTree true (327680) (950272) (65536) (32768) (720896) (458752) (65536) (65536) t_69 = true := combine_splitX2 (by decide) c_67 c_68
private def t_70 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨128,-24⟩ ⟨-3,-122⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨16,159⟩ ⟨96,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨104,0⟩ ⟨9,-78⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨-1,-74⟩ ⟨0,0⟩ 5))) .skip)))
private theorem c_70 : checkTwoVarTree true (294912) (1015808) (32768) (32768) (720896) (458752) (65536) (65536) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY3 (.leaf ⟨152,-14⟩ ⟨19,-120⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨96,-8⟩ ⟨23,-127⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨17,152⟩ ⟨128,8⟩ ⟨0,0⟩ 3) (.leaf ⟨64,-8⟩ ⟨5,-64⟩ ⟨0,0⟩ 3)) .skip)))
private theorem c_71 : checkTwoVarTree true (360448) (1015808) (32768) (32768) (720896) (458752) (65536) (65536) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitX2 t_70 t_71
private theorem c_72 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (720896) (458752) (65536) (65536) t_72 = true := combine_splitX2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .splitY2 t_69 t_72
private theorem c_73 : checkTwoVarTree true (327680) (983040) (65536) (65536) (720896) (458752) (65536) (65536) t_73 = true := combine_splitY2 (by decide) c_69 c_72
private def t_74 : TwoVarTree := .splitX3 t_66 t_73
private theorem c_74 : checkTwoVarTree true (327680) (983040) (65536) (65536) (655360) (458752) (131072) (65536) t_74 = true := combine_splitX3 (by decide) c_66 c_73
private def t_75 : TwoVarTree := .splitY3 t_65 t_74
private theorem c_75 : checkTwoVarTree true (327680) (983040) (65536) (65536) (655360) (393216) (131072) (131072) t_75 = true := combine_splitY3 (by decide) c_65 c_74
private def t_76 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) .skip)
private theorem c_76 : checkTwoVarTree true (458752) (983040) (65536) (65536) (655360) (327680) (131072) (65536) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.splitY3 (.leaf ⟨64,0⟩ ⟨11,-40⟩ ⟨0,0⟩ 4) (.splitY2 (.splitX3 (.leaf ⟨22,49⟩ ⟨56,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨144,-34⟩ ⟨7,-118⟩ ⟨0,0⟩ 4) (.leaf ⟨128,-20⟩ ⟨22,-125⟩ ⟨0,0⟩ 3))) (.splitX3 (.leaf ⟨80,-16⟩ ⟨31,-140⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨21,-126⟩ ⟨0,0⟩ 5)))) (.splitY2 (.splitY3 (.leaf ⟨96,-16⟩ ⟨43,-135⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨31,-124⟩ ⟨0,0⟩ 3)) .skip))) .skip)
private theorem c_77 : checkTwoVarTree true (458752) (983040) (65536) (65536) (655360) (458752) (131072) (65536) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY3 t_76 t_77
private theorem c_78 : checkTwoVarTree true (458752) (983040) (65536) (65536) (655360) (393216) (131072) (131072) t_78 = true := combine_splitY3 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitX2 t_75 t_78
private theorem c_79 : checkTwoVarTree true (393216) (983040) (131072) (65536) (655360) (393216) (131072) (131072) t_79 = true := combine_splitX2 (by decide) c_75 c_78
private def t_80 : TwoVarTree := .splitY2 t_64 t_79
private theorem c_80 : checkTwoVarTree true (393216) (917504) (131072) (131072) (655360) (393216) (131072) (131072) t_80 = true := combine_splitY2 (by decide) c_64 c_79
private def t_81 : TwoVarTree := .splitX2 t_39 t_80
private theorem c_81 : checkTwoVarTree true (262144) (917504) (262144) (131072) (655360) (393216) (131072) (131072) t_81 = true := combine_splitX2 (by decide) c_39 c_80
private def t_82 : TwoVarTree := .splitY2 t_0 t_81
private theorem c_82 : checkTwoVarTree true (262144) (786432) (262144) (262144) (655360) (393216) (131072) (131072) t_82 = true := combine_splitY2 (by decide) c_0 c_81

def s3_tree_316 : TwoVarTree := t_82
theorem s3_cert_316 : checkTwoVarTree true (262144) (786432) (262144) (262144) (655360) (393216) (131072) (131072) s3_tree_316 = true := c_82

end DualSmale
