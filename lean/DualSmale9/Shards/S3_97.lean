import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (-262144) (786432) (262144) (262144) (-917504) (917504) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 .skip (.splitY3 (.leafQ3 4) .skip)) .skip)) .skip)) .skip) .skip)
private theorem c_1 : checkTwoVarTree true (-262144) (655360) (262144) (131072) (-655360) (917504) (131072) (131072) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 3))) .skip)) .skip) .skip)
private theorem c_2 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-720896) (851968) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 6)) .skip) .skip))
private theorem c_3 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (-720896) (819200) (65536) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.leafQ3 5)) .skip) (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨90,0⟩ ⟨53,-19⟩ 4) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨106,0⟩ ⟨29,-11⟩ 4) .skip)))) (.splitY2 .skip (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨29,0⟩ ⟨7,-3⟩ 6)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨124,0⟩ ⟨13,-6⟩ 4))))))
private theorem c_4 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (-720896) (819200) (65536) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨53,-20⟩ 4)) .skip)) (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨29,-12⟩ 4) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 4)) .skip)))
private theorem c_5 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (-720896) (819200) (65536) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (-720896) (819200) (65536) (32768) t_6 = true := combine_splitY2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitX2 t_3 t_6
private theorem c_7 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (-720896) (819200) (65536) (32768) t_7 = true := combine_splitX2 (by decide) c_3 c_6
private def t_8 : TwoVarTree := .skip
private theorem c_8 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (-720896) (884736) (65536) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY3 t_7 t_8
private theorem c_9 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (-720896) (851968) (65536) (65536) t_9 = true := combine_splitY3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitY2 t_2 t_9
private theorem c_10 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (-720896) (851968) (65536) (65536) t_10 = true := combine_splitY2 (by decide) c_2 c_9
private def t_11 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 4)) (.splitY3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_11 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-589824) (819200) (65536) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leafQ3 2)) .skip)) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) (.splitX3 (.splitY3 (.leafQ3 6) .skip) (.leafQ3 4)))) (.splitY2 .skip (.splitX2 (.leafQ3 3) (.splitX3 .skip (.leafQ3 3))))))
private theorem c_12 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-589824) (819200) (65536) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-589824) (819200) (65536) (32768) t_13 = true := combine_splitX2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) .skip) (.leafQ3 5)) (.splitY2 (.splitY3 (.leafQ3 3) (.leafQ3 2)) .skip))
private theorem c_14 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (-589824) (819200) (65536) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX3 (.leafQ3 5) (.leafQ3 3))
private theorem c_15 : checkTwoVarTree true (-360448) (950272) (32768) (32768) (-622592) (802816) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY2 (.splitX3 (.splitY3 (.splitX2 (.leaf ⟨0,0⟩ ⟨204,-24⟩ ⟨4,-3⟩ 4) .skip) .skip) (.splitY3 (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨208,0⟩ ⟨2,-1⟩ 3)) (.splitX2 (.leafQ3 2) .skip))) (.splitX2 (.leaf ⟨0,0⟩ ⟨162,18⟩ ⟨14,-3⟩ 7) (.splitY2 (.leaf ⟨0,0⟩ ⟨212,-24⟩ ⟨2,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨154,8⟩ ⟨7,-3⟩ 3))))
private theorem c_16 : checkTwoVarTree true (-294912) (950272) (32768) (32768) (-622592) (802816) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (-622592) (802816) (32768) (16384) t_17 = true := combine_splitX2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨7,-3⟩ 3) .skip) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 3)) .skip))
private theorem c_18 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (-622592) (802816) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (-622592) (802816) (32768) (16384) t_19 = true := combine_splitY2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨76,0⟩ ⟨14,-5⟩ 2) .skip)) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨160,8⟩ ⟨14,-5⟩ 3))) (.splitY2 .skip (.leafQ3 5)))))
private theorem c_20 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (-622592) (835584) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨13,-5⟩ 2) (.leafQ3 3)) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 2) (.leaf ⟨0,0⟩ ⟨32,0⟩ ⟨7,-3⟩ 4)) .skip))
private theorem c_21 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (-622592) (835584) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (-622592) (835584) (32768) (16384) t_22 = true := combine_splitY2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitY3 t_19 t_22
private theorem c_23 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (-622592) (819200) (32768) (32768) t_23 = true := combine_splitY3 (by decide) c_19 c_22
private def t_24 : TwoVarTree := (.splitX2 (.leafQ3 4) (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 2)) (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨11,-5⟩ 2)) (.splitY2 (.leafQ3 4) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨15,-5⟩ 3))) (.splitY3 (.leafQ3 4) (.leafQ3 3))))
private theorem c_24 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (-557056) (802816) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 2) (.splitY2 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨5,-3⟩ 2) .skip))
private theorem c_25 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (-557056) (802816) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (-557056) (802816) (32768) (16384) t_26 = true := combine_splitY2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 8) (.leafQ3 3))) (.splitX2 (.leafQ3 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨7,-3⟩ 4) .skip)))
private theorem c_27 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (-557056) (835584) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitY3 t_26 t_27
private theorem c_28 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (-557056) (819200) (32768) (32768) t_28 = true := combine_splitY3 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitX3 t_23 t_28
private theorem c_29 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (-589824) (819200) (65536) (32768) t_29 = true := combine_splitX3 (by decide) c_23 c_28
private def t_30 : TwoVarTree := .splitX2 t_14 t_29
private theorem c_30 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (-589824) (819200) (65536) (32768) t_30 = true := combine_splitX2 (by decide) c_14 c_29
private def t_31 : TwoVarTree := .splitY2 t_13 t_30
private theorem c_31 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (-589824) (819200) (65536) (32768) t_31 = true := combine_splitY2 (by decide) c_13 c_30
private def t_32 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) .skip) (.splitY3 (.leafQ3 3) (.leafQ3 2))) .skip)
private theorem c_32 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-589824) (884736) (65536) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 3) .skip) (.splitY3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_33 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (-589824) (884736) (65536) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.leafQ3 3) (.splitX3 .skip (.leafQ3 6))) .skip) (.splitY3 (.splitX2 (.leafQ3 6) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨127,47⟩ ⟨160,4⟩ 3) (.leaf ⟨0,0⟩ ⟨120,0⟩ ⟨53,-19⟩ 3)) .skip)) .skip))
private theorem c_34 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (-622592) (884736) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 2) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.leafQ3 2) (.splitX3 (.leafQ3 4) (.leafQ3 3))))
private theorem c_35 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (-557056) (868352) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 4)) (.splitX2 (.leafQ3 2) (.leafQ3 7)))
private theorem c_36 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (-557056) (901120) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitY3 t_35 t_36
private theorem c_37 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (-557056) (884736) (32768) (32768) t_37 = true := combine_splitY3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .splitX3 t_34 t_37
private theorem c_38 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (-589824) (884736) (65536) (32768) t_38 = true := combine_splitX3 (by decide) c_34 c_37
private def t_39 : TwoVarTree := .splitX2 t_33 t_38
private theorem c_39 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (-589824) (884736) (65536) (32768) t_39 = true := combine_splitX2 (by decide) c_33 c_38
private def t_40 : TwoVarTree := .splitY2 t_32 t_39
private theorem c_40 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (-589824) (884736) (65536) (32768) t_40 = true := combine_splitY2 (by decide) c_32 c_39
private def t_41 : TwoVarTree := .splitY3 t_31 t_40
private theorem c_41 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (-589824) (851968) (65536) (65536) t_41 = true := combine_splitY3 (by decide) c_31 c_40
private def t_42 : TwoVarTree := .splitX3 t_10 t_41
private theorem c_42 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (-655360) (851968) (131072) (65536) t_42 = true := combine_splitX3 (by decide) c_10 c_41
private def t_43 : TwoVarTree := .skip
private theorem c_43 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (-655360) (983040) (131072) (65536) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY3 t_42 t_43
private theorem c_44 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (-655360) (917504) (131072) (131072) t_44 = true := combine_splitY3 (by decide) c_42 c_43
private def t_45 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨4,-1⟩ 3)) (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨204,-4⟩ ⟨3,-2⟩ 3)))) .skip)) .skip)) .skip)) .skip) .skip))
private theorem c_45 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (-655360) (851968) (131072) (65536) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .skip
private theorem c_46 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-720896) (851968) (65536) (65536) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨208,4⟩ ⟨2,-1⟩ 5))) .skip) .skip) (.splitY3 (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,2⟩ ⟨208,4⟩ ⟨3,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨208,0⟩ ⟨4,-1⟩ 2)) (.leaf ⟨0,0⟩ ⟨204,28⟩ ⟨2,-1⟩ 3)) (.splitY2 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨204,28⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,0⟩ 5))) (.splitX3 .skip (.splitY3 (.splitX2 (.leafQ3 3) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5))) .skip))))
private theorem c_47 : checkTwoVarTree true (-229376) (933888) (32768) (16384) (-589824) (819200) (65536) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨208,4⟩ ⟨2,-1⟩ 3)) .skip) (.leaf ⟨0,0⟩ ⟨150,0⟩ ⟨2,-1⟩ 5)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,2⟩ ⟨208,0⟩ ⟨3,-2⟩ 4)) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨150,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨212,0⟩ ⟨1,0⟩ 5))))
private theorem c_48 : checkTwoVarTree true (-229376) (966656) (32768) (16384) (-622592) (819200) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨204,28⟩ ⟨2,-1⟩ 4)) (.leaf ⟨0,0⟩ ⟨208,0⟩ ⟨2,-1⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨150,8⟩ ⟨1,-1⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6))) (.leaf ⟨0,0⟩ ⟨204,28⟩ ⟨2,-1⟩ 5)))
private theorem c_49 : checkTwoVarTree true (-229376) (966656) (32768) (16384) (-557056) (819200) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (-229376) (966656) (32768) (16384) (-589824) (819200) (65536) (32768) t_50 = true := combine_splitX3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitY2 t_47 t_50
private theorem c_51 : checkTwoVarTree true (-229376) (950272) (32768) (32768) (-589824) (819200) (65536) (32768) t_51 = true := combine_splitY2 (by decide) c_47 c_50
private def t_52 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨204,0⟩ ⟨2,-1⟩ 3))) (.splitY2 .skip (.splitX2 (.leafQ3 2) .skip)))) .skip))
private theorem c_52 : checkTwoVarTree true (-229376) (950272) (32768) (32768) (-589824) (884736) (65536) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY3 t_51 t_52
private theorem c_53 : checkTwoVarTree true (-229376) (950272) (32768) (32768) (-589824) (851968) (65536) (65536) t_53 = true := combine_splitY3 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .skip
private theorem c_54 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-622592) (819200) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,2⟩ ⟨208,-40⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,1⟩ ⟨64,-1⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 7)) (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,0⟩ 3)) .skip))
private theorem c_55 : checkTwoVarTree true (-180224) (933888) (16384) (16384) (-557056) (819200) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨208,4⟩ ⟨2,-3⟩ 3) .skip) (.leaf ⟨0,1⟩ ⟨65,-1⟩ ⟨0,0⟩ 3)) .skip))
private theorem c_56 : checkTwoVarTree true (-147456) (933888) (16384) (16384) (-557056) (819200) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitX2 t_55 t_56
private theorem c_57 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-557056) (819200) (32768) (32768) t_57 = true := combine_splitX2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := .splitX3 t_54 t_57
private theorem c_58 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-589824) (819200) (65536) (32768) t_58 = true := combine_splitX3 (by decide) c_54 c_57
private def t_59 : TwoVarTree := .skip
private theorem c_59 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-589824) (884736) (65536) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-589824) (851968) (65536) (65536) t_60 = true := combine_splitY3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨7,-14⟩ 5))) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨212,-60⟩ ⟨1,-1⟩ 3)) .skip)) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨0,2⟩ ⟨204,-4⟩ ⟨1,-2⟩ 8)) .skip)))
private theorem c_61 : checkTwoVarTree true (-163840) (966656) (32768) (16384) (-622592) (819200) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨212,-48⟩ ⟨2,-1⟩ 4) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨150,0⟩ ⟨2,-1⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨144,42⟩ ⟨3,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨208,0⟩ ⟨1,0⟩ 5)))
private theorem c_62 : checkTwoVarTree true (-180224) (966656) (16384) (16384) (-557056) (819200) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,2⟩ ⟨212,-4⟩ ⟨2,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨66,-2⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨204,-4⟩ ⟨1,0⟩ 3) (.splitX3 (.leaf ⟨0,2⟩ ⟨212,4⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨208,0⟩ ⟨1,0⟩ 3))))
private theorem c_63 : checkTwoVarTree true (-147456) (966656) (16384) (16384) (-557056) (819200) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitX2 t_62 t_63
private theorem c_64 : checkTwoVarTree true (-163840) (966656) (32768) (16384) (-557056) (819200) (32768) (32768) t_64 = true := combine_splitX2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := .splitX3 t_61 t_64
private theorem c_65 : checkTwoVarTree true (-163840) (966656) (32768) (16384) (-589824) (819200) (65536) (32768) t_65 = true := combine_splitX3 (by decide) c_61 c_64
private def t_66 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨208,0⟩ ⟨1,-1⟩ 4)) .skip)) .skip))
private theorem c_66 : checkTwoVarTree true (-163840) (966656) (32768) (16384) (-589824) (884736) (65536) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY3 t_65 t_66
private theorem c_67 : checkTwoVarTree true (-163840) (966656) (32768) (16384) (-589824) (851968) (65536) (65536) t_67 = true := combine_splitY3 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitY2 t_60 t_67
private theorem c_68 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (-589824) (851968) (65536) (65536) t_68 = true := combine_splitY2 (by decide) c_60 c_67
private def t_69 : TwoVarTree := .splitX2 t_53 t_68
private theorem c_69 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-589824) (851968) (65536) (65536) t_69 = true := combine_splitX2 (by decide) c_53 c_68
private def t_70 : TwoVarTree := .splitX3 t_46 t_69
private theorem c_70 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-655360) (851968) (131072) (65536) t_70 = true := combine_splitX3 (by decide) c_46 c_69
private def t_71 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨136,12⟩ ⟨13,-6⟩ 4) (.leaf ⟨0,0⟩ ⟨104,0⟩ ⟨13,-7⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨42,-10⟩ ⟨2,-3⟩ 5) (.leaf ⟨0,0⟩ ⟨144,12⟩ ⟨13,-7⟩ 3)))) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨14,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨13,-7⟩ 4)))) .skip)
private theorem c_71 : checkTwoVarTree true (-229376) (1015808) (32768) (32768) (-720896) (851968) (65536) (65536) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨148,-28⟩ ⟨7,-11⟩ 3)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨206,-2⟩ ⟨7,-9⟩ 5)))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨144,4⟩ ⟨13,-8⟩ 5) (.leaf ⟨0,0⟩ ⟨156,-48⟩ ⟨7,-9⟩ 5))) .skip))
private theorem c_72 : checkTwoVarTree true (-163840) (1015808) (32768) (32768) (-720896) (851968) (65536) (65536) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (-720896) (851968) (65536) (65536) t_73 = true := combine_splitX2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨112,8⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨212,-48⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨208,64⟩ ⟨12,-3⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨6,-3⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨140,-10⟩ ⟨3,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))))
private theorem c_74 : checkTwoVarTree true (-229376) (999424) (32768) (16384) (-589824) (819200) (65536) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨126,0⟩ ⟨29,-11⟩ 4) .skip) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨63,0⟩ ⟨14,-6⟩ 4))) (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨15,-5⟩ 5) (.leaf ⟨0,0⟩ ⟨158,51⟩ ⟨96,0⟩ 5)) (.splitY2 (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨14,-5⟩ 5) (.leaf ⟨0,0⟩ ⟨76,0⟩ ⟨14,-5⟩ 4))))
private theorem c_75 : checkTwoVarTree true (-229376) (999424) (32768) (16384) (-589824) (884736) (65536) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitY3 t_74 t_75
private theorem c_76 : checkTwoVarTree true (-229376) (999424) (32768) (16384) (-589824) (851968) (65536) (65536) t_76 = true := combine_splitY3 (by decide) c_74 c_75
private def t_77 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨7,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨14,-7⟩ 3)) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨3,-1⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨52,-21⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨29,-12⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨15,-5⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 3))))
private theorem c_77 : checkTwoVarTree true (-229376) (1032192) (32768) (16384) (-589824) (851968) (65536) (65536) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (-229376) (1015808) (32768) (32768) (-589824) (851968) (65536) (65536) t_78 = true := combine_splitY2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨200,76⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨210,-60⟩ ⟨4,-3⟩ 3)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨120,48⟩ ⟨3,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))) (.leaf ⟨0,0⟩ ⟨148,58⟩ ⟨0,-1⟩ 3)))
private theorem c_79 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-622592) (819200) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨148,62⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6)) (.splitY2 (.leaf ⟨0,0⟩ ⟨148,4⟩ ⟨1,0⟩ 6) (.leaf ⟨0,0⟩ ⟨204,-68⟩ ⟨1,-1⟩ 3)))
private theorem c_80 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-557056) (819200) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitX3 t_79 t_80
private theorem c_81 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-589824) (819200) (65536) (32768) t_81 = true := combine_splitX3 (by decide) c_79 c_80
private def t_82 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨148,16⟩ ⟨5,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨76,0⟩ ⟨7,-3⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨212,0⟩ ⟨3,-3⟩ 5) .skip) (.leaf ⟨0,0⟩ ⟨136,32⟩ ⟨7,-3⟩ 4))))
private theorem c_82 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-589824) (884736) (65536) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitY3 t_81 t_82
private theorem c_83 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-589824) (851968) (65536) (65536) t_83 = true := combine_splitY3 (by decide) c_81 c_82
private def t_84 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨192,-36⟩ ⟨6,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨204,-44⟩ ⟨6,-5⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨5,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨208,60⟩ ⟨6,-1⟩ 3)))
private theorem c_84 : checkTwoVarTree true (-163840) (1032192) (32768) (16384) (-589824) (819200) (65536) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨76,0⟩ ⟨13,-6⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨28,-13⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-7⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 4) (.splitY2 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))
private theorem c_85 : checkTwoVarTree true (-163840) (1032192) (32768) (16384) (-589824) (884736) (65536) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitY3 t_84 t_85
private theorem c_86 : checkTwoVarTree true (-163840) (1032192) (32768) (16384) (-589824) (851968) (65536) (65536) t_86 = true := combine_splitY3 (by decide) c_84 c_85
private def t_87 : TwoVarTree := .splitY2 t_83 t_86
private theorem c_87 : checkTwoVarTree true (-163840) (1015808) (32768) (32768) (-589824) (851968) (65536) (65536) t_87 = true := combine_splitY2 (by decide) c_83 c_86
private def t_88 : TwoVarTree := .splitX2 t_78 t_87
private theorem c_88 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (-589824) (851968) (65536) (65536) t_88 = true := combine_splitX2 (by decide) c_78 c_87
private def t_89 : TwoVarTree := .splitX3 t_73 t_88
private theorem c_89 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (-655360) (851968) (131072) (65536) t_89 = true := combine_splitX3 (by decide) c_73 c_88
private def t_90 : TwoVarTree := .splitY2 t_70 t_89
private theorem c_90 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-655360) (851968) (131072) (65536) t_90 = true := combine_splitY2 (by decide) c_70 c_89
private def t_91 : TwoVarTree := .skip
private theorem c_91 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-720896) (851968) (65536) (65536) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY3 (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 5))) (.splitY2 .skip (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4))))) .skip)) .skip)
private theorem c_92 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-589824) (851968) (65536) (65536) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨68,-2⟩ ⟨0,-1⟩ 3))) .skip)) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨34,-2⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨77,0⟩ ⟨0,-3⟩ 4))) .skip)))
private theorem c_93 : checkTwoVarTree true (-98304) (966656) (32768) (16384) (-622592) (819200) (32768) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,2⟩ ⟨212,-16⟩ ⟨1,-1⟩ 6) (.leaf ⟨0,2⟩ ⟨204,-4⟩ ⟨1,0⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨204,-4⟩ ⟨0,-1⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨212,-4⟩ ⟨0,-1⟩ 3) .skip) (.leaf ⟨0,2⟩ ⟨214,6⟩ ⟨2,-1⟩ 3))))
private theorem c_94 : checkTwoVarTree true (-114688) (966656) (16384) (16384) (-557056) (819200) (32768) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨184,-4⟩ ⟨0,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨180,-34⟩ ⟨0,-9⟩ 3)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4))))
private theorem c_95 : checkTwoVarTree true (-81920) (966656) (16384) (16384) (-557056) (819200) (32768) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitX2 t_94 t_95
private theorem c_96 : checkTwoVarTree true (-98304) (966656) (32768) (16384) (-557056) (819200) (32768) (32768) t_96 = true := combine_splitX2 (by decide) c_94 c_95
private def t_97 : TwoVarTree := .splitX3 t_93 t_96
private theorem c_97 : checkTwoVarTree true (-98304) (966656) (32768) (16384) (-589824) (819200) (65536) (32768) t_97 = true := combine_splitX3 (by decide) c_93 c_96
private def t_98 : TwoVarTree := .skip
private theorem c_98 : checkTwoVarTree true (-98304) (966656) (32768) (16384) (-589824) (884736) (65536) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitY3 t_97 t_98
private theorem c_99 : checkTwoVarTree true (-98304) (966656) (32768) (16384) (-589824) (851968) (65536) (65536) t_99 = true := combine_splitY3 (by decide) c_97 c_98
private def t_100 : TwoVarTree := .splitY2 t_92 t_99
private theorem c_100 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-589824) (851968) (65536) (65536) t_100 = true := combine_splitY2 (by decide) c_92 c_99
private def t_101 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨77,-6⟩ ⟨0,-4⟩ 5) (.leaf ⟨0,0⟩ ⟨112,24⟩ ⟨3,-6⟩ 7))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨96,20⟩ ⟨3,-6⟩ 3)) (.leaf ⟨0,2⟩ ⟨142,22⟩ ⟨5,-11⟩ 5)))))) .skip)
private theorem c_101 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-622592) (819200) (32768) (32768) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := (.splitY3 (.splitX2 (.splitY2 .skip (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,-1⟩ 5)))) (.splitY2 .skip (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-9⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-9⟩ 4))))) .skip)
private theorem c_102 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-557056) (819200) (32768) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨17,-1⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨16,2⟩ ⟨0,-1⟩ 5)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) .skip) (.splitY3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 8) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 5))))
private theorem c_103 : checkTwoVarTree true (-49152) (966656) (16384) (16384) (-557056) (819200) (32768) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨32,5⟩ ⟨0,-2⟩ 3)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨18,2⟩ ⟨0,-1⟩ 3))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-10⟩ 5)) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨37,3⟩ ⟨0,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨140,78⟩ ⟨1,-1⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,4⟩ ⟨200,-4⟩ ⟨0,-3⟩ 3) (.leaf ⟨0,1⟩ ⟨78,0⟩ ⟨0,-2⟩ 3)))))
private theorem c_104 : checkTwoVarTree true (-16384) (966656) (16384) (16384) (-557056) (819200) (32768) (32768) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitX2 t_103 t_104
private theorem c_105 : checkTwoVarTree true (-32768) (966656) (32768) (16384) (-557056) (819200) (32768) (32768) t_105 = true := combine_splitX2 (by decide) c_103 c_104
private def t_106 : TwoVarTree := .splitY2 t_102 t_105
private theorem c_106 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-557056) (819200) (32768) (32768) t_106 = true := combine_splitY2 (by decide) c_102 c_105
private def t_107 : TwoVarTree := .splitX3 t_101 t_106
private theorem c_107 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-589824) (819200) (65536) (32768) t_107 = true := combine_splitX3 (by decide) c_101 c_106
private def t_108 : TwoVarTree := .skip
private theorem c_108 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-589824) (884736) (65536) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitY3 t_107 t_108
private theorem c_109 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-589824) (851968) (65536) (65536) t_109 = true := combine_splitY3 (by decide) c_107 c_108
private def t_110 : TwoVarTree := .splitX2 t_100 t_109
private theorem c_110 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-589824) (851968) (65536) (65536) t_110 = true := combine_splitX2 (by decide) c_100 c_109
private def t_111 : TwoVarTree := .splitX3 t_91 t_110
private theorem c_111 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-655360) (851968) (131072) (65536) t_111 = true := combine_splitX3 (by decide) c_91 c_110
private def t_112 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip)) .skip)) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨176,-24⟩ ⟨7,-9⟩ 6) (.splitY2 (.leaf ⟨0,0⟩ ⟨81,-18⟩ ⟨2,-6⟩ 6) (.leaf ⟨0,0⟩ ⟨120,-52⟩ ⟨3,-7⟩ 3)))) .skip)) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨8,-9⟩ 8) .skip) (.leaf ⟨0,0⟩ ⟨200,6⟩ ⟨8,-9⟩ 3)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨112,0⟩ ⟨0,0⟩ 5)) .skip) (.leaf ⟨0,0⟩ ⟨148,-52⟩ ⟨3,-12⟩ 4)))) .skip)))
private theorem c_112 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (-720896) (851968) (65536) (65536) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨71,0⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨208,40⟩ ⟨1,-1⟩ 3)) .skip) (.leaf ⟨0,0⟩ ⟨208,80⟩ ⟨0,-1⟩ 4)) (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨36,-2⟩ ⟨0,-1⟩ 5) .skip) (.leaf ⟨0,0⟩ ⟨69,0⟩ ⟨0,-1⟩ 3)) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨71,0⟩ ⟨0,-2⟩ 6) (.leaf ⟨0,0⟩ ⟨68,-4⟩ ⟨0,-1⟩ 5))))
private theorem c_113 : checkTwoVarTree true (-98304) (999424) (32768) (16384) (-622592) (819200) (32768) (32768) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨204,-4⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨204,-16⟩ ⟨1,0⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨204,56⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨66,-1⟩ ⟨0,0⟩ 7)) (.leaf ⟨0,0⟩ ⟨204,64⟩ ⟨1,-2⟩ 4)))
private theorem c_114 : checkTwoVarTree true (-98304) (999424) (32768) (16384) (-557056) (819200) (32768) (32768) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := .splitX3 t_113 t_114
private theorem c_115 : checkTwoVarTree true (-98304) (999424) (32768) (16384) (-589824) (819200) (65536) (32768) t_115 = true := combine_splitX3 (by decide) c_113 c_114
private def t_116 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,2⟩ ⟨210,-2⟩ ⟨3,-3⟩ 4)) .skip) (.leaf ⟨0,0⟩ ⟨106,-24⟩ ⟨1,-1⟩ 4)) (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,2⟩ ⟨212,-56⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨184,76⟩ ⟨2,-1⟩ 4) .skip))))
private theorem c_116 : checkTwoVarTree true (-98304) (999424) (32768) (16384) (-589824) (884736) (65536) (32768) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := .splitY3 t_115 t_116
private theorem c_117 : checkTwoVarTree true (-98304) (999424) (32768) (16384) (-589824) (851968) (65536) (65536) t_117 = true := combine_splitY3 (by decide) c_115 c_116
private def t_118 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨204,-12⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨212,36⟩ ⟨3,-2⟩ 6)) (.splitX2 (.leaf ⟨0,0⟩ ⟨192,-76⟩ ⟨4,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨192,-76⟩ ⟨0,-1⟩ 3)))
private theorem c_118 : checkTwoVarTree true (-98304) (1032192) (32768) (16384) (-589824) (819200) (65536) (32768) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨160,14⟩ ⟨13,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-7⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨152,-40⟩ ⟨7,-13⟩ 3) (.leaf ⟨0,0⟩ ⟨148,14⟩ ⟨13,-8⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨212,-24⟩ ⟨9,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨204,-36⟩ ⟨4,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨192,-32⟩ ⟨6,-5⟩ 2))))
private theorem c_119 : checkTwoVarTree true (-98304) (1032192) (32768) (16384) (-589824) (884736) (65536) (32768) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := .splitY3 t_118 t_119
private theorem c_120 : checkTwoVarTree true (-98304) (1032192) (32768) (16384) (-589824) (851968) (65536) (65536) t_120 = true := combine_splitY3 (by decide) c_118 c_119
private def t_121 : TwoVarTree := .splitY2 t_117 t_120
private theorem c_121 : checkTwoVarTree true (-98304) (1015808) (32768) (32768) (-589824) (851968) (65536) (65536) t_121 = true := combine_splitY2 (by decide) c_117 c_120
private def t_122 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨194,84⟩ ⟨2,-7⟩ 4)) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨156,8⟩ ⟨3,-6⟩ 5) (.leaf ⟨0,0⟩ ⟨84,35⟩ ⟨1,-2⟩ 2)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨146,72⟩ ⟨3,-6⟩ 3)))) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨146,48⟩ ⟨3,-7⟩ 6)) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨134,8⟩ ⟨2,-6⟩ 6) (.leaf ⟨0,0⟩ ⟨32,-1⟩ ⟨0,-1⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨134,48⟩ ⟨3,-7⟩ 5)))))
private theorem c_122 : checkTwoVarTree true (-32768) (999424) (32768) (16384) (-622592) (819200) (32768) (32768) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨200,84⟩ ⟨1,-2⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨148,70⟩ ⟨1,-2⟩ 3))) (.leaf ⟨0,0⟩ ⟨140,86⟩ ⟨1,-1⟩ 5))
private theorem c_123 : checkTwoVarTree true (-49152) (999424) (16384) (16384) (-557056) (819200) (32768) (32768) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨200,86⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨32,4⟩ ⟨0,-1⟩ 6) (.leaf ⟨0,0⟩ ⟨208,80⟩ ⟨0,-1⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨140,82⟩ ⟨0,-1⟩ 4)))
private theorem c_124 : checkTwoVarTree true (-16384) (999424) (16384) (16384) (-557056) (819200) (32768) (32768) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := .splitX2 t_123 t_124
private theorem c_125 : checkTwoVarTree true (-32768) (999424) (32768) (16384) (-557056) (819200) (32768) (32768) t_125 = true := combine_splitX2 (by decide) c_123 c_124
private def t_126 : TwoVarTree := .splitX3 t_122 t_125
private theorem c_126 : checkTwoVarTree true (-32768) (999424) (32768) (16384) (-589824) (819200) (65536) (32768) t_126 = true := combine_splitX3 (by decide) c_122 c_125
private def t_127 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.leaf ⟨0,2⟩ ⟨204,-28⟩ ⟨0,-1⟩ 4) .skip)) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨208,80⟩ ⟨1,-2⟩ 3)) .skip))))
private theorem c_127 : checkTwoVarTree true (-32768) (999424) (32768) (16384) (-589824) (884736) (65536) (32768) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := .splitY3 t_126 t_127
private theorem c_128 : checkTwoVarTree true (-32768) (999424) (32768) (16384) (-589824) (851968) (65536) (65536) t_128 = true := combine_splitY3 (by decide) c_126 c_127
private def t_129 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨90,27⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨0,0⟩ ⟨154,-4⟩ ⟨1,-6⟩ 6) (.leaf ⟨0,0⟩ ⟨148,30⟩ ⟨1,-1⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨212,86⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨212,86⟩ ⟨1,0⟩ 4)))
private theorem c_129 : checkTwoVarTree true (-32768) (1032192) (32768) (16384) (-589824) (819200) (65536) (32768) t_129 = true := by decide +kernel
private def t_130 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨138,-30⟩ ⟨7,-11⟩ 3)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨140,-20⟩ ⟨6,-9⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨212,-16⟩ ⟨2,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨208,-12⟩ ⟨8,-5⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨212,80⟩ ⟨10,-11⟩ 6) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))))
private theorem c_130 : checkTwoVarTree true (-32768) (1032192) (32768) (16384) (-589824) (884736) (65536) (32768) t_130 = true := by decide +kernel
private def t_131 : TwoVarTree := .splitY3 t_129 t_130
private theorem c_131 : checkTwoVarTree true (-32768) (1032192) (32768) (16384) (-589824) (851968) (65536) (65536) t_131 = true := combine_splitY3 (by decide) c_129 c_130
private def t_132 : TwoVarTree := .splitY2 t_128 t_131
private theorem c_132 : checkTwoVarTree true (-32768) (1015808) (32768) (32768) (-589824) (851968) (65536) (65536) t_132 = true := combine_splitY2 (by decide) c_128 c_131
private def t_133 : TwoVarTree := .splitX2 t_121 t_132
private theorem c_133 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (-589824) (851968) (65536) (65536) t_133 = true := combine_splitX2 (by decide) c_121 c_132
private def t_134 : TwoVarTree := .splitX3 t_112 t_133
private theorem c_134 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (-655360) (851968) (131072) (65536) t_134 = true := combine_splitX3 (by decide) c_112 c_133
private def t_135 : TwoVarTree := .splitY2 t_111 t_134
private theorem c_135 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-655360) (851968) (131072) (65536) t_135 = true := combine_splitY2 (by decide) c_111 c_134
private def t_136 : TwoVarTree := .splitX2 t_90 t_135
private theorem c_136 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (-655360) (851968) (131072) (65536) t_136 = true := combine_splitX2 (by decide) c_90 c_135
private def t_137 : TwoVarTree := .splitY2 t_45 t_136
private theorem c_137 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-655360) (851968) (131072) (65536) t_137 = true := combine_splitY2 (by decide) c_45 c_136
private def t_138 : TwoVarTree := .skip
private theorem c_138 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-655360) (983040) (131072) (65536) t_138 = true := by decide +kernel
private def t_139 : TwoVarTree := .splitY3 t_137 t_138
private theorem c_139 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-655360) (917504) (131072) (131072) t_139 = true := combine_splitY3 (by decide) c_137 c_138
private def t_140 : TwoVarTree := .splitX2 t_44 t_139
private theorem c_140 : checkTwoVarTree true (-262144) (917504) (262144) (131072) (-655360) (917504) (131072) (131072) t_140 = true := combine_splitX2 (by decide) c_44 c_139
private def t_141 : TwoVarTree := .splitY2 t_1 t_140
private theorem c_141 : checkTwoVarTree true (-262144) (786432) (262144) (262144) (-655360) (917504) (131072) (131072) t_141 = true := combine_splitY2 (by decide) c_1 c_140
private def t_142 : TwoVarTree := .splitX3 t_0 t_141
private theorem c_142 : checkTwoVarTree true (-262144) (786432) (262144) (262144) (-786432) (917504) (262144) (131072) t_142 = true := combine_splitX3 (by decide) c_0 c_141

def s3_tree_97 : TwoVarTree := t_142
theorem s3_cert_97 : checkTwoVarTree true (-262144) (786432) (262144) (262144) (-786432) (917504) (262144) (131072) s3_tree_97 = true := c_142

end DualSmale
