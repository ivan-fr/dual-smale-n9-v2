import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (-262144) (786432) (262144) (262144) (-393216) (589824) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leafQ3 3) (.leafQ3 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) .skip)
private theorem c_1 : checkTwoVarTree true (-262144) (655360) (262144) (131072) (-393216) (720896) (131072) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_2 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-458752) (688128) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)) (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,2⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitY3 (.leaf ⟨-1,1⟩ ⟨180,-46⟩ ⟨4,-2⟩ 2) (.leafQ3 2)) (.leaf ⟨-1,2⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_3 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-491520) (753664) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,2⟩ ⟨144,-26⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨158,-30⟩ ⟨5,0⟩ 2)) (.leaf ⟨-1,2⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leafQ3 2))) (.splitX2 (.leaf ⟨-1,3⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨118,-22⟩ ⟨0,0⟩ 4)))
private theorem c_4 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-425984) (753664) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-458752) (753664) (65536) (32768) t_5 = true := combine_splitX3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leafQ3 3) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.leaf ⟨0,2⟩ ⟨200,-34⟩ ⟨7,-4⟩ 2)) (.leafQ3 4)) (.leafQ3 3))))
private theorem c_6 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-491520) (737280) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 4) (.leafQ3 2))))
private theorem c_7 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-491520) (770048) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-491520) (753664) (32768) (32768) t_8 = true := combine_splitY3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leafQ3 3) (.leafQ3 5))))
private theorem c_9 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-425984) (753664) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX3 t_8 t_9
private theorem c_10 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-458752) (753664) (65536) (32768) t_10 = true := combine_splitX3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitX2 t_5 t_10
private theorem c_11 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-458752) (753664) (65536) (32768) t_11 = true := combine_splitX2 (by decide) c_5 c_10
private def t_12 : TwoVarTree := .splitY3 t_2 t_11
private theorem c_12 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-458752) (720896) (65536) (65536) t_12 = true := combine_splitY3 (by decide) c_2 c_11
private def t_13 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)
private theorem c_13 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-327680) (720896) (65536) (65536) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX3 t_12 t_13
private theorem c_14 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-393216) (720896) (131072) (65536) t_14 = true := combine_splitX3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-1,2⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨-1,3⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,3⟩ ⟨128,0⟩ ⟨0,0⟩ 1))) (.leaf ⟨-1,3⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip)
private theorem c_15 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (-393216) (720896) (131072) (65536) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,3⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨-1,1⟩ ⟨158,-38⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,4⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,3⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_16 : checkTwoVarTree true (-360448) (950272) (32768) (32768) (-458752) (720896) (65536) (65536) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨-1,4⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.splitX3 (.leaf ⟨-1,1⟩ ⟨146,-22⟩ ⟨0,0⟩ 8) (.leaf ⟨-1,0⟩ ⟨128,-20⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨-1,4⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨-1,1⟩ ⟨132,-26⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,4⟩ ⟨128,0⟩ ⟨0,0⟩ 1))))
private theorem c_17 : checkTwoVarTree true (-294912) (950272) (32768) (32768) (-458752) (720896) (65536) (65536) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (-458752) (720896) (65536) (65536) t_18 = true := combine_splitX2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨-8,-11⟩ ⟨0,0⟩ 3)
private theorem c_19 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (-327680) (720896) (65536) (65536) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX3 t_18 t_19
private theorem c_20 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (-393216) (720896) (131072) (65536) t_20 = true := combine_splitX3 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,3⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 1))) .skip)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_21 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (-393216) (720896) (131072) (65536) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (-393216) (720896) (131072) (65536) t_22 = true := combine_splitY2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitX2 t_15 t_22
private theorem c_23 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (-393216) (720896) (131072) (65536) t_23 = true := combine_splitX2 (by decide) c_15 c_22
private def t_24 : TwoVarTree := .splitY2 t_14 t_23
private theorem c_24 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (-393216) (720896) (131072) (65536) t_24 = true := combine_splitY2 (by decide) c_14 c_23
private def t_25 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_25 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-458752) (688128) (65536) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)
private theorem c_26 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-491520) (737280) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitX2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) .skip)
private theorem c_27 : checkTwoVarTree true (-196608) (819200) (65536) (32768) (-491520) (770048) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.leafQ3 5) (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨65,-2⟩ ⟨0,0⟩ 3))) (.splitX2 (.leafQ3 3) (.splitX3 .skip (.splitY3 (.leaf ⟨0,1⟩ ⟨64,-3⟩ ⟨0,0⟩ 4) .skip)))) (.splitX2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨15,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨208,0⟩ ⟨2,-1⟩ 3)))
private theorem c_28 : checkTwoVarTree true (-229376) (884736) (32768) (32768) (-507904) (770048) (16384) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.leafQ3 2) (.leaf ⟨0,2⟩ ⟨148,-14⟩ ⟨5,-3⟩ 3)) (.splitX2 (.leafQ3 2) (.leafQ3 8))) (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨13,-5⟩ 3)))
private theorem c_29 : checkTwoVarTree true (-229376) (884736) (32768) (32768) (-475136) (770048) (16384) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX3 t_28 t_29
private theorem c_30 : checkTwoVarTree true (-229376) (884736) (32768) (32768) (-491520) (770048) (32768) (16384) t_30 = true := combine_splitX3 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨0,4⟩ ⟨200,-28⟩ ⟨5,-4⟩ 3) (.leaf ⟨0,1⟩ ⟨64,-3⟩ ⟨0,0⟩ 4))) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨64,-3⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,-3⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨64,-1⟩ ⟨0,0⟩ 3)) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))))
private theorem c_31 : checkTwoVarTree true (-163840) (868352) (32768) (16384) (-491520) (770048) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,1⟩ ⟨64,-3⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 8)) (.leaf ⟨0,2⟩ ⟨152,-14⟩ ⟨3,-1⟩ 3)) (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨64,-1⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4)))
private theorem c_32 : checkTwoVarTree true (-163840) (901120) (32768) (16384) (-491520) (770048) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (-163840) (884736) (32768) (32768) (-491520) (770048) (32768) (16384) t_33 = true := combine_splitY2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitX2 t_30 t_33
private theorem c_34 : checkTwoVarTree true (-196608) (884736) (65536) (32768) (-491520) (770048) (32768) (16384) t_34 = true := combine_splitX2 (by decide) c_30 c_33
private def t_35 : TwoVarTree := .splitY2 t_27 t_34
private theorem c_35 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-491520) (770048) (32768) (16384) t_35 = true := combine_splitY2 (by decide) c_27 c_34
private def t_36 : TwoVarTree := .splitY3 t_26 t_35
private theorem c_36 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-491520) (753664) (32768) (32768) t_36 = true := combine_splitY3 (by decide) c_26 c_35
private def t_37 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 8)
private theorem c_37 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-425984) (753664) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX3 t_36 t_37
private theorem c_38 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-458752) (753664) (65536) (32768) t_38 = true := combine_splitX3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitY3 t_25 t_38
private theorem c_39 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-458752) (720896) (65536) (65536) t_39 = true := combine_splitY3 (by decide) c_25 c_38
private def t_40 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_40 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-458752) (688128) (65536) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .skip
private theorem c_41 : checkTwoVarTree true (-65536) (819200) (65536) (32768) (-491520) (753664) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨0,2⟩ ⟨204,-64⟩ ⟨2,-5⟩ 5) (.leaf ⟨0,2⟩ ⟨212,-72⟩ ⟨0,-1⟩ 3)))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨0,2⟩ ⟨57,-2⟩ ⟨0,0⟩ 4) .skip)) (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) .skip)))))))
private theorem c_42 : checkTwoVarTree true (-98304) (868352) (32768) (16384) (-491520) (753664) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,4⟩ ⟨204,-12⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨64,-3⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨64,-1⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨0,4⟩ ⟨140,-12⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,4⟩ ⟨140,-8⟩ ⟨0,-1⟩ 4))))
private theorem c_43 : checkTwoVarTree true (-114688) (892928) (16384) (8192) (-491520) (753664) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY3 (.leaf ⟨0,1⟩ ⟨64,-3⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,4⟩ ⟨144,-6⟩ ⟨1,0⟩ 7) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,4⟩ ⟨204,-30⟩ ⟨0,-1⟩ 2)))
private theorem c_44 : checkTwoVarTree true (-114688) (909312) (16384) (8192) (-491520) (753664) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitY2 t_43 t_44
private theorem c_45 : checkTwoVarTree true (-114688) (901120) (16384) (16384) (-491520) (753664) (32768) (32768) t_45 = true := combine_splitY2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨-7,-12⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨0,4⟩ ⟨204,-60⟩ ⟨1,-1⟩ 5) (.leaf ⟨3,11⟩ ⟨128,0⟩ ⟨0,0⟩ 6))))
private theorem c_46 : checkTwoVarTree true (-81920) (892928) (16384) (8192) (-491520) (753664) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨31,-1⟩ ⟨0,0⟩ 8))) (.leaf ⟨0,2⟩ ⟨69,-7⟩ ⟨0,0⟩ 4)))
private theorem c_47 : checkTwoVarTree true (-81920) (909312) (16384) (8192) (-491520) (753664) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (-81920) (901120) (16384) (16384) (-491520) (753664) (32768) (32768) t_48 = true := combine_splitY2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitX2 t_45 t_48
private theorem c_49 : checkTwoVarTree true (-98304) (901120) (32768) (16384) (-491520) (753664) (32768) (32768) t_49 = true := combine_splitX2 (by decide) c_45 c_48
private def t_50 : TwoVarTree := .splitY2 t_42 t_49
private theorem c_50 : checkTwoVarTree true (-98304) (884736) (32768) (32768) (-491520) (753664) (32768) (32768) t_50 = true := combine_splitY2 (by decide) c_42 c_49
private def t_51 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) .skip)))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨3,11⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitY2 .skip (.leaf ⟨3,11⟩ ⟨128,0⟩ ⟨0,0⟩ 6)))))))
private theorem c_51 : checkTwoVarTree true (-32768) (868352) (32768) (16384) (-491520) (753664) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨-7,-12⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨0,8⟩ ⟨184,48⟩ ⟨7,-10⟩ 2) .skip)) (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) .skip))) (.splitX2 (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_52 : checkTwoVarTree true (-49152) (892928) (16384) (8192) (-491520) (753664) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY3 (.leaf ⟨1,3⟩ ⟨32,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,8⟩ ⟨200,48⟩ ⟨7,-12⟩ 3) (.leaf ⟨0,8⟩ ⟨200,48⟩ ⟨6,-11⟩ 3)) (.splitX2 (.leaf ⟨0,2⟩ ⟨55,-6⟩ ⟨0,0⟩ 5) (.leaf ⟨0,8⟩ ⟨204,0⟩ ⟨0,-1⟩ 3))))
private theorem c_53 : checkTwoVarTree true (-49152) (909312) (16384) (8192) (-491520) (753664) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitY2 t_52 t_53
private theorem c_54 : checkTwoVarTree true (-49152) (901120) (16384) (16384) (-491520) (753664) (32768) (32768) t_54 = true := combine_splitY2 (by decide) c_52 c_53
private def t_55 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨3,11⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.leaf ⟨128,0⟩ ⟨-6,-13⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨136,0⟩ ⟨0,-5⟩ 5)) (.splitY2 .skip (.splitY3 (.leaf ⟨0,6⟩ ⟨200,0⟩ ⟨-1,-6⟩ 5) .skip))) (.splitX2 (.leaf ⟨3,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_55 : checkTwoVarTree true (-16384) (892928) (16384) (8192) (-491520) (753664) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY3 (.leaf ⟨1,3⟩ ⟨32,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-5⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-10⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-2,6⟩ ⟨146,64⟩ ⟨1,-2⟩ 2))))
private theorem c_56 : checkTwoVarTree true (-16384) (909312) (16384) (8192) (-491520) (753664) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitY2 t_55 t_56
private theorem c_57 : checkTwoVarTree true (-16384) (901120) (16384) (16384) (-491520) (753664) (32768) (32768) t_57 = true := combine_splitY2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := .splitX2 t_54 t_57
private theorem c_58 : checkTwoVarTree true (-32768) (901120) (32768) (16384) (-491520) (753664) (32768) (32768) t_58 = true := combine_splitX2 (by decide) c_54 c_57
private def t_59 : TwoVarTree := .splitY2 t_51 t_58
private theorem c_59 : checkTwoVarTree true (-32768) (884736) (32768) (32768) (-491520) (753664) (32768) (32768) t_59 = true := combine_splitY2 (by decide) c_51 c_58
private def t_60 : TwoVarTree := .splitX2 t_50 t_59
private theorem c_60 : checkTwoVarTree true (-65536) (884736) (65536) (32768) (-491520) (753664) (32768) (32768) t_60 = true := combine_splitX2 (by decide) c_50 c_59
private def t_61 : TwoVarTree := .splitY2 t_41 t_60
private theorem c_61 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-491520) (753664) (32768) (32768) t_61 = true := combine_splitY2 (by decide) c_41 c_60
private def t_62 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨32,0⟩ ⟨-2,-3⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨128,0⟩ ⟨-7,-12⟩ ⟨0,0⟩ 2) (.leaf ⟨0,4⟩ ⟨184,-44⟩ ⟨1,0⟩ 3)))) (.splitY2 (.leaf ⟨128,0⟩ ⟨-6,-13⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨-6,-13⟩ ⟨0,0⟩ 6))))
private theorem c_62 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-425984) (753664) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX3 t_61 t_62
private theorem c_63 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-458752) (753664) (65536) (32768) t_63 = true := combine_splitX3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitY3 t_40 t_63
private theorem c_64 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-458752) (720896) (65536) (65536) t_64 = true := combine_splitY3 (by decide) c_40 c_63
private def t_65 : TwoVarTree := .splitX2 t_39 t_64
private theorem c_65 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (-458752) (720896) (65536) (65536) t_65 = true := combine_splitX2 (by decide) c_39 c_64
private def t_66 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_66 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (-327680) (720896) (65536) (65536) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitX3 t_65 t_66
private theorem c_67 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (-393216) (720896) (131072) (65536) t_67 = true := combine_splitX3 (by decide) c_65 c_66
private def t_68 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨134,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨5,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨6,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 3))) (.splitY3 (.leaf ⟨-1,4⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨-1,0⟩ ⟨176,-40⟩ ⟨0,0⟩ 3) (.leaf ⟨-2,1⟩ ⟨164,-16⟩ ⟨0,0⟩ 3))))
private theorem c_68 : checkTwoVarTree true (-229376) (950272) (32768) (32768) (-458752) (720896) (65536) (65536) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨-1,2⟩ ⟨156,-34⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨144,-10⟩ ⟨5,-3⟩ 6) (.leaf ⟨0,0⟩ ⟨148,82⟩ ⟨1,1⟩ 8)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨140,-32⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨2,-1⟩ 2))))
private theorem c_69 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-458752) (720896) (65536) (65536) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨-8,-11⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨5,-3⟩ 3)) (.leaf ⟨-1,1⟩ ⟨88,-16⟩ ⟨0,0⟩ 3)))
private theorem c_70 : checkTwoVarTree true (-163840) (966656) (32768) (16384) (-458752) (720896) (65536) (65536) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitY2 t_69 t_70
private theorem c_71 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (-458752) (720896) (65536) (65536) t_71 = true := combine_splitY2 (by decide) c_69 c_70
private def t_72 : TwoVarTree := .splitX2 t_68 t_71
private theorem c_72 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-458752) (720896) (65536) (65536) t_72 = true := combine_splitX2 (by decide) c_68 c_71
private def t_73 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨-9,-12⟩ ⟨0,0⟩ 6)
private theorem c_73 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-327680) (720896) (65536) (65536) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitX3 t_72 t_73
private theorem c_74 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-393216) (720896) (131072) (65536) t_74 = true := combine_splitX3 (by decide) c_72 c_73
private def t_75 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨160,-52⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,4⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨-1,6⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨1,-1⟩ 2) (.leaf ⟨-1,3⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)))))
private theorem c_75 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (-458752) (720896) (65536) (65536) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)
private theorem c_76 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (-327680) (720896) (65536) (65536) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitX3 t_75 t_76
private theorem c_77 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (-393216) (720896) (131072) (65536) t_77 = true := combine_splitX3 (by decide) c_75 c_76
private def t_78 : TwoVarTree := .splitY2 t_74 t_77
private theorem c_78 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-393216) (720896) (131072) (65536) t_78 = true := combine_splitY2 (by decide) c_74 c_77
private def t_79 : TwoVarTree := (.splitY3 (.leaf ⟨32,0⟩ ⟨-2,-3⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,2⟩ ⟨212,-44⟩ ⟨2,-1⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨200,-86⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,2⟩ ⟨212,-14⟩ ⟨1,-1⟩ 3))) (.leaf ⟨128,0⟩ ⟨-7,-11⟩ ⟨0,0⟩ 4)))
private theorem c_79 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-458752) (720896) (65536) (65536) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitY3 (.leaf ⟨-1,2⟩ ⟨160,-2⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨184,84⟩ ⟨2,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨200,84⟩ ⟨2,-1⟩ 3)) (.leaf ⟨-1,2⟩ ⟨120,-44⟩ ⟨0,0⟩ 4)))
private theorem c_80 : checkTwoVarTree true (-98304) (966656) (32768) (16384) (-458752) (720896) (65536) (65536) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitY2 t_79 t_80
private theorem c_81 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-458752) (720896) (65536) (65536) t_81 = true := combine_splitY2 (by decide) c_79 c_80
private def t_82 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨-6,-13⟩ ⟨0,0⟩ 2)
private theorem c_82 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-458752) (688128) (65536) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨204,-36⟩ ⟨-1,-1⟩ 2) (.splitX3 (.leaf ⟨-2,10⟩ ⟨212,68⟩ ⟨7,-3⟩ 4) (.leaf ⟨0,1⟩ ⟨65,-3⟩ ⟨0,0⟩ 2))) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3))
private theorem c_83 : checkTwoVarTree true (-49152) (933888) (16384) (16384) (-491520) (753664) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨-2,10⟩ ⟨214,54⟩ ⟨3,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨130,86⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3))
private theorem c_84 : checkTwoVarTree true (-16384) (933888) (16384) (16384) (-491520) (753664) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitX2 t_83 t_84
private theorem c_85 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-491520) (753664) (32768) (32768) t_85 = true := combine_splitX2 (by decide) c_83 c_84
private def t_86 : TwoVarTree := (.splitX2 (.leaf ⟨-1,1⟩ ⟨176,-32⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨176,-32⟩ ⟨0,0⟩ 3))
private theorem c_86 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-425984) (753664) (32768) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitX3 t_85 t_86
private theorem c_87 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-458752) (753664) (65536) (32768) t_87 = true := combine_splitX3 (by decide) c_85 c_86
private def t_88 : TwoVarTree := .splitY3 t_82 t_87
private theorem c_88 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-458752) (720896) (65536) (65536) t_88 = true := combine_splitY3 (by decide) c_82 c_87
private def t_89 : TwoVarTree := (.splitY3 (.leaf ⟨0,3⟩ ⟨176,-86⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨214,-36⟩ ⟨2,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨212,68⟩ ⟨1,0⟩ 3)) (.leaf ⟨-1,1⟩ ⟨176,-48⟩ ⟨0,0⟩ 3)))
private theorem c_89 : checkTwoVarTree true (-32768) (966656) (32768) (16384) (-458752) (720896) (65536) (65536) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitY2 t_88 t_89
private theorem c_90 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-458752) (720896) (65536) (65536) t_90 = true := combine_splitY2 (by decide) c_88 c_89
private def t_91 : TwoVarTree := .splitX2 t_81 t_90
private theorem c_91 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-458752) (720896) (65536) (65536) t_91 = true := combine_splitX2 (by decide) c_81 c_90
private def t_92 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨-1,4⟩ ⟨144,-60⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.leaf ⟨-1,1⟩ ⟨160,-32⟩ ⟨0,0⟩ 5)) (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨1,-1⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.splitY3 .skip (.leaf ⟨-5,8⟩ ⟨212,-8⟩ ⟨0,0⟩ 6))))
private theorem c_92 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-327680) (720896) (65536) (65536) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitX3 t_91 t_92
private theorem c_93 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-393216) (720896) (131072) (65536) t_93 = true := combine_splitX3 (by decide) c_91 c_92
private def t_94 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨-1,9⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨208,12⟩ ⟨2,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨1,-1⟩ 2))) (.splitY3 (.leaf ⟨-1,6⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-2,0⟩ ⟨204,28⟩ ⟨2,-1⟩ 4)))
private theorem c_94 : checkTwoVarTree true (-98304) (1015808) (32768) (32768) (-458752) (720896) (65536) (65536) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨-1,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨-2,0⟩ ⟨184,72⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨-2,1⟩ ⟨200,-24⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨-1,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨-2,0⟩ ⟨204,12⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))
private theorem c_95 : checkTwoVarTree true (-32768) (1015808) (32768) (32768) (-458752) (720896) (65536) (65536) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitX2 t_94 t_95
private theorem c_96 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (-458752) (720896) (65536) (65536) t_96 = true := combine_splitX2 (by decide) c_94 c_95
private def t_97 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6))
private theorem c_97 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (-327680) (720896) (65536) (65536) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitX3 t_96 t_97
private theorem c_98 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (-393216) (720896) (131072) (65536) t_98 = true := combine_splitX3 (by decide) c_96 c_97
private def t_99 : TwoVarTree := .splitY2 t_93 t_98
private theorem c_99 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-393216) (720896) (131072) (65536) t_99 = true := combine_splitY2 (by decide) c_93 c_98
private def t_100 : TwoVarTree := .splitX2 t_78 t_99
private theorem c_100 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (-393216) (720896) (131072) (65536) t_100 = true := combine_splitX2 (by decide) c_78 c_99
private def t_101 : TwoVarTree := .splitY2 t_67 t_100
private theorem c_101 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-393216) (720896) (131072) (65536) t_101 = true := combine_splitY2 (by decide) c_67 c_100
private def t_102 : TwoVarTree := .splitX2 t_24 t_101
private theorem c_102 : checkTwoVarTree true (-262144) (917504) (262144) (131072) (-393216) (720896) (131072) (65536) t_102 = true := combine_splitX2 (by decide) c_24 c_101
private def t_103 : TwoVarTree := .splitY2 t_1 t_102
private theorem c_103 : checkTwoVarTree true (-262144) (786432) (262144) (262144) (-393216) (720896) (131072) (65536) t_103 = true := combine_splitY2 (by decide) c_1 c_102
private def t_104 : TwoVarTree := .splitY3 t_0 t_103
private theorem c_104 : checkTwoVarTree true (-262144) (786432) (262144) (262144) (-393216) (655360) (131072) (131072) t_104 = true := combine_splitY3 (by decide) c_0 c_103
private def t_105 : TwoVarTree := .skip
private theorem c_105 : checkTwoVarTree true (-262144) (786432) (262144) (262144) (-131072) (655360) (131072) (131072) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitX3 t_104 t_105
private theorem c_106 : checkTwoVarTree true (-262144) (786432) (262144) (262144) (-262144) (655360) (262144) (131072) t_106 = true := combine_splitX3 (by decide) c_104 c_105

def s3_tree_105 : TwoVarTree := t_106
theorem s3_cert_105 : checkTwoVarTree true (-262144) (786432) (262144) (262144) (-262144) (655360) (262144) (131072) s3_tree_105 = true := c_106

end DualSmale
