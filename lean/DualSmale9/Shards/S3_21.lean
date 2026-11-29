import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7))
private theorem c_0 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (65536) (851968) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨128,18⟩ ⟨-1,0⟩ ⟨-2,-4⟩ 2) (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨96,0⟩ ⟨0,0⟩ ⟨-1,-15⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))))
private theorem c_1 : checkTwoVarTree true (-917504) (65536) (131072) (65536) (196608) (851968) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_2 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (196608) (819200) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-2,-7⟩ 5)
private theorem c_3 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (163840) (884736) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)
private theorem c_4 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (229376) (884736) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨-3,-1⟩ ⟨156,-16⟩ ⟨-1,13⟩ 2) (.leaf ⟨-1,0⟩ ⟨50,-14⟩ ⟨0,3⟩ 2))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨2,15⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨42,-121⟩ 3)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_5 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (229376) (884736) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)
private theorem c_6 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (229376) (884736) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (229376) (884736) (32768) (32768) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitY2 t_4 t_7
private theorem c_8 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (229376) (884736) (32768) (32768) t_8 = true := combine_splitY2 (by decide) c_4 c_7
private def t_9 : TwoVarTree := .splitX3 t_3 t_8
private theorem c_9 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (196608) (884736) (65536) (32768) t_9 = true := combine_splitX3 (by decide) c_3 c_8
private def t_10 : TwoVarTree := .splitY3 t_2 t_9
private theorem c_10 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (196608) (851968) (65536) (65536) t_10 = true := combine_splitY3 (by decide) c_2 c_9
private def t_11 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-2,-7⟩ 5) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-6,-29⟩ 1) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨20,-61⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,-48⟩ 4)) .skip)))))
private theorem c_11 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (196608) (851968) (65536) (65536) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (196608) (851968) (65536) (65536) t_12 = true := combine_splitX2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitY2 t_1 t_12
private theorem c_13 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (196608) (851968) (65536) (65536) t_13 = true := combine_splitY2 (by decide) c_1 c_12
private def t_14 : TwoVarTree := .splitX3 t_0 t_13
private theorem c_14 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (131072) (851968) (131072) (65536) t_14 = true := combine_splitX3 (by decide) c_0 c_13
private def t_15 : TwoVarTree := .skip
private theorem c_15 : checkTwoVarTree true (-655360) (131072) (131072) (131072) (131072) (851968) (131072) (65536) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (-786432) (131072) (262144) (131072) (131072) (851968) (131072) (65536) t_16 = true := combine_splitX2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))))
private theorem c_17 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (65536) (851968) (65536) (65536) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_18 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (196608) (819200) (65536) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)
private theorem c_19 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (163840) (884736) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-5,-30⟩ 3)
private theorem c_20 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (229376) (868352) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨37,-122⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨41,-116⟩ 3))) (.splitX2 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨37,-122⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨43,-120⟩ 4))))
private theorem c_21 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (229376) (901120) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨39,-122⟩ 5) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨41,-114⟩ 2) (.leaf ⟨1,2⟩ ⟨1,-1⟩ ⟨168,-30⟩ 4)) (.splitX2 (.splitX3 (.leaf ⟨0,4⟩ ⟨1,-3⟩ ⟨166,-16⟩ 3) (.leaf ⟨0,8⟩ ⟨1,-3⟩ ⟨140,-16⟩ 4)) (.leaf ⟨-1,5⟩ ⟨1,-1⟩ ⟨154,0⟩ 7)))))
private theorem c_22 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (229376) (901120) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (229376) (901120) (32768) (16384) t_23 = true := combine_splitX2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.splitX2 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨37,-122⟩ 3) (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leafQ3 3))) (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨54,0⟩ ⟨-2,0⟩ ⟨-2,-25⟩ 3) (.leafQ3 3)) (.splitY3 (.leaf ⟨-2,0⟩ ⟨50,-10⟩ ⟨0,7⟩ 4) (.leaf ⟨1,3⟩ ⟨1,-2⟩ ⟨98,-6⟩ 3)))))))
private theorem c_24 : checkTwoVarTree true (-1015808) (344064) (32768) (16384) (229376) (901120) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY2 (.leaf ⟨-2,0⟩ ⟨49,-8⟩ ⟨0,8⟩ 4) .skip) (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-3,13⟩ 5)) .skip)))
private theorem c_25 : checkTwoVarTree true (-1015808) (376832) (32768) (16384) (229376) (901120) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (229376) (901120) (32768) (16384) t_26 = true := combine_splitY2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-6,-29⟩ 1) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨19,-61⟩ 2)) (.splitY3 (.splitY2 (.leaf ⟨0,3⟩ ⟨1,-1⟩ ⟨108,16⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-8,-49⟩ 5)) (.leaf ⟨2,2⟩ ⟨1,-1⟩ ⟨158,-4⟩ 6)))
private theorem c_27 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (229376) (901120) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (229376) (901120) (32768) (16384) t_28 = true := combine_splitX2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitY2 t_23 t_28
private theorem c_29 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (229376) (901120) (32768) (16384) t_29 = true := combine_splitY2 (by decide) c_23 c_28
private def t_30 : TwoVarTree := .splitY3 t_20 t_29
private theorem c_30 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (229376) (884736) (32768) (32768) t_30 = true := combine_splitY3 (by decide) c_20 c_29
private def t_31 : TwoVarTree := .splitX3 t_19 t_30
private theorem c_31 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (196608) (884736) (65536) (32768) t_31 = true := combine_splitX3 (by decide) c_19 c_30
private def t_32 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)
private theorem c_32 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (163840) (884736) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_33 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (229376) (868352) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨41,-121⟩ 7) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,-48⟩ 3)) (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) .skip))
private theorem c_34 : checkTwoVarTree true (-851968) (294912) (65536) (32768) (229376) (901120) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-6,-29⟩ 1) (.splitY2 (.splitX2 (.leaf ⟨23,60⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨23,60⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.leaf ⟨0,9⟩ ⟨1,0⟩ ⟨140,16⟩ 3)))
private theorem c_35 : checkTwoVarTree true (-884736) (360448) (32768) (32768) (212992) (901120) (16384) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,-50⟩ 1) (.splitY2 (.splitX2 (.leaf ⟨0,2⟩ ⟨1,-1⟩ ⟨158,16⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨148,40⟩ 3) (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨178,32⟩ 3))) (.splitX2 (.splitX3 (.leafQ3 3) (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨140,32⟩ 3)) (.splitX3 (.leafQ3 3) (.leaf ⟨0,9⟩ ⟨0,-3⟩ ⟨160,-16⟩ 4)))))
private theorem c_36 : checkTwoVarTree true (-884736) (360448) (32768) (32768) (245760) (901120) (16384) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX3 t_35 t_36
private theorem c_37 : checkTwoVarTree true (-884736) (360448) (32768) (32768) (229376) (901120) (32768) (16384) t_37 = true := combine_splitX3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitY3 (.leaf ⟨38,89⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨6,15⟩ ⟨0,0⟩ ⟨32,0⟩ 7) .skip) (.splitX2 (.leafQ3 6) .skip)))
private theorem c_38 : checkTwoVarTree true (-819200) (360448) (32768) (32768) (212992) (901120) (16384) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-2⟩ ⟨128,0⟩ 3) (.leaf ⟨27,94⟩ ⟨0,0⟩ ⟨128,0⟩ 2)) .skip) (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,-51⟩ 1) (.leaf ⟨5,100⟩ ⟨0,0⟩ ⟨128,0⟩ 2)) .skip)) (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨0,1⟩ ⟨0,-3⟩ ⟨150,0⟩ 4) (.leaf ⟨0,3⟩ ⟨1,-2⟩ ⟨212,48⟩ 3)) .skip)))
private theorem c_39 : checkTwoVarTree true (-819200) (360448) (32768) (32768) (245760) (901120) (16384) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX3 t_38 t_39
private theorem c_40 : checkTwoVarTree true (-819200) (360448) (32768) (32768) (229376) (901120) (32768) (16384) t_40 = true := combine_splitX3 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitX2 t_37 t_40
private theorem c_41 : checkTwoVarTree true (-851968) (360448) (65536) (32768) (229376) (901120) (32768) (16384) t_41 = true := combine_splitX2 (by decide) c_37 c_40
private def t_42 : TwoVarTree := .splitY2 t_34 t_41
private theorem c_42 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (229376) (901120) (32768) (16384) t_42 = true := combine_splitY2 (by decide) c_34 c_41
private def t_43 : TwoVarTree := .splitY3 t_33 t_42
private theorem c_43 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (229376) (884736) (32768) (32768) t_43 = true := combine_splitY3 (by decide) c_33 c_42
private def t_44 : TwoVarTree := .splitX3 t_32 t_43
private theorem c_44 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (196608) (884736) (65536) (32768) t_44 = true := combine_splitX3 (by decide) c_32 c_43
private def t_45 : TwoVarTree := .splitX2 t_31 t_44
private theorem c_45 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (196608) (884736) (65536) (32768) t_45 = true := combine_splitX2 (by decide) c_31 c_44
private def t_46 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨170,2⟩ ⟨-4,0⟩ ⟨-1,-5⟩ 2) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-4,-13⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-5,-30⟩ 2) (.splitX3 (.splitY3 (.leaf ⟨23,60⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leafQ3 6)) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-8,-49⟩ 5) (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨152,8⟩ 4))))))
private theorem c_46 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (196608) (884736) (65536) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .skip
private theorem c_47 : checkTwoVarTree true (-1015808) (491520) (32768) (32768) (196608) (884736) (65536) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitX2 .skip (.splitY3 (.leaf ⟨176,0⟩ ⟨-8,0⟩ ⟨-4,-15⟩ 3) (.splitX3 (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-2,-7⟩ 1) (.splitX3 (.leaf ⟨1,5⟩ ⟨-1,-8⟩ ⟨178,0⟩ 3) (.leaf ⟨0,0⟩ ⟨27,-58⟩ ⟨128,0⟩ 4))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨33,-124⟩ 3))))
private theorem c_48 : checkTwoVarTree true (-950272) (475136) (32768) (16384) (163840) (884736) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨32,0⟩ ⟨-1,32⟩ 5)) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨30,-91⟩ ⟨128,0⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨24,-59⟩ ⟨128,0⟩ 3) (.leaf ⟨0,0⟩ ⟨4,-65⟩ ⟨128,0⟩ 3))))))
private theorem c_49 : checkTwoVarTree true (-950272) (507904) (32768) (16384) (163840) (884736) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY2 t_48 t_49
private theorem c_50 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (163840) (884736) (32768) (32768) t_50 = true := combine_splitY2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-5,-29⟩ 2) (.splitX2 .skip (.splitX3 (.leaf ⟨-4,0⟩ ⟨142,-18⟩ ⟨0,9⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-6,31⟩ 4))))
private theorem c_51 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (229376) (868352) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.leafQ3 6)) (.splitX2 .skip (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 3)) .skip) (.leafQ3 4)))) (.splitY2 (.splitY3 (.splitX2 .skip (.leafQ3 3)) (.leafQ3 3)) (.splitX2 .skip (.leafQ3 4))))
private theorem c_52 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (229376) (901120) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY3 t_51 t_52
private theorem c_53 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (229376) (884736) (32768) (32768) t_53 = true := combine_splitY3 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitX3 t_50 t_53
private theorem c_54 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (196608) (884736) (65536) (32768) t_54 = true := combine_splitX3 (by decide) c_50 c_53
private def t_55 : TwoVarTree := .splitX2 t_47 t_54
private theorem c_55 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (196608) (884736) (65536) (32768) t_55 = true := combine_splitX2 (by decide) c_47 c_54
private def t_56 : TwoVarTree := .splitY2 t_46 t_55
private theorem c_56 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (196608) (884736) (65536) (32768) t_56 = true := combine_splitY2 (by decide) c_46 c_55
private def t_57 : TwoVarTree := (.leaf ⟨160,-4⟩ ⟨0,2⟩ ⟨-4,-13⟩ 3)
private theorem c_57 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (163840) (868352) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-2,-7⟩ 1) (.leafQ3 8)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,-29⟩ 1) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨36,-123⟩ 2))))
private theorem c_58 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (163840) (901120) (32768) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-2,-7⟩ 1) (.splitY2 (.splitX2 (.leafQ3 5) (.leafQ3 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-65⟩ ⟨128,0⟩ 4) (.leafQ3 4)))) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,-28⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨34,-123⟩ 4)))
private theorem c_59 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (163840) (901120) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leafQ3 4)) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,-29⟩ 1) (.leafQ3 3)))
private theorem c_60 : checkTwoVarTree true (-819200) (491520) (32768) (32768) (163840) (901120) (32768) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitX2 t_59 t_60
private theorem c_61 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (163840) (901120) (32768) (16384) t_61 = true := combine_splitX2 (by decide) c_59 c_60
private def t_62 : TwoVarTree := .splitY2 t_58 t_61
private theorem c_62 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (163840) (901120) (32768) (16384) t_62 = true := combine_splitY2 (by decide) c_58 c_61
private def t_63 : TwoVarTree := .splitY3 t_57 t_62
private theorem c_63 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (163840) (884736) (32768) (32768) t_63 = true := combine_splitY3 (by decide) c_57 c_62
private def t_64 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_64 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (229376) (868352) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-5,-28⟩ 2) (.splitY2 (.leafQ3 5) (.leafQ3 4))) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,-49⟩ 2) (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 4)) (.leafQ3 5))))
private theorem c_65 : checkTwoVarTree true (-884736) (425984) (32768) (32768) (229376) (901120) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨25,59⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨25,59⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.leaf ⟨25,59⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitY2 (.leaf ⟨25,61⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leafQ3 4)))
private theorem c_66 : checkTwoVarTree true (-819200) (425984) (32768) (32768) (212992) (901120) (16384) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-6,-49⟩ 1) (.splitX3 (.leaf ⟨-2,3⟩ ⟨1,-3⟩ ⟨214,74⟩ 3) (.leaf ⟨0,1⟩ ⟨1,-3⟩ ⟨206,68⟩ 4))) (.splitX2 (.leaf ⟨-4,6⟩ ⟨3,-4⟩ ⟨218,90⟩ 6) (.leaf ⟨-2,3⟩ ⟨1,-3⟩ ⟨194,76⟩ 5))) (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨2,-3⟩ ⟨200,86⟩ 4) .skip) (.splitX2 (.leafQ3 3) (.leaf ⟨-2,3⟩ ⟨1,-3⟩ ⟨214,90⟩ 4))))
private theorem c_67 : checkTwoVarTree true (-819200) (425984) (32768) (32768) (245760) (901120) (16384) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitX3 t_66 t_67
private theorem c_68 : checkTwoVarTree true (-819200) (425984) (32768) (32768) (229376) (901120) (32768) (16384) t_68 = true := combine_splitX3 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitX2 t_65 t_68
private theorem c_69 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (229376) (901120) (32768) (16384) t_69 = true := combine_splitX2 (by decide) c_65 c_68
private def t_70 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨24,61⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leafQ3 5)) (.splitY3 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,-48⟩ 2) (.leafQ3 4)) (.leafQ3 4)))
private theorem c_70 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (229376) (901120) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨25,60⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leafQ3 4)) (.splitY3 (.splitY2 (.leaf ⟨1,2⟩ ⟨2,-3⟩ ⟨218,90⟩ 3) (.leaf ⟨1,2⟩ ⟨1,-1⟩ ⟨146,56⟩ 4)) (.splitY2 (.leafQ3 4) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨124,84⟩ 4))))
private theorem c_71 : checkTwoVarTree true (-819200) (491520) (32768) (32768) (229376) (901120) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitX2 t_70 t_71
private theorem c_72 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (229376) (901120) (32768) (16384) t_72 = true := combine_splitX2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .splitY2 t_69 t_72
private theorem c_73 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (229376) (901120) (32768) (16384) t_73 = true := combine_splitY2 (by decide) c_69 c_72
private def t_74 : TwoVarTree := .splitY3 t_64 t_73
private theorem c_74 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (229376) (884736) (32768) (32768) t_74 = true := combine_splitY3 (by decide) c_64 c_73
private def t_75 : TwoVarTree := .splitX3 t_63 t_74
private theorem c_75 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (196608) (884736) (65536) (32768) t_75 = true := combine_splitX3 (by decide) c_63 c_74
private def t_76 : TwoVarTree := .splitX2 t_56 t_75
private theorem c_76 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (196608) (884736) (65536) (32768) t_76 = true := combine_splitX2 (by decide) c_56 c_75
private def t_77 : TwoVarTree := .splitY2 t_45 t_76
private theorem c_77 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (196608) (884736) (65536) (32768) t_77 = true := combine_splitY2 (by decide) c_45 c_76
private def t_78 : TwoVarTree := .splitY3 t_18 t_77
private theorem c_78 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (196608) (851968) (65536) (65536) t_78 = true := combine_splitY3 (by decide) c_18 c_77
private def t_79 : TwoVarTree := .splitX3 t_17 t_78
private theorem c_79 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (131072) (851968) (131072) (65536) t_79 = true := combine_splitX3 (by decide) c_17 c_78
private def t_80 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) .skip) (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))) .skip))
private theorem c_80 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (65536) (851968) (65536) (65536) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_81 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (196608) (819200) (65536) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 8) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) .skip)
private theorem c_82 : checkTwoVarTree true (-655360) (327680) (131072) (65536) (196608) (884736) (65536) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-6,-29⟩ 1) .skip)) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leafQ3 3)) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-6,-29⟩ 1) (.leaf ⟨0,3⟩ ⟨1,-2⟩ ⟨218,24⟩ 6))) .skip)))
private theorem c_83 : checkTwoVarTree true (-720896) (458752) (65536) (65536) (163840) (884736) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-8,-51⟩ 3) .skip) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-4,-25⟩ 3) (.leaf ⟨-2,5⟩ ⟨1,-2⟩ ⟨210,82⟩ 3)) (.splitY3 (.leaf ⟨1,33⟩ ⟨0,0⟩ ⟨64,0⟩ 4) (.splitY2 .skip (.leaf ⟨1,5⟩ ⟨0,-1⟩ ⟨132,-32⟩ 3)))) .skip)))
private theorem c_84 : checkTwoVarTree true (-720896) (458752) (65536) (65536) (229376) (884736) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitX3 t_83 t_84
private theorem c_85 : checkTwoVarTree true (-720896) (458752) (65536) (65536) (196608) (884736) (65536) (32768) t_85 = true := combine_splitX3 (by decide) c_83 c_84
private def t_86 : TwoVarTree := .skip
private theorem c_86 : checkTwoVarTree true (-589824) (458752) (65536) (65536) (196608) (884736) (65536) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitX2 t_85 t_86
private theorem c_87 : checkTwoVarTree true (-655360) (458752) (131072) (65536) (196608) (884736) (65536) (32768) t_87 = true := combine_splitX2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := .splitY2 t_82 t_87
private theorem c_88 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (196608) (884736) (65536) (32768) t_88 = true := combine_splitY2 (by decide) c_82 c_87
private def t_89 : TwoVarTree := .splitY3 t_81 t_88
private theorem c_89 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (196608) (851968) (65536) (65536) t_89 = true := combine_splitY3 (by decide) c_81 c_88
private def t_90 : TwoVarTree := .splitX3 t_80 t_89
private theorem c_90 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (131072) (851968) (131072) (65536) t_90 = true := combine_splitX3 (by decide) c_80 c_89
private def t_91 : TwoVarTree := .splitX2 t_79 t_90
private theorem c_91 : checkTwoVarTree true (-786432) (393216) (262144) (131072) (131072) (851968) (131072) (65536) t_91 = true := combine_splitX2 (by decide) c_79 c_90
private def t_92 : TwoVarTree := .splitY2 t_16 t_91
private theorem c_92 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (131072) (851968) (131072) (65536) t_92 = true := combine_splitY2 (by decide) c_16 c_91

def s3_tree_21 : TwoVarTree := t_92
theorem s3_cert_21 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (131072) (851968) (131072) (65536) s3_tree_21 = true := c_92

end DualSmale
