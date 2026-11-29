import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 2)) .skip)))) .skip)))) .skip)) .skip)
private theorem c_0 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-196608) (983040) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-229376) (950272) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-5,11⟩ ⟨176,32⟩ ⟨0,0⟩ 3))))))) .skip)
private theorem c_2 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-229376) (950272) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-6,11⟩ ⟨152,40⟩ ⟨0,0⟩ 4)))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨-5,11⟩ ⟨154,32⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨-5,11⟩ ⟨136,38⟩ ⟨0,0⟩ 4) (.leaf ⟨-5,11⟩ ⟨160,34⟩ ⟨0,0⟩ 3))))))
private theorem c_3 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-245760) (933888) (16384) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨37,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨-6,11⟩ ⟨170,50⟩ ⟨0,0⟩ 6))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-5,11⟩ ⟨130,32⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨-5,11⟩ ⟨176,48⟩ ⟨0,0⟩ 4) (.leaf ⟨0,4⟩ ⟨69,-4⟩ ⟨0,0⟩ 3)))))
private theorem c_4 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-212992) (933888) (16384) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-229376) (933888) (32768) (16384) t_5 = true := combine_splitX3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .skip
private theorem c_6 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-229376) (966656) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY3 t_5 t_6
private theorem c_7 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-229376) (950272) (32768) (32768) t_7 = true := combine_splitY3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitX2 t_2 t_7
private theorem c_8 : checkTwoVarTree true (196608) (884736) (65536) (32768) (-229376) (950272) (32768) (32768) t_8 = true := combine_splitX2 (by decide) c_2 c_7
private def t_9 : TwoVarTree := .splitY2 t_1 t_8
private theorem c_9 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-229376) (950272) (32768) (32768) t_9 = true := combine_splitY2 (by decide) c_1 c_8
private def t_10 : TwoVarTree := .skip
private theorem c_10 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-163840) (950272) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX3 (.splitX2 .skip (.leaf ⟨-6,11⟩ ⟨188,52⟩ ⟨0,0⟩ 8)) (.splitX2 (.leaf ⟨0,2⟩ ⟨55,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,2⟩ ⟨55,0⟩ ⟨0,0⟩ 4)))) (.splitY2 .skip (.splitX3 (.splitX2 (.leaf ⟨-5,11⟩ ⟨184,32⟩ ⟨0,0⟩ 5) (.leaf ⟨0,2⟩ ⟨37,-4⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨0,2⟩ ⟨55,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,2⟩ ⟨55,2⟩ ⟨0,0⟩ 3)))))) .skip)
private theorem c_11 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-163840) (950272) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .skip
private theorem c_12 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-163840) (933888) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-5,11⟩ ⟨178,50⟩ ⟨0,0⟩ 3)))) (.splitX3 (.splitX2 (.leaf ⟨0,4⟩ ⟨76,-11⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨19,-3⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,1⟩ ⟨28,1⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨29,0⟩ ⟨0,0⟩ 3))))
private theorem c_13 : checkTwoVarTree true (212992) (901120) (16384) (16384) (-163840) (933888) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨-5,11⟩ ⟨148,40⟩ ⟨0,0⟩ 3)) (.splitY2 .skip (.leaf ⟨-5,11⟩ ⟨160,50⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨-5,11⟩ ⟨160,48⟩ ⟨0,0⟩ 6) (.leaf ⟨-5,11⟩ ⟨176,68⟩ ⟨0,0⟩ 4))) (.splitX3 (.splitX2 (.leaf ⟨0,4⟩ ⟨79,-10⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,8⟩ ⟨200,60⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨31,1⟩ ⟨0,0⟩ 4)))
private theorem c_14 : checkTwoVarTree true (245760) (901120) (16384) (16384) (-163840) (933888) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-163840) (933888) (32768) (16384) t_15 = true := combine_splitX2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitY2 t_12 t_15
private theorem c_16 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-163840) (933888) (32768) (16384) t_16 = true := combine_splitY2 (by decide) c_12 c_15
private def t_17 : TwoVarTree := .skip
private theorem c_17 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-163840) (966656) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitY3 t_16 t_17
private theorem c_18 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-163840) (950272) (32768) (32768) t_18 = true := combine_splitY3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitX2 t_11 t_18
private theorem c_19 : checkTwoVarTree true (196608) (884736) (65536) (32768) (-163840) (950272) (32768) (32768) t_19 = true := combine_splitX2 (by decide) c_11 c_18
private def t_20 : TwoVarTree := .splitY2 t_10 t_19
private theorem c_20 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-163840) (950272) (32768) (32768) t_20 = true := combine_splitY2 (by decide) c_10 c_19
private def t_21 : TwoVarTree := .splitX3 t_9 t_20
private theorem c_21 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-196608) (950272) (65536) (32768) t_21 = true := combine_splitX3 (by decide) c_9 c_20
private def t_22 : TwoVarTree := .skip
private theorem c_22 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-196608) (1015808) (65536) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY3 t_21 t_22
private theorem c_23 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-196608) (983040) (65536) (65536) t_23 = true := combine_splitY3 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitX2 t_0 t_23
private theorem c_24 : checkTwoVarTree true (131072) (851968) (131072) (65536) (-196608) (983040) (65536) (65536) t_24 = true := combine_splitX2 (by decide) c_0 c_23
private def t_25 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 6) (.leafQ3 3)) (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨200,-16⟩ ⟨2,-1⟩ 3))) (.splitX2 (.leafQ3 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5))) (.splitY2 .skip (.splitX2 (.leafQ3 4) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨7,-3⟩ 3))))
private theorem c_25 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-245760) (933888) (16384) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leaf ⟨0,2⟩ ⟨200,-16⟩ ⟨3,-1⟩ 4) (.leafQ3 3))) (.leaf ⟨0,0⟩ ⟨176,-4⟩ ⟨11,-4⟩ 4)) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 6))))
private theorem c_26 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-212992) (933888) (16384) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX3 t_25 t_26
private theorem c_27 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-229376) (933888) (32768) (16384) t_27 = true := combine_splitX3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 .skip (.splitY3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) .skip)) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨67,-3⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨30,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨31,0⟩ ⟨0,0⟩ 4))) (.splitX3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 6) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3))))
private theorem c_28 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-229376) (933888) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 8)) (.splitY2 (.leaf ⟨0,2⟩ ⟨206,28⟩ ⟨2,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)))
private theorem c_29 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-229376) (933888) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-229376) (933888) (32768) (16384) t_30 = true := combine_splitY2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitX2 t_27 t_30
private theorem c_31 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-229376) (933888) (32768) (16384) t_31 = true := combine_splitX2 (by decide) c_27 c_30
private def t_32 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨192,-24⟩ ⟨7,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨192,-28⟩ ⟨5,-2⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨7,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨6,-3⟩ 2)) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨5,-3⟩ 2)))
private theorem c_32 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-229376) (933888) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-229376) (933888) (32768) (16384) t_33 = true := combine_splitY2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨2,-1⟩ 4) (.leafQ3 8)))) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 4))) .skip))
private theorem c_34 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-229376) (966656) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨204,-24⟩ ⟨4,-3⟩ 4)) (.splitY3 (.leaf ⟨0,0⟩ ⟨192,-16⟩ ⟨2,-1⟩ 3) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨6,-3⟩ 5)))) (.splitY2 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 7)) (.leaf ⟨0,2⟩ ⟨204,28⟩ ⟨2,-1⟩ 6))))
private theorem c_35 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-229376) (966656) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX2 t_34 t_35
private theorem c_36 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-229376) (966656) (32768) (16384) t_36 = true := combine_splitX2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨11,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨192,-24⟩ ⟨3,-2⟩ 2)) (.splitY2 (.splitX2 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 3)) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨11,-4⟩ 2))) (.splitY3 (.leafQ3 4) (.leafQ3 4)))
private theorem c_37 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (-229376) (966656) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨208,-4⟩ ⟨9,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨4,-1⟩ 4)) (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨7,-3⟩ 4))
private theorem c_38 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (-229376) (966656) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-229376) (966656) (32768) (16384) t_39 = true := combine_splitX2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitY2 t_36 t_39
private theorem c_40 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-229376) (966656) (32768) (16384) t_40 = true := combine_splitY2 (by decide) c_36 c_39
private def t_41 : TwoVarTree := .splitY3 t_33 t_40
private theorem c_41 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-229376) (950272) (32768) (32768) t_41 = true := combine_splitY3 (by decide) c_33 c_40
private def t_42 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 5) (.leafQ3 3)) (.leafQ3 7)) (.leafQ3 4))
private theorem c_42 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-163840) (933888) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-12⟩ ⟨3,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨204,-16⟩ ⟨2,-1⟩ 4)) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,2⟩ ⟨200,-4⟩ ⟨8,-3⟩ 3) .skip) (.leafQ3 4)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)))) (.splitX2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨11,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨13,-5⟩ 3)))
private theorem c_43 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-180224) (933888) (16384) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) (.leaf ⟨0,0⟩ ⟨188,-20⟩ ⟨11,-4⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨7,-2⟩ 3)) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨0,2⟩ ⟨200,-16⟩ ⟨3,-1⟩ 5)) (.leaf ⟨0,0⟩ ⟨176,-4⟩ ⟨11,-4⟩ 4)))
private theorem c_44 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-147456) (933888) (16384) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitX3 t_43 t_44
private theorem c_45 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-163840) (933888) (32768) (16384) t_45 = true := combine_splitX3 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitX2 t_42 t_45
private theorem c_46 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-163840) (933888) (32768) (16384) t_46 = true := combine_splitX2 (by decide) c_42 c_45
private def t_47 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨200,-20⟩ ⟨7,-3⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2)))
private theorem c_47 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-163840) (933888) (32768) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-163840) (933888) (32768) (16384) t_48 = true := combine_splitY2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 4)) (.leafQ3 3))
private theorem c_49 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-163840) (966656) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨40,0⟩ ⟨3,-1⟩ 3))) (.splitY2 .skip (.splitX2 (.leafQ3 5) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨2,-1⟩ 5))))
private theorem c_50 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-180224) (966656) (16384) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 .skip (.leafQ3 4))) (.splitX2 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 3))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨15,-4⟩ 3))))
private theorem c_51 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-147456) (966656) (16384) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX3 t_50 t_51
private theorem c_52 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-163840) (966656) (32768) (16384) t_52 = true := combine_splitX3 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitX2 t_49 t_52
private theorem c_53 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-163840) (966656) (32768) (16384) t_53 = true := combine_splitX2 (by decide) c_49 c_52
private def t_54 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨11,-4⟩ 5) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨3,-2⟩ 2)) (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 3) (.leafQ3 6))))
private theorem c_54 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-163840) (966656) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-163840) (966656) (32768) (16384) t_55 = true := combine_splitY2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitY3 t_48 t_55
private theorem c_56 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-163840) (950272) (32768) (32768) t_56 = true := combine_splitY3 (by decide) c_48 c_55
private def t_57 : TwoVarTree := .splitX3 t_41 t_56
private theorem c_57 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-196608) (950272) (65536) (32768) t_57 = true := combine_splitX3 (by decide) c_41 c_56
private def t_58 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨0,4⟩ ⟨75,-8⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨0,1⟩ ⟨28,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,2⟩ ⟨55,0⟩ ⟨0,0⟩ 3))) (.splitX3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,1⟩ ⟨67,-3⟩ ⟨0,0⟩ 3)))
private theorem c_58 : checkTwoVarTree true (147456) (933888) (16384) (16384) (-229376) (933888) (32768) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,4⟩ ⟨75,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨0,2⟩ ⟨37,-6⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨0,2⟩ ⟨55,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,2⟩ ⟨55,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨0,1⟩ ⟨36,-4⟩ ⟨0,0⟩ 8))
private theorem c_59 : checkTwoVarTree true (180224) (933888) (16384) (16384) (-229376) (933888) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX2 t_58 t_59
private theorem c_60 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-229376) (933888) (32768) (16384) t_60 = true := combine_splitX2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,2⟩ ⟨57,0⟩ ⟨0,0⟩ 5)))))
private theorem c_61 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-229376) (966656) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitY3 t_60 t_61
private theorem c_62 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-229376) (950272) (32768) (32768) t_62 = true := combine_splitY3 (by decide) c_60 c_61
private def t_63 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨35,-3⟩ ⟨0,0⟩ 5) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨208,-16⟩ ⟨2,-1⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨35,-2⟩ ⟨0,0⟩ 4)) (.splitY3 (.leaf ⟨0,2⟩ ⟨200,-28⟩ ⟨5,-3⟩ 3) .skip))))
private theorem c_63 : checkTwoVarTree true (147456) (933888) (16384) (16384) (-163840) (950272) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨35,-2⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨204,28⟩ ⟨2,-1⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨34,-2⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨35,-3⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 5))))
private theorem c_64 : checkTwoVarTree true (180224) (933888) (16384) (16384) (-163840) (950272) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX2 t_63 t_64
private theorem c_65 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-163840) (950272) (32768) (32768) t_65 = true := combine_splitX2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitX3 t_62 t_65
private theorem c_66 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-196608) (950272) (65536) (32768) t_66 = true := combine_splitX3 (by decide) c_62 c_65
private def t_67 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨206,28⟩ ⟨2,-1⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 5))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,2⟩ ⟨204,28⟩ ⟨2,-1⟩ 4)))
private theorem c_67 : checkTwoVarTree true (147456) (966656) (16384) (16384) (-229376) (950272) (32768) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨212,8⟩ ⟨1,-1⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨70,-7⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨0,1⟩ ⟨67,-3⟩ ⟨0,0⟩ 6))
private theorem c_68 : checkTwoVarTree true (180224) (966656) (16384) (16384) (-229376) (950272) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitX2 t_67 t_68
private theorem c_69 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-229376) (950272) (32768) (32768) t_69 = true := combine_splitX2 (by decide) c_67 c_68
private def t_70 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨192,-20⟩ ⟨11,-5⟩ 3) (.leaf ⟨0,2⟩ ⟨204,0⟩ ⟨2,-1⟩ 6)) (.leaf ⟨0,0⟩ ⟨208,-16⟩ ⟨1,-1⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,2⟩ ⟨204,28⟩ ⟨2,-1⟩ 4)) (.leaf ⟨0,0⟩ ⟨208,0⟩ ⟨2,-1⟩ 3)))
private theorem c_70 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-163840) (950272) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitX3 t_69 t_70
private theorem c_71 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-196608) (950272) (65536) (32768) t_71 = true := combine_splitX3 (by decide) c_69 c_70
private def t_72 : TwoVarTree := .splitY2 t_66 t_71
private theorem c_72 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-196608) (950272) (65536) (32768) t_72 = true := combine_splitY2 (by decide) c_66 c_71
private def t_73 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-5,11⟩ ⟨214,36⟩ ⟨0,0⟩ 3) (.leaf ⟨-4,9⟩ ⟨206,54⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨32,1⟩ ⟨0,0⟩ 5)) .skip) (.splitY3 (.leaf ⟨-1,4⟩ ⟨192,40⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-2,7⟩ ⟨192,28⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨0,1⟩ ⟨31,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨33,0⟩ ⟨0,0⟩ 4)))))
private theorem c_73 : checkTwoVarTree true (212992) (933888) (16384) (16384) (-229376) (950272) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-3,9⟩ ⟨208,46⟩ ⟨0,0⟩ 6) (.leaf ⟨0,1⟩ ⟨34,-1⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.leaf ⟨-1,2⟩ ⟨150,28⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨28,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,8⟩ ⟨192,8⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨0,1⟩ ⟨33,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨33,-1⟩ ⟨0,0⟩ 3)))))
private theorem c_74 : checkTwoVarTree true (245760) (933888) (16384) (16384) (-229376) (950272) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX2 t_73 t_74
private theorem c_75 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-229376) (950272) (32768) (32768) t_75 = true := combine_splitX2 (by decide) c_73 c_74
private def t_76 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,2⟩ ⟨57,0⟩ ⟨0,0⟩ 5)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨150,8⟩ ⟨1,-1⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4))))
private theorem c_76 : checkTwoVarTree true (212992) (933888) (16384) (16384) (-163840) (950272) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨67,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨55,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,8⟩ ⟨192,24⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨0,1⟩ ⟨29,1⟩ ⟨0,0⟩ 4) (.leaf ⟨0,2⟩ ⟨61,2⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨150,8⟩ ⟨3,-1⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,4⟩ ⟨154,-12⟩ ⟨6,-5⟩ 4))))
private theorem c_77 : checkTwoVarTree true (245760) (933888) (16384) (16384) (-163840) (950272) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-163840) (950272) (32768) (32768) t_78 = true := combine_splitX2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitX3 t_75 t_78
private theorem c_79 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-196608) (950272) (65536) (32768) t_79 = true := combine_splitX3 (by decide) c_75 c_78
private def t_80 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,4⟩ ⟨216,-40⟩ ⟨5,-3⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 6) (.leaf ⟨0,1⟩ ⟨65,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨0,2⟩ ⟨212,-16⟩ ⟨1,-1⟩ 5)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨0,0⟩ ⟨152,-12⟩ ⟨1,0⟩ 4)))
private theorem c_80 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-229376) (950272) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨204,28⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨150,-8⟩ ⟨3,-1⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨208,56⟩ ⟨2,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨140,-10⟩ ⟨1,-1⟩ 3)))
private theorem c_81 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-163840) (950272) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX3 t_80 t_81
private theorem c_82 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-196608) (950272) (65536) (32768) t_82 = true := combine_splitX3 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .splitY2 t_79 t_82
private theorem c_83 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-196608) (950272) (65536) (32768) t_83 = true := combine_splitY2 (by decide) c_79 c_82
private def t_84 : TwoVarTree := .splitX2 t_72 t_83
private theorem c_84 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-196608) (950272) (65536) (32768) t_84 = true := combine_splitX2 (by decide) c_72 c_83
private def t_85 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨150,-8⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨148,6⟩ ⟨3,-1⟩ 6)) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨6,-3⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨140,0⟩ ⟨3,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨5,-3⟩ 2)) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨5,-3⟩ 3)))
private theorem c_85 : checkTwoVarTree true (163840) (1015808) (32768) (32768) (-196608) (950272) (65536) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨192,84⟩ ⟨4,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨208,44⟩ ⟨2,-1⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨3,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨140,0⟩ ⟨5,-3⟩ 3))) (.splitX3 (.leaf ⟨0,0⟩ ⟨204,4⟩ ⟨2,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨1,-1⟩ 2)))
private theorem c_86 : checkTwoVarTree true (229376) (1015808) (32768) (32768) (-196608) (950272) (65536) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitX2 t_85 t_86
private theorem c_87 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-196608) (950272) (65536) (32768) t_87 = true := combine_splitX2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := .splitY2 t_84 t_87
private theorem c_88 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-196608) (950272) (65536) (32768) t_88 = true := combine_splitY2 (by decide) c_84 c_87
private def t_89 : TwoVarTree := .splitX2 t_57 t_88
private theorem c_89 : checkTwoVarTree true (131072) (983040) (131072) (65536) (-196608) (950272) (65536) (32768) t_89 = true := combine_splitX2 (by decide) c_57 c_88
private def t_90 : TwoVarTree := .skip
private theorem c_90 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-229376) (999424) (32768) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨7,-2⟩ 3)) (.leafQ3 5)) (.splitY2 .skip (.leafQ3 4))) (.leafQ3 5))
private theorem c_91 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (-229376) (999424) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨192,-20⟩ ⟨8,-3⟩ 4) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨15,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨128,16⟩ ⟨7,-2⟩ 5))) (.splitY2 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨1,-1⟩ 4)) (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨1,-1⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨15,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨15,-5⟩ 4)))
private theorem c_92 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (-229376) (999424) (32768) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitX2 t_91 t_92
private theorem c_93 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-229376) (999424) (32768) (16384) t_93 = true := combine_splitX2 (by decide) c_91 c_92
private def t_94 : TwoVarTree := .splitY2 t_90 t_93
private theorem c_94 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-229376) (999424) (32768) (16384) t_94 = true := combine_splitY2 (by decide) c_90 c_93
private def t_95 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 3)) .skip) (.leafQ3 4)) (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨44,0⟩ ⟨15,-5⟩ 3) (.leafQ3 4)) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨15,-5⟩ 5)))))
private theorem c_95 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-229376) (1032192) (32768) (16384) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitY3 t_94 t_95
private theorem c_96 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-229376) (1015808) (32768) (32768) t_96 = true := combine_splitY3 (by decide) c_94 c_95
private def t_97 : TwoVarTree := (.splitX2 .skip (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leafQ3 6))) .skip)))
private theorem c_97 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-163840) (999424) (32768) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitX3 (.leafQ3 2) (.leafQ3 2))
private theorem c_98 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (-163840) (999424) (32768) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 3)) (.leaf ⟨0,0⟩ ⟨184,0⟩ ⟨11,-4⟩ 2)) (.splitY2 (.splitX2 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨7,-2⟩ 3)) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨13,-4⟩ 3))) (.splitY3 (.leafQ3 5) (.leafQ3 4)))
private theorem c_99 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (-163840) (999424) (32768) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitX2 t_98 t_99
private theorem c_100 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-163840) (999424) (32768) (16384) t_100 = true := combine_splitX2 (by decide) c_98 c_99
private def t_101 : TwoVarTree := .splitY2 t_97 t_100
private theorem c_101 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-163840) (999424) (32768) (16384) t_101 = true := combine_splitY2 (by decide) c_97 c_100
private def t_102 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 5)) (.splitY2 .skip (.leafQ3 4))) (.splitY3 (.leafQ3 4) (.leafQ3 3)))))
private theorem c_102 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-163840) (1032192) (32768) (16384) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitY3 t_101 t_102
private theorem c_103 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-163840) (1015808) (32768) (32768) t_103 = true := combine_splitY3 (by decide) c_101 c_102
private def t_104 : TwoVarTree := .splitX3 t_96 t_103
private theorem c_104 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-196608) (1015808) (65536) (32768) t_104 = true := combine_splitX3 (by decide) c_96 c_103
private def t_105 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))))) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨5,-3⟩ 3)) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨2,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨136,-8⟩ ⟨3,-2⟩ 4)) .skip)) (.splitY2 .skip (.splitX3 (.leaf ⟨0,4⟩ ⟨206,-2⟩ ⟨7,-4⟩ 7) (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨1,-1⟩ 3))))) .skip))
private theorem c_105 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-196608) (1015808) (65536) (32768) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .skip
private theorem c_106 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-196608) (1015808) (65536) (32768) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) .skip)) (.splitY2 .skip (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨-2,4⟩ ⟨216,74⟩ ⟨3,0⟩ 4)) .skip)))
private theorem c_107 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-229376) (1015808) (32768) (32768) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,2⟩ ⟨204,20⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨204,28⟩ ⟨2,-1⟩ 3)) .skip)) (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 5)) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,0⟩ 4) .skip)))
private theorem c_108 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-163840) (1015808) (32768) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitX3 t_107 t_108
private theorem c_109 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-196608) (1015808) (65536) (32768) t_109 = true := combine_splitX3 (by decide) c_107 c_108
private def t_110 : TwoVarTree := .splitY2 t_106 t_109
private theorem c_110 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-196608) (1015808) (65536) (32768) t_110 = true := combine_splitY2 (by decide) c_106 c_109
private def t_111 : TwoVarTree := .splitX2 t_105 t_110
private theorem c_111 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-196608) (1015808) (65536) (32768) t_111 = true := combine_splitX2 (by decide) c_105 c_110
private def t_112 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,2⟩ ⟨204,20⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨204,28⟩ ⟨2,-1⟩ 3)) .skip) (.leaf ⟨0,0⟩ ⟨200,16⟩ ⟨4,-1⟩ 4)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,4⟩ ⟨212,8⟩ ⟨7,-3⟩ 5) (.leaf ⟨0,0⟩ ⟨208,4⟩ ⟨2,-1⟩ 3)) .skip) (.leaf ⟨0,0⟩ ⟨150,16⟩ ⟨5,-1⟩ 4)))
private theorem c_112 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-229376) (1015808) (32768) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨2,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-5⟩ 3)) (.splitX3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨14,-5⟩ 3)) (.splitY3 (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨7,-2⟩ 4) .skip))) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨208,0⟩ ⟨2,-1⟩ 3) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 3))))
private theorem c_113 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-163840) (1015808) (32768) (32768) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitX3 t_112 t_113
private theorem c_114 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-196608) (1015808) (65536) (32768) t_114 = true := combine_splitX3 (by decide) c_112 c_113
private def t_115 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨14,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨7,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨15,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨13,-5⟩ 4)))
private theorem c_115 : checkTwoVarTree true (163840) (1032192) (32768) (16384) (-196608) (1015808) (65536) (32768) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := .splitY2 t_114 t_115
private theorem c_116 : checkTwoVarTree true (163840) (1015808) (32768) (32768) (-196608) (1015808) (65536) (32768) t_116 = true := combine_splitY2 (by decide) c_114 c_115
private def t_117 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,2⟩ ⟨152,4⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨0,-1⟩ 3)) .skip) (.leaf ⟨0,0⟩ ⟨204,-44⟩ ⟨5,-4⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨204,-52⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨204,-44⟩ ⟨6,-5⟩ 3)))
private theorem c_117 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-229376) (1015808) (32768) (32768) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨140,26⟩ ⟨3,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨204,16⟩ ⟨2,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨120,0⟩ ⟨7,-3⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨150,8⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨120,0⟩ ⟨7,-3⟩ 3)))
private theorem c_118 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-163840) (1015808) (32768) (32768) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := .splitX3 t_117 t_118
private theorem c_119 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-196608) (1015808) (65536) (32768) t_119 = true := combine_splitX3 (by decide) c_117 c_118
private def t_120 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨14,-7⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨176,-4⟩ ⟨10,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨7,-3⟩ 3)))
private theorem c_120 : checkTwoVarTree true (229376) (1032192) (32768) (16384) (-196608) (1015808) (65536) (32768) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := .splitY2 t_119 t_120
private theorem c_121 : checkTwoVarTree true (229376) (1015808) (32768) (32768) (-196608) (1015808) (65536) (32768) t_121 = true := combine_splitY2 (by decide) c_119 c_120
private def t_122 : TwoVarTree := .splitX2 t_116 t_121
private theorem c_122 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-196608) (1015808) (65536) (32768) t_122 = true := combine_splitX2 (by decide) c_116 c_121
private def t_123 : TwoVarTree := .splitY2 t_111 t_122
private theorem c_123 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-196608) (1015808) (65536) (32768) t_123 = true := combine_splitY2 (by decide) c_111 c_122
private def t_124 : TwoVarTree := .splitX2 t_104 t_123
private theorem c_124 : checkTwoVarTree true (131072) (983040) (131072) (65536) (-196608) (1015808) (65536) (32768) t_124 = true := combine_splitX2 (by decide) c_104 c_123
private def t_125 : TwoVarTree := .splitY3 t_89 t_124
private theorem c_125 : checkTwoVarTree true (131072) (983040) (131072) (65536) (-196608) (983040) (65536) (65536) t_125 = true := combine_splitY3 (by decide) c_89 c_124
private def t_126 : TwoVarTree := .splitY2 t_24 t_125
private theorem c_126 : checkTwoVarTree true (131072) (917504) (131072) (131072) (-196608) (983040) (65536) (65536) t_126 = true := combine_splitY2 (by decide) c_24 c_125

def s3_tree_292 : TwoVarTree := t_126
theorem s3_cert_292 : checkTwoVarTree true (131072) (917504) (131072) (131072) (-196608) (983040) (65536) (65536) s3_tree_292 = true := c_126

end DualSmale
