import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leafQ3 4)) (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) (.splitX3 (.splitY3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 5) .skip) (.leafQ3 3)))) .skip) (.splitY3 (.splitY2 .skip (.leafQ3 5)) .skip)))) .skip)
private theorem c_0 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-98304) (950272) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 3)) .skip) (.splitY3 (.leafQ3 3) .skip)))) .skip)
private theorem c_1 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-32768) (950272) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX3 t_0 t_1
private theorem c_2 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-65536) (950272) (65536) (32768) t_2 = true := combine_splitX3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := .skip
private theorem c_3 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-98304) (950272) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 .skip (.splitY3 (.splitX2 (.splitX3 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,8⟩ ⟨208,-8⟩ ⟨22,-9⟩ 7))) (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) .skip))
private theorem c_4 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-114688) (933888) (16384) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,2⟩ ⟨196,-20⟩ ⟨9,-4⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 5)) (.leafQ3 4)) (.splitY2 (.leaf ⟨0,1⟩ ⟨32,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6)))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 2)) .skip) (.splitY3 (.leaf ⟨0,8⟩ ⟨212,0⟩ ⟨23,-7⟩ 5) .skip)))))
private theorem c_5 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-81920) (933888) (16384) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-98304) (933888) (32768) (16384) t_6 = true := combine_splitX3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .skip
private theorem c_7 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-98304) (966656) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-98304) (950272) (32768) (32768) t_8 = true := combine_splitY3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-4,11⟩ ⟨148,44⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-4,11⟩ ⟨176,64⟩ ⟨0,0⟩ 3))))))
private theorem c_9 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-98304) (933888) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,4⟩ ⟨79,-12⟩ ⟨0,0⟩ 3)) (.leaf ⟨-5,11⟩ ⟨192,64⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨0,2⟩ ⟨41,-7⟩ ⟨0,0⟩ 4) (.leaf ⟨0,2⟩ ⟨41,-6⟩ ⟨0,0⟩ 3))) (.splitX3 (.leaf ⟨0,2⟩ ⟨73,-4⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))
private theorem c_10 : checkTwoVarTree true (212992) (901120) (16384) (16384) (-98304) (933888) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨36,-1⟩ ⟨0,0⟩ 4) (.leaf ⟨0,2⟩ ⟨39,-1⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,4⟩ ⟨85,-12⟩ ⟨0,0⟩ 3) (.leaf ⟨0,3⟩ ⟨73,-2⟩ ⟨0,0⟩ 3))) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 5))
private theorem c_11 : checkTwoVarTree true (245760) (901120) (16384) (16384) (-98304) (933888) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-98304) (933888) (32768) (16384) t_12 = true := combine_splitX2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitY2 t_9 t_12
private theorem c_13 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-98304) (933888) (32768) (16384) t_13 = true := combine_splitY2 (by decide) c_9 c_12
private def t_14 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,2⟩ ⟨55,4⟩ ⟨0,0⟩ 6))))))
private theorem c_14 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-98304) (966656) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-98304) (950272) (32768) (32768) t_15 = true := combine_splitY3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitX2 t_8 t_15
private theorem c_16 : checkTwoVarTree true (196608) (884736) (65536) (32768) (-98304) (950272) (32768) (32768) t_16 = true := combine_splitX2 (by decide) c_8 c_15
private def t_17 : TwoVarTree := .splitY2 t_3 t_16
private theorem c_17 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-98304) (950272) (32768) (32768) t_17 = true := combine_splitY2 (by decide) c_3 c_16
private def t_18 : TwoVarTree := .skip
private theorem c_18 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-32768) (933888) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leafQ3 4)))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 5) .skip) (.leafQ3 4))))) (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 4))) (.splitY2 .skip (.splitX2 .skip (.leafQ3 4)))))
private theorem c_19 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-32768) (933888) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨-5,11⟩ ⟨192,80⟩ ⟨0,0⟩ 3)) (.splitY2 .skip (.leaf ⟨-4,11⟩ ⟨208,72⟩ ⟨0,0⟩ 3))))) (.splitX2 (.splitY3 (.leaf ⟨0,2⟩ ⟨200,-20⟩ ⟨9,-4⟩ 5) (.splitX3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitY3 (.leaf ⟨0,2⟩ ⟨200,-20⟩ ⟨7,-2⟩ 3) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))))) (.splitY2 (.leaf ⟨0,1⟩ ⟨31,1⟩ ⟨0,0⟩ 6) (.leaf ⟨0,2⟩ ⟨212,-24⟩ ⟨7,-3⟩ 3))))
private theorem c_20 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-49152) (933888) (16384) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨31,1⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨15,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨13,-4⟩ 3))) (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨192,-28⟩ ⟨7,-4⟩ 3) (.leaf ⟨0,4⟩ ⟨200,0⟩ ⟨17,-4⟩ 5)) (.leafQ3 4)) (.splitY2 (.leaf ⟨0,1⟩ ⟨70,2⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨15,-4⟩ 2)))))
private theorem c_21 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-16384) (933888) (16384) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-32768) (933888) (32768) (16384) t_22 = true := combine_splitX3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitX2 t_19 t_22
private theorem c_23 : checkTwoVarTree true (196608) (884736) (65536) (32768) (-32768) (933888) (32768) (16384) t_23 = true := combine_splitX2 (by decide) c_19 c_22
private def t_24 : TwoVarTree := .splitY2 t_18 t_23
private theorem c_24 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-32768) (933888) (32768) (16384) t_24 = true := combine_splitY2 (by decide) c_18 c_23
private def t_25 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨30,1⟩ ⟨0,0⟩ 4))))) (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨192,-4⟩ ⟨9,-4⟩ 2)) .skip) (.splitY3 (.leaf ⟨0,4⟩ ⟨200,-16⟩ ⟨15,-5⟩ 6) .skip)))) .skip))))
private theorem c_25 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-32768) (966656) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-32768) (950272) (32768) (32768) t_26 = true := combine_splitY3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitX3 t_17 t_26
private theorem c_27 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-65536) (950272) (65536) (32768) t_27 = true := combine_splitX3 (by decide) c_17 c_26
private def t_28 : TwoVarTree := .splitX2 t_2 t_27
private theorem c_28 : checkTwoVarTree true (131072) (851968) (131072) (65536) (-65536) (950272) (65536) (32768) t_28 = true := combine_splitX2 (by decide) c_2 c_27
private def t_29 : TwoVarTree := (.splitX3 (.leafQ3 3) (.leafQ3 2))
private theorem c_29 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-98304) (933888) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 4)) (.leafQ3 3)) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 4)) (.leafQ3 3))) (.splitY3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_30 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-98304) (933888) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX2 t_29 t_30
private theorem c_31 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-98304) (933888) (32768) (16384) t_31 = true := combine_splitX2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitX2 (.splitY2 (.leafQ3 4) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨1,0⟩ 2)) (.splitY2 (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨3,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨3,-1⟩ 2)))
private theorem c_32 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-98304) (933888) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-98304) (933888) (32768) (16384) t_33 = true := combine_splitY2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 4)) (.leafQ3 3)) (.splitY2 .skip (.leafQ3 3))) (.leafQ3 6)))
private theorem c_34 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-98304) (966656) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_35 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-98304) (966656) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitY2 t_34 t_35
private theorem c_36 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-98304) (966656) (32768) (16384) t_36 = true := combine_splitY2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .splitY3 t_33 t_36
private theorem c_37 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-98304) (950272) (32768) (32768) t_37 = true := combine_splitY3 (by decide) c_33 c_36
private def t_38 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨1,0⟩ 3)))
private theorem c_38 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-32768) (933888) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 4) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_39 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-32768) (966656) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY3 t_38 t_39
private theorem c_40 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-32768) (950272) (32768) (32768) t_40 = true := combine_splitY3 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitX3 t_37 t_40
private theorem c_41 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-65536) (950272) (65536) (32768) t_41 = true := combine_splitX3 (by decide) c_37 c_40
private def t_42 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨5,-2⟩ 5) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨15,-4⟩ 4)) (.splitY2 (.leaf ⟨0,4⟩ ⟨212,-20⟩ ⟨11,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨11,-4⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨7,-2⟩ 2) (.leaf ⟨0,0⟩ ⟨192,-24⟩ ⟨7,-4⟩ 2)))
private theorem c_42 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-98304) (933888) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,2⟩ ⟨200,-28⟩ ⟨5,-3⟩ 6) (.leafQ3 7)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨5,-3⟩ 2))) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨11,-4⟩ 4)) (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-5⟩ 3))))
private theorem c_43 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-114688) (966656) (16384) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨5,-2⟩ 4)) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨13,-4⟩ 3)) (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨0,2⟩ ⟨200,-28⟩ ⟨7,-3⟩ 4) .skip) (.splitY3 (.leafQ3 5) .skip))) (.splitX2 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 3))))
private theorem c_44 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-81920) (966656) (16384) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitX3 t_43 t_44
private theorem c_45 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-98304) (966656) (32768) (16384) t_45 = true := combine_splitX3 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitY3 t_42 t_45
private theorem c_46 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-98304) (950272) (32768) (32768) t_46 = true := combine_splitY3 (by decide) c_42 c_45
private def t_47 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨208,-16⟩ ⟨1,-1⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨34,-2⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨35,-3⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,2⟩ ⟨208,-16⟩ ⟨2,-1⟩ 4)))
private theorem c_47 : checkTwoVarTree true (212992) (933888) (16384) (16384) (-98304) (950272) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨204,8⟩ ⟨2,-1⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨36,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨0,2⟩ ⟨73,-2⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨208,16⟩ ⟨2,-1⟩ 3)))
private theorem c_48 : checkTwoVarTree true (245760) (933888) (16384) (16384) (-98304) (950272) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX2 t_47 t_48
private theorem c_49 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-98304) (950272) (32768) (32768) t_49 = true := combine_splitX2 (by decide) c_47 c_48
private def t_50 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨204,-16⟩ ⟨3,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨7,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨6,-3⟩ 5))
private theorem c_50 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-98304) (950272) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-98304) (950272) (32768) (32768) t_51 = true := combine_splitY2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitX2 t_46 t_51
private theorem c_52 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-98304) (950272) (32768) (32768) t_52 = true := combine_splitX2 (by decide) c_46 c_51
private def t_53 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 4) (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨192,-24⟩ ⟨5,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨3,-2⟩ 2)) (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2) (.leafQ3 8)))) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨1,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨2,-1⟩ 2)) (.leaf ⟨0,0⟩ ⟨204,-16⟩ ⟨1,-1⟩ 2)))
private theorem c_53 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-98304) (950272) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitY2 t_52 t_53
private theorem c_54 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-98304) (950272) (32768) (32768) t_54 = true := combine_splitY2 (by decide) c_52 c_53
private def t_55 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨176,-16⟩ ⟨7,-3⟩ 4) (.leafQ3 3)) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 5)) (.leafQ3 3))) (.splitY3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_55 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-32768) (933888) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨176,-4⟩ ⟨11,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨192,-24⟩ ⟨7,-4⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 3))
private theorem c_56 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-32768) (933888) (32768) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitX2 t_55 t_56
private theorem c_57 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-32768) (933888) (32768) (16384) t_57 = true := combine_splitX2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨3,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2))
private theorem c_58 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-32768) (933888) (32768) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitY2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-32768) (933888) (32768) (16384) t_59 = true := combine_splitY2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 5)) (.leafQ3 3)) (.splitY2 (.splitX2 .skip (.leafQ3 5)) (.leafQ3 3))) (.splitY3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_60 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-32768) (966656) (32768) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 3) (.splitX3 (.leaf ⟨0,2⟩ ⟨200,-8⟩ ⟨11,-3⟩ 5) (.leaf ⟨0,0⟩ ⟨192,-24⟩ ⟨5,-2⟩ 4))) (.splitY2 (.leaf ⟨0,2⟩ ⟨148,-8⟩ ⟨5,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨176,-4⟩ ⟨11,-4⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))
private theorem c_61 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-49152) (966656) (16384) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨11,-4⟩ 2)) (.splitY2 (.splitX2 (.leafQ3 5) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨15,-4⟩ 5)) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨13,-4⟩ 3)))
private theorem c_62 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-16384) (966656) (16384) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX3 t_61 t_62
private theorem c_63 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-32768) (966656) (32768) (16384) t_63 = true := combine_splitX3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitX2 t_60 t_63
private theorem c_64 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-32768) (966656) (32768) (16384) t_64 = true := combine_splitX2 (by decide) c_60 c_63
private def t_65 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitY2 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2)))
private theorem c_65 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-32768) (966656) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitY2 t_64 t_65
private theorem c_66 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-32768) (966656) (32768) (16384) t_66 = true := combine_splitY2 (by decide) c_64 c_65
private def t_67 : TwoVarTree := .splitY3 t_59 t_66
private theorem c_67 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-32768) (950272) (32768) (32768) t_67 = true := combine_splitY3 (by decide) c_59 c_66
private def t_68 : TwoVarTree := .splitX3 t_54 t_67
private theorem c_68 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-65536) (950272) (65536) (32768) t_68 = true := combine_splitX3 (by decide) c_54 c_67
private def t_69 : TwoVarTree := .splitX2 t_41 t_68
private theorem c_69 : checkTwoVarTree true (131072) (983040) (131072) (65536) (-65536) (950272) (65536) (32768) t_69 = true := combine_splitX2 (by decide) c_41 c_68
private def t_70 : TwoVarTree := .splitY2 t_28 t_69
private theorem c_70 : checkTwoVarTree true (131072) (917504) (131072) (131072) (-65536) (950272) (65536) (32768) t_70 = true := combine_splitY2 (by decide) c_28 c_69
private def t_71 : TwoVarTree := .skip
private theorem c_71 : checkTwoVarTree true (131072) (851968) (131072) (65536) (-65536) (1015808) (65536) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 .skip (.leafQ3 2)) (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 3)) .skip) (.leafQ3 5))) (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_72 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-98304) (999424) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitY2 .skip (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_73 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-98304) (1032192) (32768) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitY3 t_72 t_73
private theorem c_74 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-98304) (1015808) (32768) (32768) t_74 = true := combine_splitY3 (by decide) c_72 c_73
private def t_75 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.leafQ3 3) (.leafQ3 4))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_75 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-32768) (1015808) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX3 t_74 t_75
private theorem c_76 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-65536) (1015808) (65536) (32768) t_76 = true := combine_splitX3 (by decide) c_74 c_75
private def t_77 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨13,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨116,0⟩ ⟨7,-2⟩ 4))) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨88,0⟩ ⟨15,-4⟩ 4))) (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.leafQ3 2))))))
private theorem c_77 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-98304) (999424) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3))))) (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,1⟩ ⟨67,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,2⟩ ⟨200,-16⟩ ⟨2,-1⟩ 4)) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨7,-3⟩ 3)) (.splitY2 (.splitX3 (.leaf ⟨0,4⟩ ⟨214,0⟩ ⟨9,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨208,0⟩ ⟨2,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨204,-4⟩ ⟨12,-5⟩ 3))))
private theorem c_78 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-98304) (999424) (32768) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitX2 t_77 t_78
private theorem c_79 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-98304) (999424) (32768) (16384) t_79 = true := combine_splitX2 (by decide) c_77 c_78
private def t_80 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨11,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨192,-28⟩ ⟨7,-4⟩ 2)) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨192,0⟩ ⟨11,-4⟩ 2))) (.splitY3 (.leafQ3 6) (.leafQ3 5)))
private theorem c_80 : checkTwoVarTree true (163840) (1015808) (32768) (32768) (-98304) (999424) (32768) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨15,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨12,-5⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨7,-3⟩ 2))
private theorem c_81 : checkTwoVarTree true (229376) (1015808) (32768) (32768) (-98304) (999424) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX2 t_80 t_81
private theorem c_82 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-98304) (999424) (32768) (16384) t_82 = true := combine_splitX2 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .splitY2 t_79 t_82
private theorem c_83 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-98304) (999424) (32768) (16384) t_83 = true := combine_splitY2 (by decide) c_79 c_82
private def t_84 : TwoVarTree := .skip
private theorem c_84 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-98304) (1032192) (32768) (16384) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨76,0⟩ ⟨15,-4⟩ 3)) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨13,-4⟩ 3)) (.splitY2 .skip (.leafQ3 6))) (.splitY3 (.leafQ3 5) (.leafQ3 4)))
private theorem c_85 : checkTwoVarTree true (163840) (1015808) (32768) (32768) (-98304) (1032192) (32768) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨14,-5⟩ 5) (.leaf ⟨0,0⟩ ⟨88,0⟩ ⟨15,-4⟩ 5)) (.splitY2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨14,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-5⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨15,-5⟩ 2) (.leaf ⟨0,0⟩ ⟨176,-4⟩ ⟨11,-5⟩ 2)))
private theorem c_86 : checkTwoVarTree true (229376) (1015808) (32768) (32768) (-98304) (1032192) (32768) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitX2 t_85 t_86
private theorem c_87 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-98304) (1032192) (32768) (16384) t_87 = true := combine_splitX2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := .splitY2 t_84 t_87
private theorem c_88 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-98304) (1032192) (32768) (16384) t_88 = true := combine_splitY2 (by decide) c_84 c_87
private def t_89 : TwoVarTree := .splitY3 t_83 t_88
private theorem c_89 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-98304) (1015808) (32768) (32768) t_89 = true := combine_splitY3 (by decide) c_83 c_88
private def t_90 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 3)) (.splitY2 .skip (.leafQ3 3))) (.splitY3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_90 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-32768) (999424) (32768) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨204,-4⟩ ⟨8,-3⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨31,-8⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-5⟩ 2))) (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨15,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨96,4⟩ ⟨15,-4⟩ 4))))
private theorem c_91 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-49152) (999424) (16384) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨7,-2⟩ 3) .skip) (.splitY3 (.leafQ3 5) .skip))) (.splitX2 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 2))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨31,-8⟩ 4))))
private theorem c_92 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-16384) (999424) (16384) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitX3 t_91 t_92
private theorem c_93 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-32768) (999424) (32768) (16384) t_93 = true := combine_splitX3 (by decide) c_91 c_92
private def t_94 : TwoVarTree := .splitX2 t_90 t_93
private theorem c_94 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-32768) (999424) (32768) (16384) t_94 = true := combine_splitX2 (by decide) c_90 c_93
private def t_95 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨5,-2⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨11,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2))) (.splitY3 (.leafQ3 5) (.leafQ3 5))))
private theorem c_95 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-32768) (999424) (32768) (16384) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitY2 t_94 t_95
private theorem c_96 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-32768) (999424) (32768) (16384) t_96 = true := combine_splitY2 (by decide) c_94 c_95
private def t_97 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨7,-2⟩ 8) (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨7,-2⟩ 5)))) .skip) (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leafQ3 4) (.leafQ3 2)))) .skip)))
private theorem c_97 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-32768) (1032192) (32768) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitX3 (.leafQ3 3) (.leafQ3 2))
private theorem c_98 : checkTwoVarTree true (163840) (1015808) (32768) (32768) (-32768) (1032192) (32768) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 6) (.leaf ⟨0,0⟩ ⟨192,0⟩ ⟨11,-4⟩ 2)) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨92,0⟩ ⟨30,-9⟩ 3)) (.leafQ3 6))) (.splitY3 (.leafQ3 5) (.leafQ3 4)))
private theorem c_99 : checkTwoVarTree true (229376) (1015808) (32768) (32768) (-32768) (1032192) (32768) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitX2 t_98 t_99
private theorem c_100 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-32768) (1032192) (32768) (16384) t_100 = true := combine_splitX2 (by decide) c_98 c_99
private def t_101 : TwoVarTree := .splitY2 t_97 t_100
private theorem c_101 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-32768) (1032192) (32768) (16384) t_101 = true := combine_splitY2 (by decide) c_97 c_100
private def t_102 : TwoVarTree := .splitY3 t_96 t_101
private theorem c_102 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-32768) (1015808) (32768) (32768) t_102 = true := combine_splitY3 (by decide) c_96 c_101
private def t_103 : TwoVarTree := .splitX3 t_89 t_102
private theorem c_103 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-65536) (1015808) (65536) (32768) t_103 = true := combine_splitX3 (by decide) c_89 c_102
private def t_104 : TwoVarTree := .splitX2 t_76 t_103
private theorem c_104 : checkTwoVarTree true (131072) (983040) (131072) (65536) (-65536) (1015808) (65536) (32768) t_104 = true := combine_splitX2 (by decide) c_76 c_103
private def t_105 : TwoVarTree := .splitY2 t_71 t_104
private theorem c_105 : checkTwoVarTree true (131072) (917504) (131072) (131072) (-65536) (1015808) (65536) (32768) t_105 = true := combine_splitY2 (by decide) c_71 c_104
private def t_106 : TwoVarTree := .splitY3 t_70 t_105
private theorem c_106 : checkTwoVarTree true (131072) (917504) (131072) (131072) (-65536) (983040) (65536) (65536) t_106 = true := combine_splitY3 (by decide) c_70 c_105

def s3_tree_293 : TwoVarTree := t_106
theorem s3_cert_293 : checkTwoVarTree true (131072) (917504) (131072) (131072) (-65536) (983040) (65536) (65536) s3_tree_293 = true := c_106

end DualSmale
