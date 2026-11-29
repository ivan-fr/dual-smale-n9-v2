import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))
private theorem c_0 : checkTwoVarTree true (65536) (851968) (65536) (65536) (65536) (819200) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)
private theorem c_1 : checkTwoVarTree true (196608) (851968) (65536) (65536) (32768) (819200) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 .skip (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitX3 (.splitY2 (.leafQ3 3) (.leaf ⟨1,7⟩ ⟨176,-16⟩ ⟨0,0⟩ 2)) (.splitY3 (.leaf ⟨1,7⟩ ⟨96,-16⟩ ⟨0,0⟩ 8) (.leafQ3 3))) (.splitY2 (.splitX3 (.leaf ⟨3,12⟩ ⟨176,-32⟩ ⟨0,0⟩ 2) (.leaf ⟨3,12⟩ ⟨176,-24⟩ ⟨0,0⟩ 2)) (.leaf ⟨3,6⟩ ⟨176,-48⟩ ⟨0,0⟩ 2)))))
private theorem c_2 : checkTwoVarTree true (196608) (851968) (65536) (65536) (98304) (819200) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (196608) (851968) (65536) (65536) (65536) (819200) (65536) (32768) t_3 = true := combine_splitX3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitX2 t_0 t_3
private theorem c_4 : checkTwoVarTree true (131072) (851968) (131072) (65536) (65536) (819200) (65536) (32768) t_4 = true := combine_splitX2 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-2,3⟩ ⟨200,36⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,3⟩ ⟨200,-12⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,1⟩ ⟨200,12⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX3 (.leaf ⟨0,1⟩ ⟨200,-32⟩ ⟨0,0⟩ 2) (.leaf ⟨0,1⟩ ⟨200,-16⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨200,24⟩ ⟨0,0⟩ 2))) (.splitX2 (.leaf ⟨-4,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-2,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_5 : checkTwoVarTree true (65536) (983040) (65536) (65536) (65536) (819200) (65536) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨1,3⟩ ⟨200,-32⟩ ⟨0,0⟩ 2) (.leaf ⟨1,3⟩ ⟨192,-16⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,3⟩ ⟨200,-32⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨3,7⟩ ⟨184,-40⟩ ⟨0,0⟩ 2) (.leaf ⟨2,3⟩ ⟨200,-40⟩ ⟨0,0⟩ 2))) (.splitX2 (.leaf ⟨1,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨2,15⟩ ⟨128,0⟩ ⟨0,0⟩ 1)))
private theorem c_6 : checkTwoVarTree true (196608) (983040) (65536) (65536) (65536) (819200) (65536) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (131072) (983040) (131072) (65536) (65536) (819200) (65536) (32768) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitY2 t_4 t_7
private theorem c_8 : checkTwoVarTree true (131072) (917504) (131072) (131072) (65536) (819200) (65536) (32768) t_8 = true := combine_splitY2 (by decide) c_4 c_7
private def t_9 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 4) (.leafQ3 3)))) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 4) (.leafQ3 3)))))
private theorem c_9 : checkTwoVarTree true (65536) (851968) (65536) (65536) (32768) (884736) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2)))))
private theorem c_10 : checkTwoVarTree true (65536) (851968) (65536) (65536) (98304) (884736) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (65536) (851968) (65536) (65536) (65536) (884736) (65536) (32768) t_11 = true := combine_splitX3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .skip
private theorem c_12 : checkTwoVarTree true (163840) (819200) (32768) (32768) (32768) (868352) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-23,-60⟩ 2) (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨-6,41⟩ ⟨127,18⟩ ⟨128,-16⟩ 6) (.leaf ⟨-3,23⟩ ⟨0,0⟩ ⟨110,-16⟩ 4)) (.splitY2 (.leaf ⟨2,11⟩ ⟨142,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,4⟩ ⟨100,-8⟩ ⟨0,0⟩ 3)))))
private theorem c_13 : checkTwoVarTree true (229376) (819200) (32768) (32768) (16384) (868352) (16384) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-20,-61⟩ 3) (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨-1,12⟩ ⟨17,1⟩ ⟨62,-10⟩ 4) (.leafQ3 3)) (.splitX3 (.leaf ⟨1,6⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-3,23⟩ ⟨31,6⟩ ⟨128,0⟩ 6)))))
private theorem c_14 : checkTwoVarTree true (229376) (819200) (32768) (32768) (49152) (868352) (16384) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (229376) (819200) (32768) (32768) (32768) (868352) (32768) (16384) t_15 = true := combine_splitX3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitX2 t_12 t_15
private theorem c_16 : checkTwoVarTree true (196608) (819200) (65536) (32768) (32768) (868352) (32768) (16384) t_16 = true := combine_splitX2 (by decide) c_12 c_15
private def t_17 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 5) (.leafQ3 2)) (.splitY2 (.leafQ3 5) (.leafQ3 2))) (.splitY3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_17 : checkTwoVarTree true (163840) (884736) (32768) (32768) (32768) (868352) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨0,1⟩ ⟨32,2⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨176,-16⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨184,-4⟩ ⟨11,-4⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2)))
private theorem c_18 : checkTwoVarTree true (229376) (884736) (32768) (32768) (16384) (868352) (16384) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨0,1⟩ ⟨19,1⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨3,-1⟩ 2)) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 2)) (.leafQ3 4)))
private theorem c_19 : checkTwoVarTree true (229376) (884736) (32768) (32768) (49152) (868352) (16384) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX3 t_18 t_19
private theorem c_20 : checkTwoVarTree true (229376) (884736) (32768) (32768) (32768) (868352) (32768) (16384) t_20 = true := combine_splitX3 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitX2 t_17 t_20
private theorem c_21 : checkTwoVarTree true (196608) (884736) (65536) (32768) (32768) (868352) (32768) (16384) t_21 = true := combine_splitX2 (by decide) c_17 c_20
private def t_22 : TwoVarTree := .splitY2 t_16 t_21
private theorem c_22 : checkTwoVarTree true (196608) (851968) (65536) (65536) (32768) (868352) (32768) (16384) t_22 = true := combine_splitY2 (by decide) c_16 c_21
private def t_23 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY2 .skip (.leaf ⟨1,6⟩ ⟨100,-8⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨-2,21⟩ ⟨82,14⟩ ⟨64,-8⟩ 5) .skip)))) .skip) (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨-1,24⟩ ⟨0,0⟩ ⟨120,-16⟩ 3) .skip) (.leaf ⟨-1,6⟩ ⟨0,0⟩ ⟨32,0⟩ 6)))) .skip)))
private theorem c_23 : checkTwoVarTree true (196608) (819200) (65536) (32768) (32768) (901120) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 7) (.leafQ3 3)) (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.leafQ3 3))) (.splitY3 (.leafQ3 4) (.leafQ3 4)))
private theorem c_24 : checkTwoVarTree true (163840) (884736) (32768) (32768) (32768) (901120) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,4⟩ ⟨200,0⟩ ⟨15,-3⟩ 8) (.leaf ⟨0,0⟩ ⟨184,-28⟩ ⟨9,-4⟩ 4)) (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨11,-4⟩ 3))
private theorem c_25 : checkTwoVarTree true (229376) (884736) (32768) (32768) (16384) (892928) (16384) (8192) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 7) (.leaf ⟨-1,6⟩ ⟨69,15⟩ ⟨32,0⟩ 5)) (.leafQ3 3)) (.splitX3 (.splitY2 (.leaf ⟨0,2⟩ ⟨41,2⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,8⟩ ⟨200,16⟩ ⟨23,-4⟩ 6))) (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨176,-4⟩ ⟨11,-4⟩ 2)))
private theorem c_26 : checkTwoVarTree true (229376) (884736) (32768) (32768) (16384) (909312) (16384) (8192) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY3 t_25 t_26
private theorem c_27 : checkTwoVarTree true (229376) (884736) (32768) (32768) (16384) (901120) (16384) (16384) t_27 = true := combine_splitY3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨11,-3⟩ 4)) (.leafQ3 4)) (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leaf ⟨0,8⟩ ⟨200,16⟩ ⟨31,-4⟩ 5) (.leafQ3 3))) (.leafQ3 5)))
private theorem c_28 : checkTwoVarTree true (229376) (884736) (32768) (32768) (49152) (901120) (16384) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX3 t_27 t_28
private theorem c_29 : checkTwoVarTree true (229376) (884736) (32768) (32768) (32768) (901120) (32768) (16384) t_29 = true := combine_splitX3 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitX2 t_24 t_29
private theorem c_30 : checkTwoVarTree true (196608) (884736) (65536) (32768) (32768) (901120) (32768) (16384) t_30 = true := combine_splitX2 (by decide) c_24 c_29
private def t_31 : TwoVarTree := .splitY2 t_23 t_30
private theorem c_31 : checkTwoVarTree true (196608) (851968) (65536) (65536) (32768) (901120) (32768) (16384) t_31 = true := combine_splitY2 (by decide) c_23 c_30
private def t_32 : TwoVarTree := .splitY3 t_22 t_31
private theorem c_32 : checkTwoVarTree true (196608) (851968) (65536) (65536) (32768) (884736) (32768) (32768) t_32 = true := combine_splitY3 (by decide) c_22 c_31
private def t_33 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-33,-124⟩ 4) (.splitY2 .skip (.splitX2 (.leafQ3 4) (.splitX3 (.leafQ3 6) (.leafQ3 3))))) (.splitY3 (.splitY2 .skip (.leafQ3 5)) (.splitY2 .skip (.leafQ3 8)))))
private theorem c_33 : checkTwoVarTree true (196608) (819200) (65536) (32768) (98304) (868352) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 6) (.splitY2 (.leafQ3 4) (.leafQ3 2))) (.splitY3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_34 : checkTwoVarTree true (196608) (884736) (65536) (32768) (98304) (868352) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (196608) (851968) (65536) (65536) (98304) (868352) (32768) (16384) t_35 = true := combine_splitY2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨-3,24⟩ ⟨0,0⟩ ⟨164,-8⟩ 5) (.leafQ3 3)))) .skip) (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leafQ3 4))) .skip)))
private theorem c_36 : checkTwoVarTree true (196608) (819200) (65536) (32768) (98304) (901120) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 5) (.leafQ3 2)) (.splitY2 (.leafQ3 6) (.leafQ3 2))) (.splitY3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_37 : checkTwoVarTree true (196608) (884736) (65536) (32768) (98304) (901120) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (196608) (851968) (65536) (65536) (98304) (901120) (32768) (16384) t_38 = true := combine_splitY2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitY3 t_35 t_38
private theorem c_39 : checkTwoVarTree true (196608) (851968) (65536) (65536) (98304) (884736) (32768) (32768) t_39 = true := combine_splitY3 (by decide) c_35 c_38
private def t_40 : TwoVarTree := .splitX3 t_32 t_39
private theorem c_40 : checkTwoVarTree true (196608) (851968) (65536) (65536) (65536) (884736) (65536) (32768) t_40 = true := combine_splitX3 (by decide) c_32 c_39
private def t_41 : TwoVarTree := .splitX2 t_11 t_40
private theorem c_41 : checkTwoVarTree true (131072) (851968) (131072) (65536) (65536) (884736) (65536) (32768) t_41 = true := combine_splitX2 (by decide) c_11 c_40
private def t_42 : TwoVarTree := (.splitY3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,0⟩ 2)) (.splitY2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,-1⟩ 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_42 : checkTwoVarTree true (65536) (950272) (65536) (32768) (32768) (884736) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,1⟩ 2)) (.splitY2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,0⟩ 2)))
private theorem c_43 : checkTwoVarTree true (65536) (950272) (65536) (32768) (98304) (868352) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_44 : checkTwoVarTree true (65536) (950272) (65536) (32768) (98304) (901120) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitY3 t_43 t_44
private theorem c_45 : checkTwoVarTree true (65536) (950272) (65536) (32768) (98304) (884736) (32768) (32768) t_45 = true := combine_splitY3 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitX3 t_42 t_45
private theorem c_46 : checkTwoVarTree true (65536) (950272) (65536) (32768) (65536) (884736) (65536) (32768) t_46 = true := combine_splitX3 (by decide) c_42 c_45
private def t_47 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,1⟩ 3)) (.leaf ⟨0,0⟩ ⟨204,8⟩ ⟨1,1⟩ 2)) (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨204,-24⟩ ⟨1,0⟩ 2)))
private theorem c_47 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (65536) (884736) (65536) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (65536) (983040) (65536) (65536) (65536) (884736) (65536) (32768) t_48 = true := combine_splitY2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨1,0⟩ 2) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨1,0⟩ 2)) (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨3,-1⟩ 2)) (.splitX3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_49 : checkTwoVarTree true (163840) (950272) (32768) (32768) (65536) (884736) (65536) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-20⟩ ⟨3,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨3,-1⟩ 2)) (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨1,0⟩ 2) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) (.splitX3 (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨1,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨1,0⟩ 2)))
private theorem c_50 : checkTwoVarTree true (229376) (950272) (32768) (32768) (65536) (884736) (65536) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitX2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (196608) (950272) (65536) (32768) (65536) (884736) (65536) (32768) t_51 = true := combine_splitX2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨204,0⟩ ⟨1,-1⟩ 2)) (.splitY2 (.leaf ⟨0,0⟩ ⟨204,-24⟩ ⟨1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨204,-24⟩ ⟨1,0⟩ 2)))
private theorem c_52 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (65536) (884736) (65536) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY2 t_51 t_52
private theorem c_53 : checkTwoVarTree true (196608) (983040) (65536) (65536) (65536) (884736) (65536) (32768) t_53 = true := combine_splitY2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitX2 t_48 t_53
private theorem c_54 : checkTwoVarTree true (131072) (983040) (131072) (65536) (65536) (884736) (65536) (32768) t_54 = true := combine_splitX2 (by decide) c_48 c_53
private def t_55 : TwoVarTree := .splitY2 t_41 t_54
private theorem c_55 : checkTwoVarTree true (131072) (917504) (131072) (131072) (65536) (884736) (65536) (32768) t_55 = true := combine_splitY2 (by decide) c_41 c_54
private def t_56 : TwoVarTree := .splitY3 t_8 t_55
private theorem c_56 : checkTwoVarTree true (131072) (917504) (131072) (131072) (65536) (851968) (65536) (65536) t_56 = true := combine_splitY3 (by decide) c_8 c_55
private def t_57 : TwoVarTree := (.splitY3 .skip (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.splitY3 (.leafQ3 2) (.leafQ3 2))))))
private theorem c_57 : checkTwoVarTree true (65536) (851968) (65536) (65536) (163840) (819200) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 5) (.leafQ3 4)))))
private theorem c_58 : checkTwoVarTree true (65536) (851968) (65536) (65536) (229376) (819200) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX3 t_57 t_58
private theorem c_59 : checkTwoVarTree true (65536) (851968) (65536) (65536) (196608) (819200) (65536) (32768) t_59 = true := combine_splitX3 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .skip
private theorem c_60 : checkTwoVarTree true (196608) (851968) (65536) (65536) (163840) (802816) (32768) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leafQ3 8) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-14,-127⟩ 4))))
private theorem c_61 : checkTwoVarTree true (196608) (819200) (65536) (32768) (163840) (835584) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2))) (.splitX3 (.splitY2 (.leaf ⟨3,14⟩ ⟨192,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨32,2⟩ ⟨0,0⟩ 2)) (.splitY3 (.leaf ⟨3,14⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leafQ3 3))))
private theorem c_62 : checkTwoVarTree true (196608) (884736) (65536) (32768) (163840) (835584) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY2 t_61 t_62
private theorem c_63 : checkTwoVarTree true (196608) (851968) (65536) (65536) (163840) (835584) (32768) (16384) t_63 = true := combine_splitY2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitY3 t_60 t_63
private theorem c_64 : checkTwoVarTree true (196608) (851968) (65536) (65536) (163840) (819200) (32768) (32768) t_64 = true := combine_splitY3 (by decide) c_60 c_63
private def t_65 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨-18,-127⟩ ⟨0,0⟩ 2) (.leaf ⟨1,7⟩ ⟨88,-8⟩ ⟨0,0⟩ 5)) (.splitY2 (.splitX2 (.leaf ⟨3,13⟩ ⟨128,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨4,13⟩ ⟨128,-16⟩ ⟨0,0⟩ 2)) (.leaf ⟨3,14⟩ ⟨160,-8⟩ ⟨0,0⟩ 2))))
private theorem c_65 : checkTwoVarTree true (196608) (851968) (65536) (65536) (229376) (802816) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 4)) (.splitY3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_66 : checkTwoVarTree true (196608) (819200) (65536) (32768) (229376) (835584) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.leafQ3 3) (.leafQ3 2))) (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 3)) (.splitY3 (.leafQ3 4) (.leafQ3 3))))
private theorem c_67 : checkTwoVarTree true (196608) (884736) (65536) (32768) (229376) (835584) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY2 t_66 t_67
private theorem c_68 : checkTwoVarTree true (196608) (851968) (65536) (65536) (229376) (835584) (32768) (16384) t_68 = true := combine_splitY2 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitY3 t_65 t_68
private theorem c_69 : checkTwoVarTree true (196608) (851968) (65536) (65536) (229376) (819200) (32768) (32768) t_69 = true := combine_splitY3 (by decide) c_65 c_68
private def t_70 : TwoVarTree := .splitX3 t_64 t_69
private theorem c_70 : checkTwoVarTree true (196608) (851968) (65536) (65536) (196608) (819200) (65536) (32768) t_70 = true := combine_splitX3 (by decide) c_64 c_69
private def t_71 : TwoVarTree := .splitX2 t_59 t_70
private theorem c_71 : checkTwoVarTree true (131072) (851968) (131072) (65536) (196608) (819200) (65536) (32768) t_71 = true := combine_splitX2 (by decide) c_59 c_70
private def t_72 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,5⟩ ⟨148,8⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨200,24⟩ ⟨1,0⟩ 3)) (.splitY3 (.splitX2 (.leaf ⟨-1,13⟩ ⟨110,-12⟩ ⟨0,0⟩ 3) (.leaf ⟨0,13⟩ ⟨200,-32⟩ ⟨0,0⟩ 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_72 : checkTwoVarTree true (32768) (933888) (32768) (16384) (196608) (819200) (65536) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitX3 (.leaf ⟨0,0⟩ ⟨212,12⟩ ⟨1,1⟩ 3) (.splitX2 (.leaf ⟨-1,13⟩ ⟨164,-24⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,5⟩ ⟨140,8⟩ ⟨0,0⟩ 3)))
private theorem c_73 : checkTwoVarTree true (32768) (966656) (32768) (16384) (196608) (819200) (65536) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitY2 t_72 t_73
private theorem c_74 : checkTwoVarTree true (32768) (950272) (32768) (32768) (196608) (819200) (65536) (32768) t_74 = true := combine_splitY2 (by decide) c_72 c_73
private def t_75 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,24⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,1⟩ 2)) (.splitX2 (.leaf ⟨0,13⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 6))) (.splitX3 (.leaf ⟨0,0⟩ ⟨204,0⟩ ⟨1,1⟩ 2) (.leaf ⟨1,15⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_75 : checkTwoVarTree true (98304) (950272) (32768) (32768) (196608) (819200) (65536) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX2 t_74 t_75
private theorem c_76 : checkTwoVarTree true (65536) (950272) (65536) (32768) (196608) (819200) (65536) (32768) t_76 = true := combine_splitX2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,15⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨212,8⟩ ⟨1,1⟩ 2)) (.splitY2 (.leaf ⟨0,0⟩ ⟨204,24⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨204,24⟩ ⟨1,0⟩ 2)))
private theorem c_77 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (196608) (819200) (65536) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (65536) (983040) (65536) (65536) (196608) (819200) (65536) (32768) t_78 = true := combine_splitY2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨2,5⟩ ⟨176,-32⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨0,4⟩ ⟨200,24⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,1⟩ 3))) (.splitX3 (.leaf ⟨0,0⟩ ⟨204,24⟩ ⟨1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨204,24⟩ ⟨1,0⟩ 3))) (.splitY2 (.splitX3 (.leaf ⟨3,7⟩ ⟨184,-32⟩ ⟨0,0⟩ 2) (.leaf ⟨3,7⟩ ⟨184,-32⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨204,24⟩ ⟨1,0⟩ 3)))
private theorem c_79 : checkTwoVarTree true (196608) (950272) (65536) (32768) (196608) (819200) (65536) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨204,32⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨204,24⟩ ⟨1,0⟩ 2))
private theorem c_80 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (196608) (819200) (65536) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitY2 t_79 t_80
private theorem c_81 : checkTwoVarTree true (196608) (983040) (65536) (65536) (196608) (819200) (65536) (32768) t_81 = true := combine_splitY2 (by decide) c_79 c_80
private def t_82 : TwoVarTree := .splitX2 t_78 t_81
private theorem c_82 : checkTwoVarTree true (131072) (983040) (131072) (65536) (196608) (819200) (65536) (32768) t_82 = true := combine_splitX2 (by decide) c_78 c_81
private def t_83 : TwoVarTree := .splitY2 t_71 t_82
private theorem c_83 : checkTwoVarTree true (131072) (917504) (131072) (131072) (196608) (819200) (65536) (32768) t_83 = true := combine_splitY2 (by decide) c_71 c_82
private def t_84 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))))
private theorem c_84 : checkTwoVarTree true (65536) (851968) (65536) (65536) (163840) (884736) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))))
private theorem c_85 : checkTwoVarTree true (65536) (851968) (65536) (65536) (229376) (884736) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX3 t_84 t_85
private theorem c_86 : checkTwoVarTree true (65536) (851968) (65536) (65536) (196608) (884736) (65536) (32768) t_86 = true := combine_splitX3 (by decide) c_84 c_85
private def t_87 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 3)) (.splitY2 .skip (.leafQ3 3))) (.splitY3 (.splitY2 .skip (.leafQ3 2)) (.splitY2 .skip (.leafQ3 2)))))
private theorem c_87 : checkTwoVarTree true (196608) (819200) (65536) (32768) (163840) (868352) (32768) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_88 : checkTwoVarTree true (196608) (884736) (65536) (32768) (163840) (868352) (32768) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitY2 t_87 t_88
private theorem c_89 : checkTwoVarTree true (196608) (851968) (65536) (65536) (163840) (868352) (32768) (16384) t_89 = true := combine_splitY2 (by decide) c_87 c_88
private def t_90 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 4) (.leafQ3 3))))
private theorem c_90 : checkTwoVarTree true (196608) (851968) (65536) (65536) (163840) (901120) (32768) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitY3 t_89 t_90
private theorem c_91 : checkTwoVarTree true (196608) (851968) (65536) (65536) (163840) (884736) (32768) (32768) t_91 = true := combine_splitY3 (by decide) c_89 c_90
private def t_92 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 4)) (.splitY3 (.leafQ3 3) .skip)))
private theorem c_92 : checkTwoVarTree true (196608) (819200) (65536) (32768) (229376) (868352) (32768) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.splitY3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_93 : checkTwoVarTree true (196608) (884736) (65536) (32768) (229376) (868352) (32768) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitY2 t_92 t_93
private theorem c_94 : checkTwoVarTree true (196608) (851968) (65536) (65536) (229376) (868352) (32768) (16384) t_94 = true := combine_splitY2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_95 : checkTwoVarTree true (196608) (851968) (65536) (65536) (229376) (901120) (32768) (16384) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitY3 t_94 t_95
private theorem c_96 : checkTwoVarTree true (196608) (851968) (65536) (65536) (229376) (884736) (32768) (32768) t_96 = true := combine_splitY3 (by decide) c_94 c_95
private def t_97 : TwoVarTree := .splitX3 t_91 t_96
private theorem c_97 : checkTwoVarTree true (196608) (851968) (65536) (65536) (196608) (884736) (65536) (32768) t_97 = true := combine_splitX3 (by decide) c_91 c_96
private def t_98 : TwoVarTree := .splitX2 t_86 t_97
private theorem c_98 : checkTwoVarTree true (131072) (851968) (131072) (65536) (196608) (884736) (65536) (32768) t_98 = true := combine_splitX2 (by decide) c_86 c_97
private def t_99 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leaf ⟨0,0⟩ ⟨200,24⟩ ⟨1,0⟩ 5)) (.splitY2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,1⟩ 3)))
private theorem c_99 : checkTwoVarTree true (65536) (950272) (65536) (32768) (163840) (868352) (32768) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_100 : checkTwoVarTree true (65536) (950272) (65536) (32768) (163840) (901120) (32768) (16384) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitY3 t_99 t_100
private theorem c_101 : checkTwoVarTree true (65536) (950272) (65536) (32768) (163840) (884736) (32768) (32768) t_101 = true := combine_splitY3 (by decide) c_99 c_100
private def t_102 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,24⟩ ⟨1,1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,24⟩ ⟨1,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨204,24⟩ ⟨1,0⟩ 2)) (.splitY2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,1⟩ 3) (.leaf ⟨0,0⟩ ⟨204,0⟩ ⟨3,1⟩ 2)))
private theorem c_102 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (163840) (884736) (32768) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitY2 t_101 t_102
private theorem c_103 : checkTwoVarTree true (65536) (983040) (65536) (65536) (163840) (884736) (32768) (32768) t_103 = true := combine_splitY2 (by decide) c_101 c_102
private def t_104 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 3))) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨200,16⟩ ⟨1,1⟩ 6) (.leaf ⟨0,0⟩ ⟨212,8⟩ ⟨1,1⟩ 2)) (.leaf ⟨0,0⟩ ⟨200,16⟩ ⟨1,0⟩ 4)))
private theorem c_104 : checkTwoVarTree true (65536) (983040) (65536) (65536) (229376) (868352) (32768) (16384) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_105 : checkTwoVarTree true (65536) (950272) (65536) (32768) (229376) (901120) (32768) (16384) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,16⟩ ⟨3,1⟩ 3) (.leafQ3 2)) (.leaf ⟨0,0⟩ ⟨200,16⟩ ⟨1,1⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨200,24⟩ ⟨1,0⟩ 7) (.leaf ⟨0,0⟩ ⟨200,24⟩ ⟨1,0⟩ 2)))
private theorem c_106 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (229376) (901120) (32768) (16384) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitY2 t_105 t_106
private theorem c_107 : checkTwoVarTree true (65536) (983040) (65536) (65536) (229376) (901120) (32768) (16384) t_107 = true := combine_splitY2 (by decide) c_105 c_106
private def t_108 : TwoVarTree := .splitY3 t_104 t_107
private theorem c_108 : checkTwoVarTree true (65536) (983040) (65536) (65536) (229376) (884736) (32768) (32768) t_108 = true := combine_splitY3 (by decide) c_104 c_107
private def t_109 : TwoVarTree := .splitX3 t_103 t_108
private theorem c_109 : checkTwoVarTree true (65536) (983040) (65536) (65536) (196608) (884736) (65536) (32768) t_109 = true := combine_splitX3 (by decide) c_103 c_108
private def t_110 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,0⟩ 2) (.leafQ3 3)) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,0⟩ 2)) (.splitY2 (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨3,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨3,-1⟩ 2)))
private theorem c_110 : checkTwoVarTree true (196608) (950272) (65536) (32768) (163840) (868352) (32768) (16384) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 5) (.leafQ3 4)))
private theorem c_111 : checkTwoVarTree true (196608) (950272) (65536) (32768) (163840) (901120) (32768) (16384) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := .splitY3 t_110 t_111
private theorem c_112 : checkTwoVarTree true (196608) (950272) (65536) (32768) (163840) (884736) (32768) (32768) t_112 = true := combine_splitY3 (by decide) c_110 c_111
private def t_113 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,1⟩ 2)) (.splitY3 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,0⟩ 2) (.leafQ3 3)) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,0⟩ 2)))
private theorem c_113 : checkTwoVarTree true (196608) (950272) (65536) (32768) (229376) (868352) (32768) (16384) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_114 : checkTwoVarTree true (196608) (950272) (65536) (32768) (229376) (901120) (32768) (16384) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := .splitY3 t_113 t_114
private theorem c_115 : checkTwoVarTree true (196608) (950272) (65536) (32768) (229376) (884736) (32768) (32768) t_115 = true := combine_splitY3 (by decide) c_113 c_114
private def t_116 : TwoVarTree := .splitX3 t_112 t_115
private theorem c_116 : checkTwoVarTree true (196608) (950272) (65536) (32768) (196608) (884736) (65536) (32768) t_116 = true := combine_splitX3 (by decide) c_112 c_115
private def t_117 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,1⟩ 4)) (.leaf ⟨0,0⟩ ⟨204,0⟩ ⟨3,1⟩ 3)) (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨3,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨204,0⟩ ⟨1,0⟩ 2)))
private theorem c_117 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (196608) (884736) (65536) (32768) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := .splitY2 t_116 t_117
private theorem c_118 : checkTwoVarTree true (196608) (983040) (65536) (65536) (196608) (884736) (65536) (32768) t_118 = true := combine_splitY2 (by decide) c_116 c_117
private def t_119 : TwoVarTree := .splitX2 t_109 t_118
private theorem c_119 : checkTwoVarTree true (131072) (983040) (131072) (65536) (196608) (884736) (65536) (32768) t_119 = true := combine_splitX2 (by decide) c_109 c_118
private def t_120 : TwoVarTree := .splitY2 t_98 t_119
private theorem c_120 : checkTwoVarTree true (131072) (917504) (131072) (131072) (196608) (884736) (65536) (32768) t_120 = true := combine_splitY2 (by decide) c_98 c_119
private def t_121 : TwoVarTree := .splitY3 t_83 t_120
private theorem c_121 : checkTwoVarTree true (131072) (917504) (131072) (131072) (196608) (851968) (65536) (65536) t_121 = true := combine_splitY3 (by decide) c_83 c_120
private def t_122 : TwoVarTree := .splitX3 t_56 t_121
private theorem c_122 : checkTwoVarTree true (131072) (917504) (131072) (131072) (131072) (851968) (131072) (65536) t_122 = true := combine_splitX3 (by decide) c_56 c_121

def s3_tree_330 : TwoVarTree := t_122
theorem s3_cert_330 : checkTwoVarTree true (131072) (917504) (131072) (131072) (131072) (851968) (131072) (65536) s3_tree_330 = true := c_122

end DualSmale
