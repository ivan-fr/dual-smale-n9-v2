import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 4) (.leafQ3 3)))) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) .skip))
private theorem c_0 : checkTwoVarTree true (65536) (851968) (65536) (65536) (65536) (950272) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (196608) (819200) (65536) (32768) (32768) (933888) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 3)) (.splitY2 .skip (.leafQ3 3))) (.splitY3 (.leafQ3 4) (.leafQ3 4)))
private theorem c_2 : checkTwoVarTree true (163840) (884736) (32768) (32768) (32768) (933888) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 2)) .skip) (.splitY3 (.splitY2 .skip (.leafQ3 7)) .skip))) (.splitX2 (.leafQ3 4) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨15,-4⟩ 3))) (.splitY2 .skip (.splitX2 (.leafQ3 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨11,-4⟩ 4) (.leafQ3 4)))))
private theorem c_3 : checkTwoVarTree true (229376) (884736) (32768) (32768) (16384) (933888) (16384) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨-1,12⟩ ⟨105,27⟩ ⟨78,0⟩ 4) .skip) (.leafQ3 3))) (.leafQ3 6)) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 4))))
private theorem c_4 : checkTwoVarTree true (229376) (884736) (32768) (32768) (49152) (933888) (16384) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (229376) (884736) (32768) (32768) (32768) (933888) (32768) (16384) t_5 = true := combine_splitX3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX2 t_2 t_5
private theorem c_6 : checkTwoVarTree true (196608) (884736) (65536) (32768) (32768) (933888) (32768) (16384) t_6 = true := combine_splitX2 (by decide) c_2 c_5
private def t_7 : TwoVarTree := .splitY2 t_1 t_6
private theorem c_7 : checkTwoVarTree true (196608) (851968) (65536) (65536) (32768) (933888) (32768) (16384) t_7 = true := combine_splitY2 (by decide) c_1 c_6
private def t_8 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨0,2⟩ ⟨192,-20⟩ ⟨11,-4⟩ 6) .skip) (.leafQ3 4)))) .skip) (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leafQ3 4))) .skip))))
private theorem c_8 : checkTwoVarTree true (196608) (851968) (65536) (65536) (32768) (966656) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY3 t_7 t_8
private theorem c_9 : checkTwoVarTree true (196608) (851968) (65536) (65536) (32768) (950272) (32768) (32768) t_9 = true := combine_splitY3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.leafQ3 3)) (.splitY2 .skip (.leafQ3 3))) (.splitY3 (.leafQ3 4) (.leafQ3 4))))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 3)) .skip) .skip))))
private theorem c_10 : checkTwoVarTree true (196608) (851968) (65536) (65536) (98304) (950272) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (196608) (851968) (65536) (65536) (65536) (950272) (65536) (32768) t_11 = true := combine_splitX3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitX2 t_0 t_11
private theorem c_12 : checkTwoVarTree true (131072) (851968) (131072) (65536) (65536) (950272) (65536) (32768) t_12 = true := combine_splitX2 (by decide) c_0 c_11
private def t_13 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,-1⟩ 3)))
private theorem c_13 : checkTwoVarTree true (65536) (983040) (65536) (65536) (32768) (933888) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_14 : checkTwoVarTree true (65536) (983040) (65536) (65536) (32768) (966656) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (65536) (983040) (65536) (65536) (32768) (950272) (32768) (32768) t_15 = true := combine_splitY3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨192,0⟩ ⟨3,1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,1⟩ 2)) (.splitY2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,0⟩ 2))))
private theorem c_16 : checkTwoVarTree true (65536) (983040) (65536) (65536) (98304) (933888) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 4) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_17 : checkTwoVarTree true (65536) (983040) (65536) (65536) (98304) (966656) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitY3 t_16 t_17
private theorem c_18 : checkTwoVarTree true (65536) (983040) (65536) (65536) (98304) (950272) (32768) (32768) t_18 = true := combine_splitY3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitX3 t_15 t_18
private theorem c_19 : checkTwoVarTree true (65536) (983040) (65536) (65536) (65536) (950272) (65536) (32768) t_19 = true := combine_splitX3 (by decide) c_15 c_18
private def t_20 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨184,-16⟩ ⟨7,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨7,-3⟩ 2)) (.splitY2 (.leaf ⟨0,0⟩ ⟨176,-16⟩ ⟨7,-3⟩ 5) (.leafQ3 3))) (.leafQ3 6)))
private theorem c_20 : checkTwoVarTree true (196608) (950272) (65536) (32768) (32768) (933888) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-20⟩ ⟨1,-1⟩ 2))
private theorem c_21 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (32768) (933888) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (196608) (983040) (65536) (65536) (32768) (933888) (32768) (16384) t_22 = true := combine_splitY2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitX3 (.leafQ3 3) (.leafQ3 2))
private theorem c_23 : checkTwoVarTree true (163840) (950272) (32768) (32768) (32768) (966656) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 5)) (.leafQ3 3)) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 5)) (.leafQ3 3))) (.splitY3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_24 : checkTwoVarTree true (229376) (950272) (32768) (32768) (32768) (966656) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (196608) (950272) (65536) (32768) (32768) (966656) (32768) (16384) t_25 = true := combine_splitX2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitY2 (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨3,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-20⟩ ⟨3,-1⟩ 2)))
private theorem c_26 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (32768) (966656) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY2 t_25 t_26
private theorem c_27 : checkTwoVarTree true (196608) (983040) (65536) (65536) (32768) (966656) (32768) (16384) t_27 = true := combine_splitY2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitY3 t_22 t_27
private theorem c_28 : checkTwoVarTree true (196608) (983040) (65536) (65536) (32768) (950272) (32768) (32768) t_28 = true := combine_splitY3 (by decide) c_22 c_27
private def t_29 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨3,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨1,0⟩ 2)))
private theorem c_29 : checkTwoVarTree true (196608) (983040) (65536) (65536) (98304) (933888) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitY2 (.leaf ⟨0,0⟩ ⟨192,-16⟩ ⟨5,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨1,0⟩ 2))))
private theorem c_30 : checkTwoVarTree true (196608) (983040) (65536) (65536) (98304) (966656) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitY3 t_29 t_30
private theorem c_31 : checkTwoVarTree true (196608) (983040) (65536) (65536) (98304) (950272) (32768) (32768) t_31 = true := combine_splitY3 (by decide) c_29 c_30
private def t_32 : TwoVarTree := .splitX3 t_28 t_31
private theorem c_32 : checkTwoVarTree true (196608) (983040) (65536) (65536) (65536) (950272) (65536) (32768) t_32 = true := combine_splitX3 (by decide) c_28 c_31
private def t_33 : TwoVarTree := .splitX2 t_19 t_32
private theorem c_33 : checkTwoVarTree true (131072) (983040) (131072) (65536) (65536) (950272) (65536) (32768) t_33 = true := combine_splitX2 (by decide) c_19 c_32
private def t_34 : TwoVarTree := .splitY2 t_12 t_33
private theorem c_34 : checkTwoVarTree true (131072) (917504) (131072) (131072) (65536) (950272) (65536) (32768) t_34 = true := combine_splitY2 (by decide) c_12 c_33
private def t_35 : TwoVarTree := .skip
private theorem c_35 : checkTwoVarTree true (131072) (851968) (131072) (65536) (65536) (1015808) (65536) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 4)) (.splitX2 (.leafQ3 3) (.leafQ3 4))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_36 : checkTwoVarTree true (65536) (983040) (65536) (65536) (32768) (1015808) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 5))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_37 : checkTwoVarTree true (65536) (983040) (65536) (65536) (98304) (1015808) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX3 t_36 t_37
private theorem c_38 : checkTwoVarTree true (65536) (983040) (65536) (65536) (65536) (1015808) (65536) (32768) t_38 = true := combine_splitX3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 5)) (.leafQ3 3)) (.splitY2 .skip (.leafQ3 3))) (.splitY3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_39 : checkTwoVarTree true (196608) (950272) (65536) (32768) (32768) (999424) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_40 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (32768) (999424) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY2 t_39 t_40
private theorem c_41 : checkTwoVarTree true (196608) (983040) (65536) (65536) (32768) (999424) (32768) (16384) t_41 = true := combine_splitY2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 3)) .skip) (.splitY3 (.leafQ3 3) .skip))) (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_42 : checkTwoVarTree true (196608) (983040) (65536) (65536) (32768) (1032192) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitY3 t_41 t_42
private theorem c_43 : checkTwoVarTree true (196608) (983040) (65536) (65536) (32768) (1015808) (32768) (32768) t_43 = true := combine_splitY3 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 5) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_44 : checkTwoVarTree true (196608) (983040) (65536) (65536) (98304) (999424) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY2 .skip (.splitX2 (.leafQ3 3) (.leafQ3 4)))
private theorem c_45 : checkTwoVarTree true (196608) (983040) (65536) (65536) (98304) (1032192) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY3 t_44 t_45
private theorem c_46 : checkTwoVarTree true (196608) (983040) (65536) (65536) (98304) (1015808) (32768) (32768) t_46 = true := combine_splitY3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitX3 t_43 t_46
private theorem c_47 : checkTwoVarTree true (196608) (983040) (65536) (65536) (65536) (1015808) (65536) (32768) t_47 = true := combine_splitX3 (by decide) c_43 c_46
private def t_48 : TwoVarTree := .splitX2 t_38 t_47
private theorem c_48 : checkTwoVarTree true (131072) (983040) (131072) (65536) (65536) (1015808) (65536) (32768) t_48 = true := combine_splitX2 (by decide) c_38 c_47
private def t_49 : TwoVarTree := .splitY2 t_35 t_48
private theorem c_49 : checkTwoVarTree true (131072) (917504) (131072) (131072) (65536) (1015808) (65536) (32768) t_49 = true := combine_splitY2 (by decide) c_35 c_48
private def t_50 : TwoVarTree := .splitY3 t_34 t_49
private theorem c_50 : checkTwoVarTree true (131072) (917504) (131072) (131072) (65536) (983040) (65536) (65536) t_50 = true := combine_splitY3 (by decide) c_34 c_49
private def t_51 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leafQ3 2) .skip))) .skip) .skip) (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 4) (.leafQ3 3)))) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) .skip)))
private theorem c_51 : checkTwoVarTree true (131072) (851968) (131072) (65536) (196608) (950272) (65536) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitY2 (.leaf ⟨0,0⟩ ⟨184,0⟩ ⟨3,1⟩ 5) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,1⟩ 2))))
private theorem c_52 : checkTwoVarTree true (65536) (983040) (65536) (65536) (163840) (933888) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_53 : checkTwoVarTree true (65536) (983040) (65536) (65536) (163840) (966656) (32768) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitY3 t_52 t_53
private theorem c_54 : checkTwoVarTree true (65536) (983040) (65536) (65536) (163840) (950272) (32768) (32768) t_54 = true := combine_splitY3 (by decide) c_52 c_53
private def t_55 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_55 : checkTwoVarTree true (65536) (983040) (65536) (65536) (229376) (933888) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 4)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_56 : checkTwoVarTree true (65536) (983040) (65536) (65536) (229376) (966656) (32768) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitY3 t_55 t_56
private theorem c_57 : checkTwoVarTree true (65536) (983040) (65536) (65536) (229376) (950272) (32768) (32768) t_57 = true := combine_splitY3 (by decide) c_55 c_56
private def t_58 : TwoVarTree := .splitX3 t_54 t_57
private theorem c_58 : checkTwoVarTree true (65536) (983040) (65536) (65536) (196608) (950272) (65536) (32768) t_58 = true := combine_splitX3 (by decide) c_54 c_57
private def t_59 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨192,0⟩ ⟨1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨3,-1⟩ 4)))
private theorem c_59 : checkTwoVarTree true (196608) (983040) (65536) (65536) (163840) (933888) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_60 : checkTwoVarTree true (196608) (983040) (65536) (65536) (163840) (966656) (32768) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitY3 t_59 t_60
private theorem c_61 : checkTwoVarTree true (196608) (983040) (65536) (65536) (163840) (950272) (32768) (32768) t_61 = true := combine_splitY3 (by decide) c_59 c_60
private def t_62 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitY2 (.leaf ⟨0,0⟩ ⟨192,0⟩ ⟨1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,0⟩ 2))))
private theorem c_62 : checkTwoVarTree true (196608) (983040) (65536) (65536) (229376) (933888) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_63 : checkTwoVarTree true (196608) (983040) (65536) (65536) (229376) (966656) (32768) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitY3 t_62 t_63
private theorem c_64 : checkTwoVarTree true (196608) (983040) (65536) (65536) (229376) (950272) (32768) (32768) t_64 = true := combine_splitY3 (by decide) c_62 c_63
private def t_65 : TwoVarTree := .splitX3 t_61 t_64
private theorem c_65 : checkTwoVarTree true (196608) (983040) (65536) (65536) (196608) (950272) (65536) (32768) t_65 = true := combine_splitX3 (by decide) c_61 c_64
private def t_66 : TwoVarTree := .splitX2 t_58 t_65
private theorem c_66 : checkTwoVarTree true (131072) (983040) (131072) (65536) (196608) (950272) (65536) (32768) t_66 = true := combine_splitX2 (by decide) c_58 c_65
private def t_67 : TwoVarTree := .splitY2 t_51 t_66
private theorem c_67 : checkTwoVarTree true (131072) (917504) (131072) (131072) (196608) (950272) (65536) (32768) t_67 = true := combine_splitY2 (by decide) c_51 c_66
private def t_68 : TwoVarTree := .skip
private theorem c_68 : checkTwoVarTree true (131072) (851968) (131072) (65536) (196608) (1015808) (65536) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 4))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_69 : checkTwoVarTree true (65536) (983040) (65536) (65536) (163840) (1015808) (32768) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) (.leafQ3 3))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_70 : checkTwoVarTree true (65536) (983040) (65536) (65536) (229376) (1015808) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitX3 t_69 t_70
private theorem c_71 : checkTwoVarTree true (65536) (983040) (65536) (65536) (196608) (1015808) (65536) (32768) t_71 = true := combine_splitX3 (by decide) c_69 c_70
private def t_72 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_72 : checkTwoVarTree true (196608) (983040) (65536) (65536) (163840) (999424) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitY2 .skip (.splitX2 (.leafQ3 3) (.leafQ3 4)))
private theorem c_73 : checkTwoVarTree true (196608) (983040) (65536) (65536) (163840) (1032192) (32768) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitY3 t_72 t_73
private theorem c_74 : checkTwoVarTree true (196608) (983040) (65536) (65536) (163840) (1015808) (32768) (32768) t_74 = true := combine_splitY3 (by decide) c_72 c_73
private def t_75 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 5)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) (.splitY2 .skip (.splitX2 (.leafQ3 3) (.leafQ3 3))))
private theorem c_75 : checkTwoVarTree true (196608) (983040) (65536) (65536) (229376) (1015808) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX3 t_74 t_75
private theorem c_76 : checkTwoVarTree true (196608) (983040) (65536) (65536) (196608) (1015808) (65536) (32768) t_76 = true := combine_splitX3 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .splitX2 t_71 t_76
private theorem c_77 : checkTwoVarTree true (131072) (983040) (131072) (65536) (196608) (1015808) (65536) (32768) t_77 = true := combine_splitX2 (by decide) c_71 c_76
private def t_78 : TwoVarTree := .splitY2 t_68 t_77
private theorem c_78 : checkTwoVarTree true (131072) (917504) (131072) (131072) (196608) (1015808) (65536) (32768) t_78 = true := combine_splitY2 (by decide) c_68 c_77
private def t_79 : TwoVarTree := .splitY3 t_67 t_78
private theorem c_79 : checkTwoVarTree true (131072) (917504) (131072) (131072) (196608) (983040) (65536) (65536) t_79 = true := combine_splitY3 (by decide) c_67 c_78
private def t_80 : TwoVarTree := .splitX3 t_50 t_79
private theorem c_80 : checkTwoVarTree true (131072) (917504) (131072) (131072) (131072) (983040) (131072) (65536) t_80 = true := combine_splitX3 (by decide) c_50 c_79

def s3_tree_335 : TwoVarTree := t_80
theorem s3_cert_335 : checkTwoVarTree true (131072) (917504) (131072) (131072) (131072) (983040) (131072) (65536) s3_tree_335 = true := c_80

end DualSmale
