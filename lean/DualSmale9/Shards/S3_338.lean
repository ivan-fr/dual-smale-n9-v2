import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨192,-28⟩ ⟨5,-2⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨3,-2⟩ 2)) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2))
private theorem c_0 : checkTwoVarTree true (294912) (950272) (32768) (32768) (32768) (933888) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨15,-5⟩ 3)) (.leaf ⟨0,0⟩ ⟨192,-24⟩ ⟨3,-2⟩ 2))
private theorem c_1 : checkTwoVarTree true (294912) (950272) (32768) (32768) (16384) (966656) (16384) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨5,-2⟩ 2)) (.splitY2 (.splitX2 (.leafQ3 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 2)) (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨11,-4⟩ 2)))
private theorem c_2 : checkTwoVarTree true (294912) (950272) (32768) (32768) (49152) (966656) (16384) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (294912) (950272) (32768) (32768) (32768) (966656) (32768) (16384) t_3 = true := combine_splitX3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitY3 t_0 t_3
private theorem c_4 : checkTwoVarTree true (294912) (950272) (32768) (32768) (32768) (950272) (32768) (32768) t_4 = true := combine_splitY3 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨7,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨6,-3⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨1,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))
private theorem c_5 : checkTwoVarTree true (360448) (950272) (32768) (32768) (32768) (950272) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (327680) (950272) (65536) (32768) (32768) (950272) (32768) (32768) t_6 = true := combine_splitX2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨7,-3⟩ 3) (.splitY2 (.leafQ3 4) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨7,-3⟩ 2))) (.leafQ3 4)) (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨3,-2⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2)) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2)))
private theorem c_7 : checkTwoVarTree true (327680) (950272) (65536) (32768) (98304) (933888) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 5) (.leafQ3 2)) (.splitY2 (.leafQ3 6) (.leafQ3 2))) (.leafQ3 4))
private theorem c_8 : checkTwoVarTree true (294912) (950272) (32768) (32768) (98304) (966656) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨192,-24⟩ ⟨5,-2⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2)) (.splitY2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨11,-4⟩ 6) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨3,-2⟩ 2)))
private theorem c_9 : checkTwoVarTree true (360448) (950272) (32768) (32768) (81920) (966656) (16384) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨11,-4⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2)) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leafQ3 4)))
private theorem c_10 : checkTwoVarTree true (360448) (950272) (32768) (32768) (114688) (966656) (16384) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (360448) (950272) (32768) (32768) (98304) (966656) (32768) (16384) t_11 = true := combine_splitX3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitX2 t_8 t_11
private theorem c_12 : checkTwoVarTree true (327680) (950272) (65536) (32768) (98304) (966656) (32768) (16384) t_12 = true := combine_splitX2 (by decide) c_8 c_11
private def t_13 : TwoVarTree := .splitY3 t_7 t_12
private theorem c_13 : checkTwoVarTree true (327680) (950272) (65536) (32768) (98304) (950272) (32768) (32768) t_13 = true := combine_splitY3 (by decide) c_7 c_12
private def t_14 : TwoVarTree := .splitX3 t_6 t_13
private theorem c_14 : checkTwoVarTree true (327680) (950272) (65536) (32768) (65536) (950272) (65536) (32768) t_14 = true := combine_splitX3 (by decide) c_6 c_13
private def t_15 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-20⟩ ⟨3,-1⟩ 2)) .skip) (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨204,-16⟩ ⟨1,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2)) .skip))
private theorem c_15 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (65536) (950272) (65536) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (327680) (983040) (65536) (65536) (65536) (950272) (65536) (32768) t_16 = true := combine_splitY2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨15,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨104,0⟩ ⟨15,-4⟩ 4)) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨15,-5⟩ 4)) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨11,-4⟩ 3)) (.splitY2 (.splitX2 .skip (.splitX3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 2)) (.splitY3 (.leaf ⟨0,0⟩ ⟨50,0⟩ ⟨7,-2⟩ 3) .skip))) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨55,-15⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨11,-4⟩ 2))))
private theorem c_17 : checkTwoVarTree true (294912) (950272) (32768) (32768) (16384) (999424) (16384) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨31,-9⟩ 5)) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨15,-4⟩ 3)) (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨152,0⟩ ⟨30,-9⟩ 3) .skip) (.leafQ3 5))) (.splitX2 (.leafQ3 2) (.leafQ3 6))))
private theorem c_18 : checkTwoVarTree true (294912) (950272) (32768) (32768) (49152) (999424) (16384) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (294912) (950272) (32768) (32768) (32768) (999424) (32768) (16384) t_19 = true := combine_splitX3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨4,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨192,0⟩ ⟨14,-5⟩ 5)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-5⟩ 5)) (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 3)) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨14,-5⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨13,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨6,-3⟩ 2)))
private theorem c_20 : checkTwoVarTree true (360448) (950272) (32768) (32768) (32768) (999424) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX2 t_19 t_20
private theorem c_21 : checkTwoVarTree true (327680) (950272) (65536) (32768) (32768) (999424) (32768) (16384) t_21 = true := combine_splitX2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 3)) (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2) (.leafQ3 3))) (.splitY2 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨5,-3⟩ 2) .skip))
private theorem c_22 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (32768) (999424) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (327680) (983040) (65536) (65536) (32768) (999424) (32768) (16384) t_23 = true := combine_splitY2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨48,0⟩ ⟨15,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨30,-9⟩ 4))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨50,0⟩ ⟨7,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨152,0⟩ ⟨30,-9⟩ 4))))) (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 7))) (.splitY2 .skip (.splitX2 .skip (.leafQ3 7)))))
private theorem c_24 : checkTwoVarTree true (294912) (950272) (32768) (32768) (32768) (1032192) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨204,0⟩ ⟨2,-1⟩ 3)) (.splitY3 (.leaf ⟨0,0⟩ ⟨44,0⟩ ⟨7,-2⟩ 3) .skip))) (.splitY2 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨208,36⟩ ⟨6,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨14,-5⟩ 4))))
private theorem c_25 : checkTwoVarTree true (360448) (933888) (32768) (16384) (32768) (1032192) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 2) (.leaf ⟨0,0⟩ ⟨28,0⟩ ⟨10,-3⟩ 4))) (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨14,-5⟩ 2)))
private theorem c_26 : checkTwoVarTree true (360448) (966656) (32768) (16384) (32768) (1032192) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY2 t_25 t_26
private theorem c_27 : checkTwoVarTree true (360448) (950272) (32768) (32768) (32768) (1032192) (32768) (16384) t_27 = true := combine_splitY2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitX2 t_24 t_27
private theorem c_28 : checkTwoVarTree true (327680) (950272) (65536) (32768) (32768) (1032192) (32768) (16384) t_28 = true := combine_splitX2 (by decide) c_24 c_27
private def t_29 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨11,-4⟩ 2) .skip) (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 4) .skip)) (.splitY3 (.leafQ3 4) (.leafQ3 4))) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨15,-5⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨11,-5⟩ 2)) .skip))
private theorem c_29 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (32768) (1032192) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (327680) (983040) (65536) (65536) (32768) (1032192) (32768) (16384) t_30 = true := combine_splitY2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitY3 t_23 t_30
private theorem c_31 : checkTwoVarTree true (327680) (983040) (65536) (65536) (32768) (1015808) (32768) (32768) t_31 = true := combine_splitY3 (by decide) c_23 c_30
private def t_32 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 8) (.leafQ3 3)) (.splitY2 (.splitX2 .skip (.leafQ3 4)) (.leafQ3 3))) (.leafQ3 5))
private theorem c_32 : checkTwoVarTree true (294912) (950272) (32768) (32768) (98304) (999424) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨15,-5⟩ 2)) (.leaf ⟨0,0⟩ ⟨192,-24⟩ ⟨5,-2⟩ 2)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨104,0⟩ ⟨30,-9⟩ 4) (.leafQ3 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨30,-9⟩ 4)) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨11,-4⟩ 3)))
private theorem c_33 : checkTwoVarTree true (360448) (950272) (32768) (32768) (81920) (999424) (16384) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨15,-4⟩ 2)) (.leafQ3 4)) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨104,0⟩ ⟨55,-15⟩ 6)) (.leafQ3 4)))
private theorem c_34 : checkTwoVarTree true (360448) (950272) (32768) (32768) (114688) (999424) (16384) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX3 t_33 t_34
private theorem c_35 : checkTwoVarTree true (360448) (950272) (32768) (32768) (98304) (999424) (32768) (16384) t_35 = true := combine_splitX3 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitX2 t_32 t_35
private theorem c_36 : checkTwoVarTree true (327680) (950272) (65536) (32768) (98304) (999424) (32768) (16384) t_36 = true := combine_splitX2 (by decide) c_32 c_35
private def t_37 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitY2 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2) .skip))
private theorem c_37 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (98304) (999424) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (327680) (983040) (65536) (65536) (98304) (999424) (32768) (16384) t_38 = true := combine_splitY2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 3)) (.splitY2 .skip (.leafQ3 3))) (.leafQ3 5))
private theorem c_39 : checkTwoVarTree true (294912) (950272) (32768) (32768) (98304) (1032192) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨84,0⟩ ⟨14,-5⟩ 5) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨30,-9⟩ 5))) (.splitX2 (.leafQ3 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))) (.splitY2 .skip (.splitX2 (.leafQ3 4) (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨55,-17⟩ 4))))
private theorem c_40 : checkTwoVarTree true (360448) (950272) (32768) (32768) (81920) (1032192) (16384) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨104,0⟩ ⟨30,-9⟩ 5) (.leafQ3 3))) (.leafQ3 5)) (.splitY2 .skip (.leafQ3 5)))
private theorem c_41 : checkTwoVarTree true (360448) (950272) (32768) (32768) (114688) (1032192) (16384) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (360448) (950272) (32768) (32768) (98304) (1032192) (32768) (16384) t_42 = true := combine_splitX3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitX2 t_39 t_42
private theorem c_43 : checkTwoVarTree true (327680) (950272) (65536) (32768) (98304) (1032192) (32768) (16384) t_43 = true := combine_splitX2 (by decide) c_39 c_42
private def t_44 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨176,-4⟩ ⟨11,-4⟩ 2) .skip)) (.leafQ3 4)))
private theorem c_44 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (98304) (1032192) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitY2 t_43 t_44
private theorem c_45 : checkTwoVarTree true (327680) (983040) (65536) (65536) (98304) (1032192) (32768) (16384) t_45 = true := combine_splitY2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitY3 t_38 t_45
private theorem c_46 : checkTwoVarTree true (327680) (983040) (65536) (65536) (98304) (1015808) (32768) (32768) t_46 = true := combine_splitY3 (by decide) c_38 c_45
private def t_47 : TwoVarTree := .splitX3 t_31 t_46
private theorem c_47 : checkTwoVarTree true (327680) (983040) (65536) (65536) (65536) (1015808) (65536) (32768) t_47 = true := combine_splitX3 (by decide) c_31 c_46
private def t_48 : TwoVarTree := .splitY3 t_16 t_47
private theorem c_48 : checkTwoVarTree true (327680) (983040) (65536) (65536) (65536) (983040) (65536) (65536) t_48 = true := combine_splitY3 (by decide) c_16 c_47
private def t_49 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨3,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨5,-3⟩ 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨3,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨2,-1⟩ 2)))
private theorem c_49 : checkTwoVarTree true (425984) (933888) (32768) (16384) (65536) (950272) (65536) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨150,16⟩ ⟨5,-1⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨8,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 3))))
private theorem c_50 : checkTwoVarTree true (409600) (933888) (16384) (16384) (32768) (1015808) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨7,-3⟩ 4))) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 5))
private theorem c_51 : checkTwoVarTree true (442368) (933888) (16384) (16384) (32768) (1015808) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX2 t_50 t_51
private theorem c_52 : checkTwoVarTree true (425984) (933888) (32768) (16384) (32768) (1015808) (32768) (32768) t_52 = true := combine_splitX2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨15,-5⟩ 5) (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨152,0⟩ ⟨14,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨120,0⟩ ⟨14,-5⟩ 3)) (.leaf ⟨0,0⟩ ⟨72,0⟩ ⟨14,-5⟩ 3)) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨30,-9⟩ 5) (.splitX3 (.leaf ⟨0,0⟩ ⟨54,0⟩ ⟨15,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨68,0⟩ ⟨27,-8⟩ 4)))))
private theorem c_53 : checkTwoVarTree true (409600) (933888) (16384) (16384) (98304) (1015808) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨12,-5⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨14,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨15,-5⟩ 4))) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨14,-5⟩ 3))
private theorem c_54 : checkTwoVarTree true (442368) (933888) (16384) (16384) (98304) (1015808) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (425984) (933888) (32768) (16384) (98304) (1015808) (32768) (32768) t_55 = true := combine_splitX2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitX3 t_52 t_55
private theorem c_56 : checkTwoVarTree true (425984) (933888) (32768) (16384) (65536) (1015808) (65536) (32768) t_56 = true := combine_splitX3 (by decide) c_52 c_55
private def t_57 : TwoVarTree := .splitY3 t_49 t_56
private theorem c_57 : checkTwoVarTree true (425984) (933888) (32768) (16384) (65536) (983040) (65536) (65536) t_57 = true := combine_splitY3 (by decide) c_49 c_56
private def t_58 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨5,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨204,-16⟩ ⟨1,-1⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨7,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨5,-3⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨184,0⟩ ⟨13,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨7,-3⟩ 2))))
private theorem c_58 : checkTwoVarTree true (425984) (966656) (32768) (16384) (65536) (983040) (65536) (65536) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitY2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (425984) (950272) (32768) (32768) (65536) (983040) (65536) (65536) t_59 = true := combine_splitY2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitX3 (.leaf ⟨0,0⟩ ⟨208,4⟩ ⟨2,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨1,-1⟩ 2))
private theorem c_60 : checkTwoVarTree true (491520) (933888) (32768) (16384) (65536) (950272) (65536) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨14,-7⟩ 4)) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨5,-3⟩ 2)) (.leaf ⟨0,0⟩ ⟨200,4⟩ ⟨6,-3⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨7,-3⟩ 2)) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨5,-3⟩ 3)))
private theorem c_61 : checkTwoVarTree true (491520) (933888) (32768) (16384) (65536) (1015808) (65536) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitY3 t_60 t_61
private theorem c_62 : checkTwoVarTree true (491520) (933888) (32768) (16384) (65536) (983040) (65536) (65536) t_62 = true := combine_splitY3 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .skip
private theorem c_63 : checkTwoVarTree true (491520) (966656) (32768) (16384) (65536) (983040) (65536) (65536) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitY2 t_62 t_63
private theorem c_64 : checkTwoVarTree true (491520) (950272) (32768) (32768) (65536) (983040) (65536) (65536) t_64 = true := combine_splitY2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := .splitX2 t_59 t_64
private theorem c_65 : checkTwoVarTree true (458752) (950272) (65536) (32768) (65536) (983040) (65536) (65536) t_65 = true := combine_splitX2 (by decide) c_59 c_64
private def t_66 : TwoVarTree := .skip
private theorem c_66 : checkTwoVarTree true (458752) (1015808) (65536) (32768) (65536) (983040) (65536) (65536) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY2 t_65 t_66
private theorem c_67 : checkTwoVarTree true (458752) (983040) (65536) (65536) (65536) (983040) (65536) (65536) t_67 = true := combine_splitY2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitX2 t_48 t_67
private theorem c_68 : checkTwoVarTree true (393216) (983040) (131072) (65536) (65536) (983040) (65536) (65536) t_68 = true := combine_splitX2 (by decide) c_48 c_67

def s3_tree_338 : TwoVarTree := t_68
theorem s3_cert_338 : checkTwoVarTree true (393216) (983040) (131072) (65536) (65536) (983040) (65536) (65536) s3_tree_338 = true := c_68

end DualSmale
