import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨152,-4⟩ ⟨1,0⟩ 6)) (.splitY2 (.splitX2 (.leaf ⟨1,2⟩ ⟨114,4⟩ ⟨1,0⟩ 5) (.leaf ⟨1,1⟩ ⟨122,-6⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨130,16⟩ ⟨1,0⟩ 5)))))
private theorem c_0 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-1015808) (16384) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨144,18⟩ ⟨1,0⟩ 8)) (.splitY2 (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨128,-8⟩ ⟨1,0⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨152,-18⟩ ⟨1,0⟩ 2) (.leaf ⟨2,4⟩ ⟨148,-52⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,1⟩ ⟨138,16⟩ ⟨1,0⟩ 3))))))
private theorem c_1 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-1015808) (49152) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY3 t_0 t_1
private theorem c_2 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-1015808) (32768) (32768) (32768) t_2 = true := combine_splitY3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨110,-4⟩ ⟨1,0⟩ 7))))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-1,4⟩ ⟨108,0⟩ ⟨1,0⟩ 4))))) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨128,-4⟩ ⟨1,0⟩ 5) (.leaf ⟨1,1⟩ ⟨120,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨148,8⟩ ⟨1,0⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨0,2⟩ ⟨120,0⟩ ⟨1,0⟩ 4) (.leaf ⟨-1,3⟩ ⟨132,-8⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨158,0⟩ ⟨1,0⟩ 4)))))
private theorem c_3 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-1015808) (16384) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨136,-16⟩ ⟨1,0⟩ 3)))))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨122,-12⟩ ⟨1,0⟩ 3))))) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨128,2⟩ ⟨1,0⟩ 5) (.leaf ⟨1,1⟩ ⟨140,-10⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨148,16⟩ ⟨1,0⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨1,0⟩ 3) (.leaf ⟨0,1⟩ ⟨126,4⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨152,16⟩ ⟨1,0⟩ 4)))))
private theorem c_4 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-1015808) (49152) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-1015808) (32768) (32768) (32768) t_5 = true := combine_splitY3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX2 t_2 t_5
private theorem c_6 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-1015808) (32768) (32768) (32768) t_6 = true := combine_splitX2 (by decide) c_2 c_5
private def t_7 : TwoVarTree := (.splitY2 (.leaf ⟨140,-24⟩ ⟨0,0⟩ ⟨0,1⟩ 3) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨166,24⟩ ⟨1,0⟩ 6) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 3)) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 7) (.leaf ⟨0,1⟩ ⟨140,0⟩ ⟨1,-1⟩ 4))) (.splitY2 (.leaf ⟨0,1⟩ ⟨168,16⟩ ⟨1,0⟩ 6) (.leaf ⟨0,8⟩ ⟨168,-16⟩ ⟨1,-1⟩ 6))))
private theorem c_7 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-950272) (32768) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨31,-112⟩ ⟨0,0⟩ 6) (.leaf ⟨0,0⟩ ⟨156,16⟩ ⟨1,0⟩ 4)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 2) (.leaf ⟨-2,8⟩ ⟨160,32⟩ ⟨1,0⟩ 4))) (.leaf ⟨128,0⟩ ⟨34,-123⟩ ⟨0,0⟩ 5))
private theorem c_8 : checkTwoVarTree true (212992) (933888) (16384) (16384) (-950272) (32768) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 2) (.leaf ⟨0,0⟩ ⟨148,16⟩ ⟨1,0⟩ 4)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 2) (.leaf ⟨0,0⟩ ⟨164,16⟩ ⟨1,0⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 6)))
private theorem c_9 : checkTwoVarTree true (245760) (933888) (16384) (16384) (-950272) (32768) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-950272) (32768) (32768) (32768) t_10 = true := combine_splitX2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-2,4⟩ ⟨170,32⟩ ⟨1,0⟩ 6) (.leaf ⟨0,0⟩ ⟨182,56⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4))
private theorem c_11 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-950272) (32768) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-950272) (32768) (32768) (32768) t_12 = true := combine_splitY2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitX2 t_7 t_12
private theorem c_13 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-950272) (32768) (32768) (32768) t_13 = true := combine_splitX2 (by decide) c_7 c_12
private def t_14 : TwoVarTree := .splitX3 t_6 t_13
private theorem c_14 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-983040) (32768) (65536) (32768) t_14 = true := combine_splitX3 (by decide) c_6 c_13
private def t_15 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨114,-16⟩ ⟨1,-1⟩ 4) (.leaf ⟨2,4⟩ ⟨146,-48⟩ ⟨1,-1⟩ 3))) (.splitY2 (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨128,-4⟩ ⟨1,0⟩ 4)) (.splitX2 (.leaf ⟨2,4⟩ ⟨144,-44⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,3⟩ ⟨122,-18⟩ ⟨1,-1⟩ 5))))))
private theorem c_15 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-1015808) (81920) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨130,-4⟩ ⟨1,-1⟩ 4))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨136,-16⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨1,-1⟩ 3))))) (.splitY2 .skip (.splitX2 (.leaf ⟨2,4⟩ ⟨152,-48⟩ ⟨1,-1⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨3,5⟩ ⟨160,-58⟩ ⟨1,0⟩ 2) (.leaf ⟨0,1⟩ ⟨68,4⟩ ⟨1,-1⟩ 5)) (.leaf ⟨1,6⟩ ⟨176,-46⟩ ⟨1,0⟩ 3)))))))
private theorem c_16 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-1015808) (114688) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY3 t_15 t_16
private theorem c_17 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-1015808) (98304) (32768) (32768) t_17 = true := combine_splitY3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitX3 .skip (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨118,0⟩ ⟨1,0⟩ 3))))) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨128,4⟩ ⟨1,0⟩ 4) (.leaf ⟨1,1⟩ ⟨138,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨148,20⟩ ⟨1,0⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨0,2⟩ ⟨136,0⟩ ⟨1,0⟩ 3) (.leaf ⟨0,1⟩ ⟨136,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨164,16⟩ ⟨1,0⟩ 3)))))
private theorem c_18 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-1015808) (81920) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .skip
private theorem c_19 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-1032192) (114688) (16384) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .skip
private theorem c_20 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-999424) (114688) (16384) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨134,32⟩ ⟨1,0⟩ 2)) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨98,-8⟩ ⟨1,-1⟩ 3)))) (.leaf ⟨1,1⟩ ⟨132,10⟩ ⟨1,0⟩ 4)) (.leaf ⟨2,5⟩ ⟨176,-90⟩ ⟨1,-1⟩ 5))
private theorem c_21 : checkTwoVarTree true (212992) (966656) (16384) (16384) (-999424) (114688) (16384) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,2⟩ ⟨150,-12⟩ ⟨1,0⟩ 4) (.leaf ⟨0,1⟩ ⟨124,16⟩ ⟨1,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨156,18⟩ ⟨1,0⟩ 3) (.leaf ⟨0,1⟩ ⟨96,0⟩ ⟨1,-1⟩ 4)) (.leaf ⟨-1,2⟩ ⟨158,28⟩ ⟨1,0⟩ 3)))
private theorem c_22 : checkTwoVarTree true (245760) (966656) (16384) (16384) (-999424) (114688) (16384) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-999424) (114688) (16384) (16384) t_23 = true := combine_splitX2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitY2 t_20 t_23
private theorem c_24 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-999424) (114688) (16384) (16384) t_24 = true := combine_splitY2 (by decide) c_20 c_23
private def t_25 : TwoVarTree := .splitX3 t_19 t_24
private theorem c_25 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-1015808) (114688) (32768) (16384) t_25 = true := combine_splitX3 (by decide) c_19 c_24
private def t_26 : TwoVarTree := .splitY3 t_18 t_25
private theorem c_26 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-1015808) (98304) (32768) (32768) t_26 = true := combine_splitY3 (by decide) c_18 c_25
private def t_27 : TwoVarTree := .splitX2 t_17 t_26
private theorem c_27 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-1015808) (98304) (32768) (32768) t_27 = true := combine_splitX2 (by decide) c_17 c_26
private def t_28 : TwoVarTree := (.splitY3 (.leaf ⟨124,-16⟩ ⟨0,0⟩ ⟨0,1⟩ 4) (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,3⟩ ⟨116,-18⟩ ⟨1,-1⟩ 6) (.splitY2 (.leaf ⟨116,-2⟩ ⟨-4,-12⟩ ⟨0,1⟩ 3) (.leaf ⟨2,4⟩ ⟨136,-32⟩ ⟨1,-1⟩ 3)))) (.leaf ⟨142,-16⟩ ⟨0,0⟩ ⟨0,1⟩ 1)))
private theorem c_28 : checkTwoVarTree true (147456) (933888) (16384) (16384) (-950272) (98304) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY3 (.leaf ⟨126,-16⟩ ⟨0,0⟩ ⟨0,1⟩ 8) (.splitX3 .skip (.leaf ⟨64,0⟩ ⟨15,-62⟩ ⟨0,0⟩ 4)))
private theorem c_29 : checkTwoVarTree true (180224) (925696) (16384) (8192) (-950272) (98304) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 4) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨128,8⟩ ⟨1,0⟩ 3) (.leaf ⟨2,4⟩ ⟨140,-32⟩ ⟨1,-1⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨132,8⟩ ⟨1,0⟩ 3) (.splitX3 .skip (.leaf ⟨0,3⟩ ⟨108,-6⟩ ⟨1,-1⟩ 3))) (.leaf ⟨0,3⟩ ⟨114,-14⟩ ⟨1,-1⟩ 3))) (.leaf ⟨0,1⟩ ⟨152,0⟩ ⟨1,-1⟩ 4)))
private theorem c_30 : checkTwoVarTree true (180224) (942080) (16384) (8192) (-950272) (98304) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitY2 t_29 t_30
private theorem c_31 : checkTwoVarTree true (180224) (933888) (16384) (16384) (-950272) (98304) (32768) (32768) t_31 = true := combine_splitY2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := .splitX2 t_28 t_31
private theorem c_32 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-950272) (98304) (32768) (32768) t_32 = true := combine_splitX2 (by decide) c_28 c_31
private def t_33 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 4) (.splitX3 (.leaf ⟨1,1⟩ ⟨144,-16⟩ ⟨1,-1⟩ 5) (.leaf ⟨0,1⟩ ⟨170,0⟩ ⟨1,-2⟩ 4))) (.splitY3 (.leaf ⟨0,1⟩ ⟨156,4⟩ ⟨1,-1⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨138,0⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,3⟩ ⟨186,-24⟩ ⟨1,-2⟩ 3)) (.leaf ⟨-2,4⟩ ⟨194,66⟩ ⟨1,-1⟩ 2))))
private theorem c_33 : checkTwoVarTree true (147456) (966656) (16384) (16384) (-950272) (98304) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨94,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨124,-14⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨156,16⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨132,-4⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨108,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨-2,10⟩ ⟨184,24⟩ ⟨1,-1⟩ 3))) (.leaf ⟨0,1⟩ ⟨166,0⟩ ⟨1,-1⟩ 7))
private theorem c_34 : checkTwoVarTree true (180224) (966656) (16384) (16384) (-950272) (98304) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-950272) (98304) (32768) (32768) t_35 = true := combine_splitX2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitY2 t_32 t_35
private theorem c_36 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-950272) (98304) (32768) (32768) t_36 = true := combine_splitY2 (by decide) c_32 c_35
private def t_37 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 3) (.leaf ⟨0,1⟩ ⟨164,20⟩ ⟨1,0⟩ 4)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨33,-124⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,3⟩ ⟨138,-16⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,1⟩ ⟨160,24⟩ ⟨1,0⟩ 4)))
private theorem c_37 : checkTwoVarTree true (212992) (925696) (16384) (8192) (-950272) (98304) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨142,18⟩ ⟨1,0⟩ 6) (.leaf ⟨-1,9⟩ ⟨124,0⟩ ⟨1,-1⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨144,6⟩ ⟨1,0⟩ 3) (.leaf ⟨0,1⟩ ⟨142,24⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨136,0⟩ ⟨1,-1⟩ 4)))
private theorem c_38 : checkTwoVarTree true (212992) (942080) (16384) (8192) (-950272) (98304) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (212992) (933888) (16384) (16384) (-950272) (98304) (32768) (32768) t_39 = true := combine_splitY2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 4) (.leaf ⟨0,0⟩ ⟨174,16⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,3⟩ ⟨130,-4⟩ ⟨1,0⟩ 4) (.leaf ⟨0,1⟩ ⟨128,2⟩ ⟨1,0⟩ 4)) (.leaf ⟨-2,8⟩ ⟨176,32⟩ ⟨1,0⟩ 3)))
private theorem c_40 : checkTwoVarTree true (245760) (925696) (16384) (8192) (-950272) (98304) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨144,16⟩ ⟨1,0⟩ 4) (.leaf ⟨0,1⟩ ⟨186,62⟩ ⟨1,0⟩ 3)) (.splitX3 (.leaf ⟨0,1⟩ ⟨148,16⟩ ⟨1,0⟩ 4) (.leaf ⟨-4,9⟩ ⟨206,76⟩ ⟨1,0⟩ 3)))
private theorem c_41 : checkTwoVarTree true (245760) (942080) (16384) (8192) (-950272) (98304) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (245760) (933888) (16384) (16384) (-950272) (98304) (32768) (32768) t_42 = true := combine_splitY2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitX2 t_39 t_42
private theorem c_43 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-950272) (98304) (32768) (32768) t_43 = true := combine_splitX2 (by decide) c_39 c_42
private def t_44 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨156,48⟩ ⟨1,0⟩ 7) (.leaf ⟨0,1⟩ ⟨160,0⟩ ⟨1,-1⟩ 6)) (.splitY2 (.leaf ⟨-2,8⟩ ⟨204,40⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨150,0⟩ ⟨1,-1⟩ 5)))
private theorem c_44 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-950272) (98304) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitY2 t_43 t_44
private theorem c_45 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-950272) (98304) (32768) (32768) t_45 = true := combine_splitY2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitX2 t_36 t_45
private theorem c_46 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-950272) (98304) (32768) (32768) t_46 = true := combine_splitX2 (by decide) c_36 c_45
private def t_47 : TwoVarTree := .splitX3 t_27 t_46
private theorem c_47 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-983040) (98304) (65536) (32768) t_47 = true := combine_splitX3 (by decide) c_27 c_46
private def t_48 : TwoVarTree := .splitY3 t_14 t_47
private theorem c_48 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-983040) (65536) (65536) (65536) t_48 = true := combine_splitY3 (by decide) c_14 c_47
private def t_49 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨88,0⟩ ⟨1,-1⟩ 6) (.leaf ⟨0,1⟩ ⟨98,-4⟩ ⟨1,-1⟩ 5))) (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨124,-8⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,3⟩ ⟨122,-4⟩ ⟨1,-1⟩ 3))))
private theorem c_49 : checkTwoVarTree true (147456) (991232) (16384) (8192) (-1015808) (32768) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨142,24⟩ ⟨1,0⟩ 5) (.leaf ⟨0,1⟩ ⟨122,0⟩ ⟨1,-1⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨128,-24⟩ ⟨1,-1⟩ 3) (.splitY2 (.leaf ⟨2,4⟩ ⟨162,-76⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨88,2⟩ ⟨1,-1⟩ 4))) (.leaf ⟨0,1⟩ ⟨150,0⟩ ⟨1,-1⟩ 3)))
private theorem c_50 : checkTwoVarTree true (147456) (1007616) (16384) (8192) (-1015808) (32768) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (147456) (999424) (16384) (16384) (-1015808) (32768) (32768) (32768) t_51 = true := combine_splitY2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨130,-4⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨172,16⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨128,8⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨134,-16⟩ ⟨1,-1⟩ 5))) (.splitY3 (.leaf ⟨0,1⟩ ⟨152,16⟩ ⟨1,0⟩ 6) (.splitX3 (.leaf ⟨2,2⟩ ⟨164,-78⟩ ⟨1,-1⟩ 4) (.leaf ⟨-1,2⟩ ⟨218,42⟩ ⟨1,0⟩ 3))))
private theorem c_52 : checkTwoVarTree true (180224) (999424) (16384) (16384) (-1015808) (32768) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX2 t_51 t_52
private theorem c_53 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-1015808) (32768) (32768) (32768) t_53 = true := combine_splitX2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨-3,4⟩ ⟨218,58⟩ ⟨1,0⟩ 4))
private theorem c_54 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-950272) (32768) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX3 t_53 t_54
private theorem c_55 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-983040) (32768) (65536) (32768) t_55 = true := combine_splitX3 (by decide) c_53 c_54
private def t_56 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨160,-24⟩ ⟨1,-1⟩ 4)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨166,-34⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,4⟩ ⟨180,-42⟩ ⟨1,-2⟩ 3)))) (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨132,-16⟩ ⟨1,-1⟩ 6) (.splitX2 (.leaf ⟨0,1⟩ ⟨140,16⟩ ⟨1,-1⟩ 2) (.leaf ⟨0,1⟩ ⟨154,8⟩ ⟨1,-1⟩ 2))) (.splitX3 (.leaf ⟨2,5⟩ ⟨170,-44⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-2⟩ 8))))
private theorem c_56 : checkTwoVarTree true (147456) (999424) (16384) (16384) (-1015808) (98304) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨130,12⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨124,0⟩ ⟨1,-1⟩ 7)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨136,0⟩ ⟨1,-1⟩ 5))) (.splitY3 (.leaf ⟨1,2⟩ ⟨172,-58⟩ ⟨1,-1⟩ 5) (.splitX3 (.leaf ⟨1,1⟩ ⟨136,-8⟩ ⟨1,-1⟩ 5) (.leaf ⟨1,3⟩ ⟨196,-16⟩ ⟨1,-2⟩ 4))))
private theorem c_57 : checkTwoVarTree true (180224) (999424) (16384) (16384) (-1015808) (98304) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX2 t_56 t_57
private theorem c_58 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-1015808) (98304) (32768) (32768) t_58 = true := combine_splitX2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨172,0⟩ ⟨1,-2⟩ 5) (.leaf ⟨0,1⟩ ⟨156,16⟩ ⟨1,-2⟩ 7)) (.leaf ⟨-2,4⟩ ⟨182,76⟩ ⟨1,-1⟩ 3)) (.leaf ⟨-1,4⟩ ⟨210,40⟩ ⟨1,-1⟩ 7))
private theorem c_59 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-950272) (98304) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-983040) (98304) (65536) (32768) t_60 = true := combine_splitX3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitY3 t_55 t_60
private theorem c_61 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-983040) (65536) (65536) (65536) t_61 = true := combine_splitY3 (by decide) c_55 c_60
private def t_62 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨152,-24⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨98,0⟩ ⟨1,-1⟩ 4)) (.leaf ⟨0,1⟩ ⟨140,16⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,1⟩ ⟨118,4⟩ ⟨1,-1⟩ 6)) (.leaf ⟨0,1⟩ ⟨184,0⟩ ⟨1,-1⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨138,-16⟩ ⟨1,-1⟩ 6) (.leaf ⟨0,1⟩ ⟨132,0⟩ ⟨1,-1⟩ 6)) (.leaf ⟨0,1⟩ ⟨164,0⟩ ⟨1,-1⟩ 4)))
private theorem c_62 : checkTwoVarTree true (163840) (1032192) (32768) (16384) (-1015808) (32768) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 5)
private theorem c_63 : checkTwoVarTree true (163840) (1032192) (32768) (16384) (-950272) (32768) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitX3 t_62 t_63
private theorem c_64 : checkTwoVarTree true (163840) (1032192) (32768) (16384) (-983040) (32768) (65536) (32768) t_64 = true := combine_splitX3 (by decide) c_62 c_63
private def t_65 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨152,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨194,40⟩ ⟨1,-1⟩ 3)) (.splitX3 (.leaf ⟨1,1⟩ ⟨156,-10⟩ ⟨1,-2⟩ 5) (.leaf ⟨0,1⟩ ⟨156,16⟩ ⟨1,-2⟩ 4))) (.leaf ⟨0,1⟩ ⟨170,2⟩ ⟨1,-2⟩ 7)) (.splitY2 (.leaf ⟨0,1⟩ ⟨162,0⟩ ⟨1,-1⟩ 5) (.splitY3 (.leaf ⟨0,1⟩ ⟨180,16⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨198,0⟩ ⟨1,-2⟩ 4))))
private theorem c_65 : checkTwoVarTree true (163840) (1032192) (32768) (16384) (-1015808) (98304) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 2))
private theorem c_66 : checkTwoVarTree true (163840) (1032192) (32768) (16384) (-950272) (98304) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitX3 t_65 t_66
private theorem c_67 : checkTwoVarTree true (163840) (1032192) (32768) (16384) (-983040) (98304) (65536) (32768) t_67 = true := combine_splitX3 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitY3 t_64 t_67
private theorem c_68 : checkTwoVarTree true (163840) (1032192) (32768) (16384) (-983040) (65536) (65536) (65536) t_68 = true := combine_splitY3 (by decide) c_64 c_67
private def t_69 : TwoVarTree := .splitY2 t_61 t_68
private theorem c_69 : checkTwoVarTree true (163840) (1015808) (32768) (32768) (-983040) (65536) (65536) (65536) t_69 = true := combine_splitY2 (by decide) c_61 c_68
private def t_70 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,2⟩ ⟨1,0⟩ 4) (.leaf ⟨1,0⟩ ⟨138,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨-2,8⟩ ⟨182,32⟩ ⟨1,0⟩ 3)) (.splitX3 (.leaf ⟨1,1⟩ ⟨144,-8⟩ ⟨1,0⟩ 5) (.leaf ⟨0,1⟩ ⟨170,32⟩ ⟨1,0⟩ 3))) (.leaf ⟨0,1⟩ ⟨164,16⟩ ⟨1,0⟩ 5))
private theorem c_70 : checkTwoVarTree true (212992) (999424) (16384) (16384) (-1015808) (32768) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨148,-16⟩ ⟨1,0⟩ 5) (.leaf ⟨0,2⟩ ⟨186,30⟩ ⟨1,0⟩ 3)) (.splitX3 (.leaf ⟨0,1⟩ ⟨146,0⟩ ⟨1,0⟩ 4) (.leaf ⟨-2,4⟩ ⟨188,48⟩ ⟨1,0⟩ 3))) (.leaf ⟨0,1⟩ ⟨154,32⟩ ⟨1,0⟩ 5))
private theorem c_71 : checkTwoVarTree true (245760) (999424) (16384) (16384) (-1015808) (32768) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitX2 t_70 t_71
private theorem c_72 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-1015808) (32768) (32768) (32768) t_72 = true := combine_splitX2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 6) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 7))
private theorem c_73 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-950272) (32768) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitX3 t_72 t_73
private theorem c_74 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-983040) (32768) (65536) (32768) t_74 = true := combine_splitX3 (by decide) c_72 c_73
private def t_75 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨144,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,1⟩ ⟨176,32⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,5⟩ ⟨104,-6⟩ ⟨1,-1⟩ 3)) (.leaf ⟨2,5⟩ ⟨170,-90⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,1⟩ ⟨120,0⟩ ⟨1,-1⟩ 4)))
private theorem c_75 : checkTwoVarTree true (212992) (991232) (16384) (8192) (-1015808) (98304) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨118,-16⟩ ⟨1,-1⟩ 5) (.leaf ⟨0,1⟩ ⟨178,0⟩ ⟨1,-1⟩ 3)) (.splitX3 (.leaf ⟨0,1⟩ ⟨124,-8⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨168,16⟩ ⟨1,-1⟩ 3)))
private theorem c_76 : checkTwoVarTree true (212992) (1007616) (16384) (8192) (-1015808) (98304) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitY2 t_75 t_76
private theorem c_77 : checkTwoVarTree true (212992) (999424) (16384) (16384) (-1015808) (98304) (32768) (32768) t_77 = true := combine_splitY2 (by decide) c_75 c_76
private def t_78 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨142,16⟩ ⟨1,0⟩ 4) (.leaf ⟨-4,7⟩ ⟨190,62⟩ ⟨1,0⟩ 3)) (.splitX3 (.leaf ⟨0,1⟩ ⟨150,20⟩ ⟨1,0⟩ 4) (.leaf ⟨-4,7⟩ ⟨192,64⟩ ⟨1,0⟩ 3))) (.splitY3 (.leaf ⟨0,1⟩ ⟨184,32⟩ ⟨1,0⟩ 3) (.leaf ⟨0,1⟩ ⟨158,-26⟩ ⟨1,-1⟩ 4)))
private theorem c_78 : checkTwoVarTree true (245760) (999424) (16384) (16384) (-1015808) (98304) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitX2 t_77 t_78
private theorem c_79 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-1015808) (98304) (32768) (32768) t_79 = true := combine_splitX2 (by decide) c_77 c_78
private def t_80 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨204,32⟩ ⟨1,-1⟩ 5))
private theorem c_80 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-950272) (98304) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitX3 t_79 t_80
private theorem c_81 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-983040) (98304) (65536) (32768) t_81 = true := combine_splitX3 (by decide) c_79 c_80
private def t_82 : TwoVarTree := .splitY3 t_74 t_81
private theorem c_82 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-983040) (65536) (65536) (65536) t_82 = true := combine_splitY3 (by decide) c_74 c_81
private def t_83 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨218,10⟩ ⟨1,0⟩ 4) (.splitY2 (.leaf ⟨-2,4⟩ ⟨194,64⟩ ⟨1,0⟩ 3) .skip)) (.leaf ⟨0,7⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨174,0⟩ ⟨1,-1⟩ 5) .skip) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 8)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3)))
private theorem c_83 : checkTwoVarTree true (229376) (1032192) (32768) (16384) (-983040) (65536) (65536) (65536) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitY2 t_82 t_83
private theorem c_84 : checkTwoVarTree true (229376) (1015808) (32768) (32768) (-983040) (65536) (65536) (65536) t_84 = true := combine_splitY2 (by decide) c_82 c_83
private def t_85 : TwoVarTree := .splitX2 t_69 t_84
private theorem c_85 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-983040) (65536) (65536) (65536) t_85 = true := combine_splitX2 (by decide) c_69 c_84
private def t_86 : TwoVarTree := .splitY2 t_48 t_85
private theorem c_86 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-983040) (65536) (65536) (65536) t_86 = true := combine_splitY2 (by decide) c_48 c_85

def s3_tree_186 : TwoVarTree := t_86
theorem s3_cert_186 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-983040) (65536) (65536) (65536) s3_tree_186 = true := c_86

end DualSmale
