import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨190,-56⟩ 3) (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨172,-32⟩ 4)) (.splitY3 (.leaf ⟨-2,-4⟩ ⟨1,0⟩ ⟨202,-62⟩ 3) (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨154,-32⟩ 4))) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨182,-32⟩ 4) (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨166,-14⟩ 6)) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨172,-32⟩ 4) (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨158,0⟩ 5))) .skip))
private theorem c_0 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (163840) (-1032192) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨158,-32⟩ 5) (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨136,-32⟩ 7)) (.splitY3 (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨154,-16⟩ 5) (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨158,4⟩ 5))) .skip)
private theorem c_1 : checkTwoVarTree false (-983040) (32768) (65536) (32768) (163840) (-999424) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨160,-4⟩ 7) (.splitY2 (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨144,-8⟩ 4) (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨140,4⟩ 5))) (.splitY3 (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨140,0⟩ 7) (.splitY2 (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨134,0⟩ 4) (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨120,0⟩ 6)))) (.splitX3 (.splitY3 .skip (.splitY2 .skip (.leaf ⟨0,-4⟩ ⟨1,0⟩ ⟨180,14⟩ 5))) .skip))
private theorem c_2 : checkTwoVarTree false (-983040) (98304) (65536) (32768) (163840) (-999424) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY2 t_1 t_2
private theorem c_3 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (163840) (-999424) (32768) (16384) t_3 = true := combine_splitY2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitY3 t_0 t_3
private theorem c_4 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (163840) (-1015808) (32768) (32768) t_4 = true := combine_splitY3 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 .skip (.leaf ⟨-2,-4⟩ ⟨1,0⟩ ⟨174,-30⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3)) .skip) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5)) .skip))
private theorem c_5 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (229376) (-1032192) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨152,-16⟩ 7) (.splitY2 (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨144,-16⟩ 4) (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨148,0⟩ 5))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5) (.leaf ⟨0,-28⟩ ⟨0,-1⟩ ⟨200,-24⟩ 7))) .skip)
private theorem c_6 : checkTwoVarTree false (-983040) (32768) (65536) (32768) (229376) (-999424) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨0,-2⟩ ⟨1,0⟩ ⟨152,0⟩ 5) (.splitX2 (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨128,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨148,8⟩ 5))) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 6) (.splitX2 (.leaf ⟨0,-4⟩ ⟨1,0⟩ ⟨136,12⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨112,0⟩ 7))))
private theorem c_7 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (212992) (-999424) (16384) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨132,4⟩ 5) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨106,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨140,32⟩ 3)) .skip)) (.splitY2 (.leaf ⟨8,-36⟩ ⟨0,-1⟩ ⟨188,28⟩ 4) (.leaf ⟨0,0⟩ ⟨0,-1⟩ ⟨200,-72⟩ 5)))
private theorem c_8 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (245760) (-999424) (16384) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX3 t_7 t_8
private theorem c_9 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (229376) (-999424) (32768) (16384) t_9 = true := combine_splitX3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .skip
private theorem c_10 : checkTwoVarTree false (-950272) (98304) (32768) (32768) (229376) (-999424) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX2 t_9 t_10
private theorem c_11 : checkTwoVarTree false (-983040) (98304) (65536) (32768) (229376) (-999424) (32768) (16384) t_11 = true := combine_splitX2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitY2 t_6 t_11
private theorem c_12 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (229376) (-999424) (32768) (16384) t_12 = true := combine_splitY2 (by decide) c_6 c_11
private def t_13 : TwoVarTree := .splitY3 t_5 t_12
private theorem c_13 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (229376) (-1015808) (32768) (32768) t_13 = true := combine_splitY3 (by decide) c_5 c_12
private def t_14 : TwoVarTree := .splitX3 t_4 t_13
private theorem c_14 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (196608) (-1015808) (65536) (32768) t_14 = true := combine_splitX3 (by decide) c_4 c_13
private def t_15 : TwoVarTree := .skip
private theorem c_15 : checkTwoVarTree false (-851968) (65536) (65536) (65536) (196608) (-1015808) (65536) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX2 t_14 t_15
private theorem c_16 : checkTwoVarTree false (-917504) (65536) (131072) (65536) (196608) (-1015808) (65536) (32768) t_16 = true := combine_splitX2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,-1⟩ ⟨1,0⟩ ⟨152,-14⟩ 4) (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨132,-16⟩ 4)) (.leaf ⟨128,40⟩ ⟨0,-1⟩ ⟨0,0⟩ 2)) (.splitY3 (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨148,10⟩ 7) (.splitY2 (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨132,0⟩ 5) (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨122,0⟩ 5))))
private theorem c_17 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (163840) (-966656) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨164,-32⟩ 5) (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨164,-16⟩ 5)) (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitY2 (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨162,-16⟩ 5) (.leaf ⟨0,-2⟩ ⟨1,0⟩ ⟨150,-16⟩ 7)) (.splitY2 (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨146,-16⟩ 6) (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨148,0⟩ 7))))
private theorem c_18 : checkTwoVarTree false (-950272) (32768) (32768) (32768) (163840) (-966656) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree false (-983040) (32768) (65536) (32768) (163840) (-966656) (32768) (16384) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨126,-8⟩ 5) (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨124,4⟩ 5)) (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitY2 (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨122,0⟩ 5) (.leaf ⟨0,-6⟩ ⟨1,0⟩ ⟨118,0⟩ 8)) (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)))
private theorem c_20 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (163840) (-966656) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨162,0⟩ 6) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5)) (.splitY2 (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨144,0⟩ 8) (.splitX2 (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨118,0⟩ 5) (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨130,0⟩ 6))))
private theorem c_21 : checkTwoVarTree false (-950272) (98304) (32768) (32768) (147456) (-966656) (16384) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5) (.splitX2 (.splitX3 (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨128,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4)) .skip)) (.splitY2 (.splitX2 (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨128,0⟩ 6) .skip) (.splitX2 (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) .skip)))
private theorem c_22 : checkTwoVarTree false (-950272) (98304) (32768) (32768) (180224) (-966656) (16384) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX3 t_21 t_22
private theorem c_23 : checkTwoVarTree false (-950272) (98304) (32768) (32768) (163840) (-966656) (32768) (16384) t_23 = true := combine_splitX3 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitX2 t_20 t_23
private theorem c_24 : checkTwoVarTree false (-983040) (98304) (65536) (32768) (163840) (-966656) (32768) (16384) t_24 = true := combine_splitX2 (by decide) c_20 c_23
private def t_25 : TwoVarTree := .splitY2 t_19 t_24
private theorem c_25 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (163840) (-966656) (32768) (16384) t_25 = true := combine_splitY2 (by decide) c_19 c_24
private def t_26 : TwoVarTree := (.splitY2 (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨146,-16⟩ ⟨-1,0⟩ ⟨-5,5⟩ 2))
private theorem c_26 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (163840) (-933888) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY3 t_25 t_26
private theorem c_27 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (163840) (-950272) (32768) (32768) t_27 = true := combine_splitY3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨146,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 6)) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨15,62⟩ 5))
private theorem c_28 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (212992) (-966656) (16384) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY2 (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨132,0⟩ 5) (.leaf ⟨0,-2⟩ ⟨1,0⟩ ⟨134,14⟩ 6))
private theorem c_29 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (245760) (-974848) (16384) (8192) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨118,0⟩ 3) (.leaf ⟨-2,-5⟩ ⟨1,0⟩ ⟨116,-4⟩ 4)) (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨124,0⟩ 5)) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨-1,-4⟩ ⟨1,0⟩ ⟨108,0⟩ 3)) (.splitX3 (.leaf ⟨-2,-8⟩ ⟨1,0⟩ ⟨124,0⟩ 6) (.leaf ⟨-1,-8⟩ ⟨1,0⟩ ⟨136,12⟩ 3))))
private theorem c_30 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (245760) (-958464) (16384) (8192) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitY3 t_29 t_30
private theorem c_31 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (245760) (-966656) (16384) (16384) t_31 = true := combine_splitY3 (by decide) c_29 c_30
private def t_32 : TwoVarTree := .splitX3 t_28 t_31
private theorem c_32 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (229376) (-966656) (32768) (16384) t_32 = true := combine_splitX3 (by decide) c_28 c_31
private def t_33 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨8,31⟩ 3))) (.splitY3 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 6) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨124,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨124,0⟩ 4)) .skip))))
private theorem c_33 : checkTwoVarTree false (-950272) (32768) (32768) (32768) (229376) (-966656) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX2 t_32 t_33
private theorem c_34 : checkTwoVarTree false (-983040) (32768) (65536) (32768) (229376) (-966656) (32768) (16384) t_34 = true := combine_splitX2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,-2⟩ ⟨1,0⟩ ⟨128,6⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨122,0⟩ 6)) (.splitX2 (.leaf ⟨0,-6⟩ ⟨1,0⟩ ⟨134,22⟩ 5) (.leaf ⟨25,-93⟩ ⟨0,0⟩ ⟨128,0⟩ 5))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨29,125⟩ 5))
private theorem c_35 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (212992) (-966656) (16384) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨64,0⟩ 4) (.leaf ⟨-1,-8⟩ ⟨1,0⟩ ⟨126,4⟩ 6)) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨86,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨88,0⟩ 5)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨94,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨64,0⟩ 4))))
private theorem c_36 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (245760) (-974848) (16384) (8192) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨64,0⟩ 5) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5) (.leaf ⟨-2,-11⟩ ⟨1,0⟩ ⟨114,0⟩ 4))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨36,123⟩ 5))
private theorem c_37 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (245760) (-958464) (16384) (8192) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY3 t_36 t_37
private theorem c_38 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (245760) (-966656) (16384) (16384) t_38 = true := combine_splitY3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitX3 t_35 t_38
private theorem c_39 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (229376) (-966656) (32768) (16384) t_39 = true := combine_splitX3 (by decide) c_35 c_38
private def t_40 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨130,0⟩ 7) .skip) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨114,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨130,16⟩ 3)) .skip)) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨8,31⟩ 3)) (.splitY3 .skip (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨-1,-4⟩ ⟨1,0⟩ ⟨124,8⟩ 4) (.leaf ⟨-2,-12⟩ ⟨1,0⟩ ⟨126,0⟩ 4)) .skip) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨37,122⟩ 3) .skip))))
private theorem c_40 : checkTwoVarTree false (-950272) (98304) (32768) (32768) (229376) (-966656) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitX2 t_39 t_40
private theorem c_41 : checkTwoVarTree false (-983040) (98304) (65536) (32768) (229376) (-966656) (32768) (16384) t_41 = true := combine_splitX2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .splitY2 t_34 t_41
private theorem c_42 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (229376) (-966656) (32768) (16384) t_42 = true := combine_splitY2 (by decide) c_34 c_41
private def t_43 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨8,31⟩ 3) (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 1)) (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨19,61⟩ 3) (.leaf ⟨138,-32⟩ ⟨-1,0⟩ ⟨-2,18⟩ 2))) (.splitX3 (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨17,62⟩ 3) (.leaf ⟨41,-121⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨20,61⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨39,115⟩ 3))))
private theorem c_43 : checkTwoVarTree false (-983040) (32768) (65536) (32768) (229376) (-933888) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨33,124⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨23,81⟩ 2)) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨39,122⟩ 4) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨13,38⟩ 2))))
private theorem c_44 : checkTwoVarTree false (-983040) (98304) (65536) (32768) (229376) (-933888) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitY2 t_43 t_44
private theorem c_45 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (229376) (-933888) (32768) (16384) t_45 = true := combine_splitY2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitY3 t_42 t_45
private theorem c_46 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (229376) (-950272) (32768) (32768) t_46 = true := combine_splitY3 (by decide) c_42 c_45
private def t_47 : TwoVarTree := .splitX3 t_27 t_46
private theorem c_47 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (196608) (-950272) (65536) (32768) t_47 = true := combine_splitX3 (by decide) c_27 c_46
private def t_48 : TwoVarTree := (.splitX3 (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) .skip)
private theorem c_48 : checkTwoVarTree false (-851968) (65536) (65536) (65536) (196608) (-950272) (65536) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX2 t_47 t_48
private theorem c_49 : checkTwoVarTree false (-917504) (65536) (131072) (65536) (196608) (-950272) (65536) (32768) t_49 = true := combine_splitX2 (by decide) c_47 c_48
private def t_50 : TwoVarTree := .splitY3 t_16 t_49
private theorem c_50 : checkTwoVarTree false (-917504) (65536) (131072) (65536) (196608) (-983040) (65536) (65536) t_50 = true := combine_splitY3 (by decide) c_16 c_49

def s2_tree_6 : TwoVarTree := t_50
theorem s2_cert_6 : checkTwoVarTree false (-917504) (65536) (131072) (65536) (196608) (-983040) (65536) (65536) s2_tree_6 = true := c_50

end DualSmale
