import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨3,-4⟩ ⟨158,52⟩ 4) .skip) (.splitX2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,-2⟩ ⟨110,10⟩ 4)) .skip)) .skip) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,-1⟩ ⟨3,-40⟩ ⟨218,-22⟩ 3) .skip) (.splitX2 (.leaf ⟨0,-1⟩ ⟨5,-36⟩ ⟨218,-48⟩ 3) .skip)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨156,28⟩ 5) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨152,24⟩ 5) .skip)))) .skip)
private theorem c_0 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (-491520) (933888) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨4,-4⟩ ⟨136,24⟩ 3)) .skip) (.splitX2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨7,-11⟩ ⟨144,16⟩ 3)) .skip)) .skip)
private theorem c_1 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-507904) (933888) (16384) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,-1⟩ ⟨8,-37⟩ ⟨218,-50⟩ 3) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨2,-3⟩ ⟨120,16⟩ 5) (.leaf ⟨0,-1⟩ ⟨10,-47⟩ ⟨218,-26⟩ 2)) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨112,0⟩ 3) (.leaf ⟨1,0⟩ ⟨2,-9⟩ ⟨144,8⟩ 3)) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨170,26⟩ 3) (.leaf ⟨1,0⟩ ⟨3,-4⟩ ⟨180,36⟩ 3)) .skip)))
private theorem c_2 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-475136) (933888) (16384) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-491520) (933888) (32768) (16384) t_3 = true := combine_splitX3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .skip
private theorem c_4 : checkTwoVarTree true (-950272) (98304) (32768) (32768) (-491520) (933888) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (-491520) (933888) (32768) (16384) t_5 = true := combine_splitX2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitY2 t_0 t_5
private theorem c_6 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-491520) (933888) (32768) (16384) t_6 = true := combine_splitY2 (by decide) c_0 c_5
private def t_7 : TwoVarTree := .skip
private theorem c_7 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-491520) (966656) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-491520) (950272) (32768) (32768) t_8 = true := combine_splitY3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨2,-16⟩ ⟨140,20⟩ 3) (.leaf ⟨1,0⟩ ⟨1,-4⟩ ⟨132,28⟩ 3)) (.splitY3 (.leaf ⟨1,0⟩ ⟨-1,-12⟩ ⟨112,4⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨112,18⟩ 3))) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨114,16⟩ 4)))
private theorem c_9 : checkTwoVarTree true (-1015808) (16384) (32768) (16384) (-442368) (925696) (16384) (8192) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,-50⟩ ⟨112,0⟩ 4) (.leaf ⟨0,0⟩ ⟨3,-50⟩ ⟨110,6⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨126,26⟩ 3)) (.splitY3 (.leaf ⟨1,0⟩ ⟨4,-11⟩ ⟨128,16⟩ 3) (.leaf ⟨1,0⟩ ⟨3,-12⟩ ⟨120,0⟩ 4))) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨4,-4⟩ ⟨148,52⟩ 3)))
private theorem c_10 : checkTwoVarTree true (-1015808) (49152) (32768) (16384) (-442368) (925696) (16384) (8192) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (-442368) (925696) (16384) (8192) t_11 = true := combine_splitY2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨1,-4⟩ ⟨124,8⟩ 6) (.leaf ⟨1,0⟩ ⟨1,-4⟩ ⟨120,16⟩ 5)) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨132,16⟩ 4) (.leaf ⟨1,0⟩ ⟨3,-4⟩ ⟨136,32⟩ 4)) .skip))
private theorem c_12 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (-442368) (942080) (16384) (8192) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY3 t_11 t_12
private theorem c_13 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (-442368) (933888) (16384) (16384) t_13 = true := combine_splitY3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := (.splitY3 (.leaf ⟨112,28⟩ ⟨-1,1⟩ ⟨0,0⟩ 5) (.splitY2 (.splitX2 (.leaf ⟨0,-1⟩ ⟨5,-35⟩ ⟨218,-6⟩ 5) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,-3⟩ ⟨136,24⟩ 3))) (.splitX2 (.leaf ⟨0,-1⟩ ⟨5,-39⟩ ⟨218,-10⟩ 4) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨148,40⟩ 3)))))
private theorem c_14 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (-409600) (933888) (16384) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (-425984) (933888) (32768) (16384) t_15 = true := combine_splitX3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .skip
private theorem c_16 : checkTwoVarTree true (-950272) (32768) (32768) (32768) (-425984) (933888) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (-425984) (933888) (32768) (16384) t_17 = true := combine_splitX2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨108,20⟩ 6) (.splitY3 (.leaf ⟨1,0⟩ ⟨2,-4⟩ ⟨106,10⟩ 3) (.leaf ⟨1,0⟩ ⟨2,-4⟩ ⟨136,30⟩ 3))) (.splitX3 (.leaf ⟨1,0⟩ ⟨1,-2⟩ ⟨148,32⟩ 4) (.leaf ⟨1,0⟩ ⟨4,-8⟩ ⟨140,20⟩ 4)))
private theorem c_18 : checkTwoVarTree true (-1015808) (81920) (32768) (16384) (-442368) (925696) (16384) (8192) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨90,6⟩ 4) (.leaf ⟨1,0⟩ ⟨2,-4⟩ ⟨114,12⟩ 3)) (.splitY3 (.leaf ⟨1,0⟩ ⟨1,-4⟩ ⟨120,16⟩ 3) (.leaf ⟨1,0⟩ ⟨0,-12⟩ ⟨120,0⟩ 4))) (.splitX3 (.leaf ⟨1,0⟩ ⟨2,-4⟩ ⟨156,32⟩ 4) (.leaf ⟨1,0⟩ ⟨3,-5⟩ ⟨128,8⟩ 8)))
private theorem c_19 : checkTwoVarTree true (-1015808) (114688) (32768) (16384) (-442368) (925696) (16384) (8192) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-442368) (925696) (16384) (8192) t_20 = true := combine_splitY2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨1,-2⟩ ⟨160,44⟩ 3) (.splitY3 (.leaf ⟨1,0⟩ ⟨2,-10⟩ ⟨126,2⟩ 3) (.leaf ⟨1,0⟩ ⟨4,-8⟩ ⟨140,16⟩ 3))) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨5,-8⟩ ⟨168,36⟩ 3) (.splitY3 (.leaf ⟨1,0⟩ ⟨4,-9⟩ ⟨134,8⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨126,8⟩ 3))) .skip))
private theorem c_21 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-442368) (942080) (16384) (8192) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-442368) (933888) (16384) (16384) t_22 = true := combine_splitY3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨112,18⟩ 3) (.leaf ⟨0,-1⟩ ⟨10,-39⟩ ⟨218,-20⟩ 2)) (.leaf ⟨128,0⟩ ⟨-1,1⟩ ⟨0,0⟩ 4)) (.splitX3 (.leaf ⟨1,0⟩ ⟨3,-4⟩ ⟨138,32⟩ 3) (.leaf ⟨1,0⟩ ⟨2,-4⟩ ⟨136,32⟩ 3)))
private theorem c_23 : checkTwoVarTree true (-1015808) (81920) (32768) (16384) (-409600) (925696) (16384) (8192) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨2,-7⟩ ⟨112,4⟩ 4) (.leaf ⟨1,0⟩ ⟨2,-4⟩ ⟨124,16⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨124,32⟩ 4)) (.splitX3 (.leaf ⟨1,0⟩ ⟨2,-8⟩ ⟨124,4⟩ 5) (.leaf ⟨1,0⟩ ⟨3,-4⟩ ⟨142,36⟩ 3)))
private theorem c_24 : checkTwoVarTree true (-1015808) (114688) (32768) (16384) (-409600) (925696) (16384) (8192) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-409600) (925696) (16384) (8192) t_25 = true := combine_splitY2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,-1⟩ ⟨7,-31⟩ ⟨218,-48⟩ 5) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨108,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨130,18⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨4,-4⟩ ⟨140,32⟩ 4) (.leaf ⟨1,0⟩ ⟨1,-4⟩ ⟨104,0⟩ 6)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨114,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨110,0⟩ 4))))
private theorem c_26 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-409600) (942080) (16384) (8192) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY3 t_25 t_26
private theorem c_27 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-409600) (933888) (16384) (16384) t_27 = true := combine_splitY3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitX3 t_22 t_27
private theorem c_28 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-425984) (933888) (32768) (16384) t_28 = true := combine_splitX3 (by decide) c_22 c_27
private def t_29 : TwoVarTree := .skip
private theorem c_29 : checkTwoVarTree true (-950272) (98304) (32768) (32768) (-425984) (933888) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (-425984) (933888) (32768) (16384) t_30 = true := combine_splitX2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitY2 t_17 t_30
private theorem c_31 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-425984) (933888) (32768) (16384) t_31 = true := combine_splitY2 (by decide) c_17 c_30
private def t_32 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨144,16⟩ 3) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) .skip) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨3,-5⟩ ⟨168,52⟩ 5) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,16⟩ 5) .skip)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨164,0⟩ 4))) .skip)
private theorem c_32 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (-425984) (966656) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) .skip) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,-1⟩ ⟨6,-39⟩ ⟨218,-10⟩ 3) .skip) (.splitX2 (.leaf ⟨0,-1⟩ ⟨9,-40⟩ ⟨218,-12⟩ 3) .skip)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨190,10⟩ 4))) .skip)
private theorem c_33 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (-425984) (966656) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-425984) (966656) (32768) (16384) t_34 = true := combine_splitY2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitY3 t_31 t_34
private theorem c_35 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-425984) (950272) (32768) (32768) t_35 = true := combine_splitY3 (by decide) c_31 c_34
private def t_36 : TwoVarTree := .splitX3 t_8 t_35
private theorem c_36 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-458752) (950272) (65536) (32768) t_36 = true := combine_splitX3 (by decide) c_8 c_35
private def t_37 : TwoVarTree := .skip
private theorem c_37 : checkTwoVarTree true (-851968) (65536) (65536) (65536) (-458752) (950272) (65536) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (-917504) (65536) (131072) (65536) (-458752) (950272) (65536) (32768) t_38 = true := combine_splitX2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨8,-11⟩ ⟨160,16⟩ 5) .skip) (.splitX2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨8,-11⟩ ⟨136,0⟩ 4)) .skip)) .skip)
private theorem c_39 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-507904) (933888) (16384) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨12,-11⟩ ⟨154,46⟩ 3) (.leaf ⟨1,0⟩ ⟨9,-11⟩ ⟨148,20⟩ 3)) (.leaf ⟨1,0⟩ ⟨11,-16⟩ ⟨158,44⟩ 4)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨6,-12⟩ ⟨144,16⟩ 4)))
private theorem c_40 : checkTwoVarTree true (-1015808) (147456) (32768) (16384) (-475136) (925696) (16384) (8192) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨11,-12⟩ ⟨138,18⟩ 3) (.leaf ⟨1,0⟩ ⟨9,-11⟩ ⟨132,4⟩ 3)) (.leaf ⟨1,0⟩ ⟨11,-10⟩ ⟨142,32⟩ 4)) (.splitX3 (.leaf ⟨1,0⟩ ⟨10,-12⟩ ⟨160,16⟩ 3) (.leaf ⟨1,0⟩ ⟨6,-10⟩ ⟨122,2⟩ 5)))
private theorem c_41 : checkTwoVarTree true (-1015808) (180224) (32768) (16384) (-475136) (925696) (16384) (8192) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-475136) (925696) (16384) (8192) t_42 = true := combine_splitY2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨1,0⟩ ⟨3,-4⟩ ⟨138,8⟩ 3)) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨138,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨122,0⟩ 3)) .skip))
private theorem c_43 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-475136) (942080) (16384) (8192) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY3 t_42 t_43
private theorem c_44 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-475136) (933888) (16384) (16384) t_44 = true := combine_splitY3 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitX3 t_39 t_44
private theorem c_45 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-491520) (933888) (32768) (16384) t_45 = true := combine_splitX3 (by decide) c_39 c_44
private def t_46 : TwoVarTree := .skip
private theorem c_46 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (-491520) (933888) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX2 t_45 t_46
private theorem c_47 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (-491520) (933888) (32768) (16384) t_47 = true := combine_splitX2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨21,-39⟩ ⟨128,0⟩ 6) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨168,0⟩ 4)) (.splitX2 (.leaf ⟨1,0⟩ ⟨19,-19⟩ ⟨192,8⟩ 4) (.leaf ⟨1,0⟩ ⟨9,-11⟩ ⟨168,-16⟩ 4))) .skip)
private theorem c_48 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-507904) (933888) (16384) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨10,-13⟩ ⟨132,2⟩ 4) (.leaf ⟨1,0⟩ ⟨15,-21⟩ ⟨160,32⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨130,0⟩ 4) (.leaf ⟨1,0⟩ ⟨7,-11⟩ ⟨126,0⟩ 4))) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨15,-18⟩ ⟨148,4⟩ 3) (.leaf ⟨1,0⟩ ⟨14,-15⟩ ⟨128,4⟩ 6)) (.splitX3 (.leaf ⟨1,0⟩ ⟨9,-12⟩ ⟨156,0⟩ 3) (.leaf ⟨1,0⟩ ⟨8,-13⟩ ⟨138,0⟩ 3))))
private theorem c_49 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-475136) (925696) (16384) (8192) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨140,0⟩ 7) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨176,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6))
private theorem c_50 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-475136) (942080) (16384) (8192) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY3 t_49 t_50
private theorem c_51 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-475136) (933888) (16384) (16384) t_51 = true := combine_splitY3 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitX3 t_48 t_51
private theorem c_52 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-491520) (933888) (32768) (16384) t_52 = true := combine_splitX3 (by decide) c_48 c_51
private def t_53 : TwoVarTree := .skip
private theorem c_53 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (-491520) (933888) (32768) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitX2 t_52 t_53
private theorem c_54 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (-491520) (933888) (32768) (16384) t_54 = true := combine_splitX2 (by decide) c_52 c_53
private def t_55 : TwoVarTree := .splitY2 t_47 t_54
private theorem c_55 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-491520) (933888) (32768) (16384) t_55 = true := combine_splitY2 (by decide) c_47 c_54
private def t_56 : TwoVarTree := .skip
private theorem c_56 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-491520) (966656) (32768) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitY3 t_55 t_56
private theorem c_57 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-491520) (950272) (32768) (32768) t_57 = true := combine_splitY3 (by decide) c_55 c_56
private def t_58 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨7,-18⟩ ⟨140,16⟩ 3) (.leaf ⟨1,0⟩ ⟨4,-10⟩ ⟨108,2⟩ 3)) (.splitY3 (.leaf ⟨1,0⟩ ⟨3,-8⟩ ⟨128,16⟩ 3) (.leaf ⟨1,0⟩ ⟨5,-10⟩ ⟨142,16⟩ 3))) (.splitX3 (.leaf ⟨1,0⟩ ⟨3,-4⟩ ⟨168,40⟩ 4) (.leaf ⟨1,0⟩ ⟨3,-4⟩ ⟨148,24⟩ 4)))
private theorem c_58 : checkTwoVarTree true (-1015808) (147456) (32768) (16384) (-442368) (925696) (16384) (8192) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨7,-19⟩ ⟨124,4⟩ 7) (.leaf ⟨1,0⟩ ⟨12,-18⟩ ⟨164,34⟩ 4)) (.splitX3 (.leaf ⟨1,0⟩ ⟨3,-4⟩ ⟨122,8⟩ 4) (.leaf ⟨1,0⟩ ⟨10,-12⟩ ⟨168,30⟩ 3)))
private theorem c_59 : checkTwoVarTree true (-1015808) (180224) (32768) (16384) (-442368) (925696) (16384) (8192) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY2 t_58 t_59
private theorem c_60 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-442368) (925696) (16384) (8192) t_60 = true := combine_splitY2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨2,-4⟩ ⟨128,8⟩ 4) (.splitY3 (.leaf ⟨1,0⟩ ⟨5,-12⟩ ⟨144,8⟩ 3) (.leaf ⟨1,0⟩ ⟨7,-10⟩ ⟨152,16⟩ 3))) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨130,0⟩ 5))) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨3,-12⟩ ⟨132,0⟩ 4) (.leaf ⟨1,0⟩ ⟨4,-12⟩ ⟨130,2⟩ 6)) (.splitX3 (.leaf ⟨1,0⟩ ⟨3,-3⟩ ⟨176,16⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨132,0⟩ 5))))
private theorem c_61 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-442368) (942080) (16384) (8192) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitY3 t_60 t_61
private theorem c_62 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-442368) (933888) (16384) (16384) t_62 = true := combine_splitY3 (by decide) c_60 c_61
private def t_63 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨1,-11⟩ ⟨116,0⟩ 4) (.leaf ⟨1,0⟩ ⟨2,-3⟩ ⟨128,16⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨64,0⟩ 5)) (.splitX3 (.leaf ⟨1,0⟩ ⟨3,-8⟩ ⟨132,8⟩ 4) (.leaf ⟨1,0⟩ ⟨8,-12⟩ ⟨160,44⟩ 3)))
private theorem c_63 : checkTwoVarTree true (-1015808) (147456) (32768) (16384) (-409600) (925696) (16384) (8192) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨7,-12⟩ ⟨136,16⟩ 5) (.leaf ⟨1,0⟩ ⟨5,-21⟩ ⟨134,8⟩ 4)) (.splitX3 (.leaf ⟨1,0⟩ ⟨5,-8⟩ ⟨132,4⟩ 5) (.leaf ⟨1,0⟩ ⟨4,-12⟩ ⟨128,0⟩ 4)))
private theorem c_64 : checkTwoVarTree true (-1015808) (180224) (32768) (16384) (-409600) (925696) (16384) (8192) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitY2 t_63 t_64
private theorem c_65 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-409600) (925696) (16384) (8192) t_65 = true := combine_splitY2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨0,-1⟩ ⟨13,-38⟩ ⟨218,-34⟩ 2) (.leaf ⟨1,0⟩ ⟨11,-12⟩ ⟨162,52⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨122,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨116,0⟩ 4)))
private theorem c_66 : checkTwoVarTree true (-1015808) (147456) (32768) (16384) (-409600) (942080) (16384) (8192) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨5,-7⟩ ⟨130,4⟩ 3) (.leaf ⟨1,0⟩ ⟨3,-6⟩ ⟨130,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨10,-11⟩ ⟨156,40⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨164,42⟩ 3)))
private theorem c_67 : checkTwoVarTree true (-1015808) (180224) (32768) (16384) (-409600) (942080) (16384) (8192) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY2 t_66 t_67
private theorem c_68 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-409600) (942080) (16384) (8192) t_68 = true := combine_splitY2 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitY3 t_65 t_68
private theorem c_69 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-409600) (933888) (16384) (16384) t_69 = true := combine_splitY3 (by decide) c_65 c_68
private def t_70 : TwoVarTree := .splitX3 t_62 t_69
private theorem c_70 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-425984) (933888) (32768) (16384) t_70 = true := combine_splitX3 (by decide) c_62 c_69
private def t_71 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨6,-7⟩ ⟨166,32⟩ 3)) .skip)) .skip))
private theorem c_71 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (-425984) (933888) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitX2 t_70 t_71
private theorem c_72 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (-425984) (933888) (32768) (16384) t_72 = true := combine_splitX2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨8,-21⟩ ⟨126,2⟩ 5) (.leaf ⟨1,0⟩ ⟨8,-23⟩ ⟨132,2⟩ 4)) (.splitX3 (.leaf ⟨1,0⟩ ⟨6,-12⟩ ⟨126,0⟩ 4) (.leaf ⟨1,0⟩ ⟨5,-12⟩ ⟨130,0⟩ 4))) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨14,-18⟩ ⟨134,10⟩ 4) (.leaf ⟨1,0⟩ ⟨11,-23⟩ ⟨128,0⟩ 4)) (.splitX3 (.leaf ⟨1,0⟩ ⟨9,-11⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨4,-12⟩ ⟨136,0⟩ 4))))
private theorem c_73 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-442368) (925696) (16384) (8192) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨12,-12⟩ ⟨192,40⟩ 3) (.leaf ⟨1,0⟩ ⟨5,-12⟩ ⟨124,0⟩ 4)) (.splitX3 (.leaf ⟨1,0⟩ ⟨5,-7⟩ ⟨192,16⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨138,0⟩ 4))) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨15,-22⟩ ⟨186,20⟩ 3) (.leaf ⟨1,0⟩ ⟨5,-13⟩ ⟨130,0⟩ 4)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨156,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨148,2⟩ 4))))
private theorem c_74 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-442368) (942080) (16384) (8192) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitY3 t_73 t_74
private theorem c_75 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-442368) (933888) (16384) (16384) t_75 = true := combine_splitY3 (by decide) c_73 c_74
private def t_76 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨12,-24⟩ ⟨152,8⟩ 5) (.leaf ⟨0,0⟩ ⟨20,-63⟩ ⟨128,10⟩ 5)) (.splitX3 (.leaf ⟨1,0⟩ ⟨8,-10⟩ ⟨146,8⟩ 4) (.leaf ⟨1,0⟩ ⟨5,-9⟩ ⟨128,0⟩ 4))) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨11,-23⟩ ⟨132,0⟩ 4) (.leaf ⟨1,0⟩ ⟨11,-22⟩ ⟨136,0⟩ 5)) (.splitX3 (.leaf ⟨1,0⟩ ⟨10,-13⟩ ⟨144,2⟩ 4) (.leaf ⟨1,0⟩ ⟨8,-11⟩ ⟨138,2⟩ 4))))
private theorem c_76 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-409600) (925696) (16384) (8192) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨7,-10⟩ ⟨144,8⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨130,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨7,-11⟩ ⟨130,4⟩ 4)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨136,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)))
private theorem c_77 : checkTwoVarTree true (-1015808) (212992) (32768) (16384) (-409600) (942080) (16384) (8192) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨8,-17⟩ ⟨148,0⟩ 5) (.leaf ⟨1,0⟩ ⟨7,-11⟩ ⟨132,0⟩ 4)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨146,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨136,0⟩ 4)))
private theorem c_78 : checkTwoVarTree true (-1015808) (245760) (32768) (16384) (-409600) (942080) (16384) (8192) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitY2 t_77 t_78
private theorem c_79 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-409600) (942080) (16384) (8192) t_79 = true := combine_splitY2 (by decide) c_77 c_78
private def t_80 : TwoVarTree := .splitY3 t_76 t_79
private theorem c_80 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-409600) (933888) (16384) (16384) t_80 = true := combine_splitY3 (by decide) c_76 c_79
private def t_81 : TwoVarTree := .splitX3 t_75 t_80
private theorem c_81 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-425984) (933888) (32768) (16384) t_81 = true := combine_splitX3 (by decide) c_75 c_80
private def t_82 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 4) .skip)) .skip) (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨6,-8⟩ ⟨148,0⟩ 3) (.leaf ⟨1,0⟩ ⟨7,-6⟩ ⟨172,36⟩ 3)) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨150,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨140,0⟩ 3)) .skip)) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) .skip))))
private theorem c_82 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (-425984) (933888) (32768) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitX2 t_81 t_82
private theorem c_83 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (-425984) (933888) (32768) (16384) t_83 = true := combine_splitX2 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitY2 t_72 t_83
private theorem c_84 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-425984) (933888) (32768) (16384) t_84 = true := combine_splitY2 (by decide) c_72 c_83
private def t_85 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) .skip) (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨1,0⟩ ⟨3,-4⟩ ⟨120,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨4,-7⟩ ⟨172,20⟩ 4)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨134,0⟩ 3) (.leaf ⟨1,0⟩ ⟨12,-12⟩ ⟨178,48⟩ 3)) (.leaf ⟨1,0⟩ ⟨7,-7⟩ ⟨190,36⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨150,-16⟩ 6))) .skip)
private theorem c_85 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (-425984) (966656) (32768) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) .skip) (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨148,4⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨7,-7⟩ ⟨188,28⟩ 3)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨9,-12⟩ ⟨162,0⟩ 3) (.leaf ⟨1,0⟩ ⟨9,-13⟩ ⟨146,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨160,0⟩ 5))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨170,-16⟩ 6))) .skip)
private theorem c_86 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (-425984) (966656) (32768) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitY2 t_85 t_86
private theorem c_87 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-425984) (966656) (32768) (16384) t_87 = true := combine_splitY2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := .splitY3 t_84 t_87
private theorem c_88 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-425984) (950272) (32768) (32768) t_88 = true := combine_splitY3 (by decide) c_84 c_87
private def t_89 : TwoVarTree := .splitX3 t_57 t_88
private theorem c_89 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-458752) (950272) (65536) (32768) t_89 = true := combine_splitX3 (by decide) c_57 c_88
private def t_90 : TwoVarTree := .skip
private theorem c_90 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (-458752) (950272) (65536) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitX2 t_89 t_90
private theorem c_91 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (-458752) (950272) (65536) (32768) t_91 = true := combine_splitX2 (by decide) c_89 c_90
private def t_92 : TwoVarTree := .splitY2 t_38 t_91
private theorem c_92 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-458752) (950272) (65536) (32768) t_92 = true := combine_splitY2 (by decide) c_38 c_91
private def t_93 : TwoVarTree := .skip
private theorem c_93 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-458752) (1015808) (65536) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitY3 t_92 t_93
private theorem c_94 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-458752) (983040) (65536) (65536) t_94 = true := combine_splitY3 (by decide) c_92 c_93

def s3_tree_10 : TwoVarTree := t_94
theorem s3_cert_10 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-458752) (983040) (65536) (65536) s3_tree_10 = true := c_94

end DualSmale
