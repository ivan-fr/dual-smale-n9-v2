import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 4)) .skip))
private theorem c_0 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (32768) (-1032192) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 4)) (.splitX3 (.leafQ3 4) (.splitY3 .skip (.leafQ3 4))))
private theorem c_1 : checkTwoVarTree false (-983040) (32768) (65536) (32768) (32768) (-999424) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 4) (.splitY3 (.leafQ3 4) (.leaf ⟨1,-1⟩ ⟨1,0⟩ ⟨162,-16⟩ 4))) (.splitX3 (.splitY3 .skip (.leafQ3 4)) (.splitY3 .skip (.leaf ⟨1,-1⟩ ⟨1,0⟩ ⟨178,-36⟩ 6))))
private theorem c_2 : checkTwoVarTree false (-983040) (98304) (65536) (32768) (32768) (-999424) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY2 t_1 t_2
private theorem c_3 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (32768) (-999424) (32768) (16384) t_3 = true := combine_splitY2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitY3 t_0 t_3
private theorem c_4 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (32768) (-1015808) (32768) (32768) t_4 = true := combine_splitY3 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 4) (.splitY3 (.leaf ⟨1,-1⟩ ⟨1,1⟩ ⟨182,20⟩ 5) (.leaf ⟨3,-3⟩ ⟨1,0⟩ ⟨218,90⟩ 3))) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,-1⟩ ⟨1,0⟩ ⟨218,46⟩ 3) (.leaf ⟨1,-3⟩ ⟨1,0⟩ ⟨212,52⟩ 7)) (.splitY3 (.leaf ⟨1,0⟩ ⟨1,0⟩ ⟨176,-32⟩ 4) (.leaf ⟨1,0⟩ ⟨1,0⟩ ⟨162,-16⟩ 5))) .skip))
private theorem c_5 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (98304) (-1032192) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,-3⟩ ⟨1,0⟩ ⟨206,30⟩ 5) (.leaf ⟨3,-7⟩ ⟨1,0⟩ ⟨204,36⟩ 7)) (.splitY3 (.leaf ⟨3,-5⟩ ⟨1,0⟩ ⟨212,82⟩ 4) (.leaf ⟨1,-1⟩ ⟨1,0⟩ ⟨160,-16⟩ 4))) (.splitX3 (.splitY3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,-3⟩ ⟨1,1⟩ ⟨140,16⟩ 6) .skip))) .skip))
private theorem c_6 : checkTwoVarTree false (-983040) (32768) (65536) (32768) (98304) (-999424) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨1,0⟩ ⟨168,-16⟩ 5) (.leaf ⟨1,-1⟩ ⟨1,0⟩ ⟨152,-16⟩ 5)) (.splitY3 (.leaf ⟨1,0⟩ ⟨1,0⟩ ⟨152,-10⟩ 5) (.leaf ⟨1,-1⟩ ⟨1,0⟩ ⟨156,8⟩ 5))) (.splitX3 (.splitY3 .skip (.splitY2 (.leaf ⟨1,-1⟩ ⟨1,0⟩ ⟨204,0⟩ 4) (.leaf ⟨1,-1⟩ ⟨1,0⟩ ⟨170,-16⟩ 4))) (.splitY3 .skip (.leaf ⟨1,-3⟩ ⟨1,0⟩ ⟨186,4⟩ 7))))
private theorem c_7 : checkTwoVarTree false (-983040) (98304) (65536) (32768) (98304) (-999424) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY2 t_6 t_7
private theorem c_8 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (98304) (-999424) (32768) (16384) t_8 = true := combine_splitY2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitY3 t_5 t_8
private theorem c_9 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (98304) (-1015808) (32768) (32768) t_9 = true := combine_splitY3 (by decide) c_5 c_8
private def t_10 : TwoVarTree := .splitX3 t_4 t_9
private theorem c_10 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (65536) (-1015808) (65536) (32768) t_10 = true := combine_splitX3 (by decide) c_4 c_9
private def t_11 : TwoVarTree := .skip
private theorem c_11 : checkTwoVarTree false (-851968) (65536) (65536) (65536) (65536) (-1015808) (65536) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX2 t_10 t_11
private theorem c_12 : checkTwoVarTree false (-917504) (65536) (131072) (65536) (65536) (-1015808) (65536) (32768) t_12 = true := combine_splitX2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 4) (.splitY3 (.leaf ⟨1,0⟩ ⟨1,0⟩ ⟨168,-32⟩ 4) (.leaf ⟨1,-1⟩ ⟨1,0⟩ ⟨168,-16⟩ 4))) .skip) (.splitX2 (.splitX3 (.leafQ3 6) (.splitY3 (.leaf ⟨1,-1⟩ ⟨1,0⟩ ⟨170,0⟩ 5) (.leaf ⟨1,-1⟩ ⟨1,0⟩ ⟨158,6⟩ 6))) (.splitX3 (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨1,0⟩ ⟨180,0⟩ 5)) (.splitY3 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4))))))
private theorem c_13 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (32768) (-1032192) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨106,-50⟩ ⟨-1,0⟩ ⟨0,4⟩ 4) (.splitY3 (.leaf ⟨1,-1⟩ ⟨1,0⟩ ⟨154,-16⟩ 5) (.leaf ⟨1,-1⟩ ⟨1,0⟩ ⟨152,0⟩ 5))) (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨1,0⟩ ⟨188,-16⟩ 5) (.leaf ⟨1,-2⟩ ⟨1,0⟩ ⟨186,-2⟩ 5)) (.splitY3 (.splitY2 .skip (.leaf ⟨1,-1⟩ ⟨1,0⟩ ⟨176,-16⟩ 5)) (.splitY2 (.leaf ⟨1,-1⟩ ⟨1,0⟩ ⟨162,-32⟩ 6) (.leaf ⟨1,-1⟩ ⟨1,0⟩ ⟨162,-16⟩ 7)))))
private theorem c_14 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (32768) (-999424) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,-2⟩ ⟨1,0⟩ ⟨148,0⟩ 5) (.leaf ⟨1,-2⟩ ⟨1,0⟩ ⟨136,2⟩ 5)) (.splitY3 (.leaf ⟨1,-3⟩ ⟨1,0⟩ ⟨150,10⟩ 6) (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2))) (.splitX3 (.leaf ⟨144,-48⟩ ⟨-1,0⟩ ⟨-2,3⟩ 3) (.leaf ⟨144,-38⟩ ⟨-1,0⟩ ⟨-2,4⟩ 3)))
private theorem c_15 : checkTwoVarTree false (-983040) (229376) (65536) (32768) (32768) (-999424) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY2 t_14 t_15
private theorem c_16 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (32768) (-999424) (32768) (16384) t_16 = true := combine_splitY2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitY3 t_13 t_16
private theorem c_17 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (32768) (-1015808) (32768) (32768) t_17 = true := combine_splitY3 (by decide) c_13 c_16
private def t_18 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,-1⟩ ⟨1,0⟩ ⟨216,52⟩ 3) (.leaf ⟨1,-3⟩ ⟨1,0⟩ ⟨202,52⟩ 6)) (.splitY3 (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨156,-16⟩ 4) (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨144,-4⟩ 6))) .skip)
private theorem c_18 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (98304) (-1032192) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY3 (.leaf ⟨1,-3⟩ ⟨1,0⟩ ⟨202,58⟩ 4) (.splitY2 (.leaf ⟨1,-3⟩ ⟨1,0⟩ ⟨184,54⟩ 6) (.leaf ⟨1,-1⟩ ⟨1,0⟩ ⟨156,42⟩ 4)))
private theorem c_19 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (81920) (-1032192) (16384) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY3 (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨138,0⟩ 6) (.splitY2 (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨134,8⟩ 5) (.splitX2 (.splitX3 (.leaf ⟨0,-2⟩ ⟨1,0⟩ ⟨114,4⟩ 3) (.leaf ⟨0,-2⟩ ⟨1,0⟩ ⟨118,6⟩ 3)) (.splitX3 (.leaf ⟨0,-2⟩ ⟨1,0⟩ ⟨118,0⟩ 3) (.leaf ⟨0,-2⟩ ⟨1,0⟩ ⟨136,18⟩ 3)))))
private theorem c_20 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (114688) (-1032192) (16384) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX3 t_19 t_20
private theorem c_21 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (98304) (-1032192) (32768) (16384) t_21 = true := combine_splitX3 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .skip
private theorem c_22 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (98304) (-1032192) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX2 t_21 t_22
private theorem c_23 : checkTwoVarTree false (-983040) (229376) (65536) (32768) (98304) (-1032192) (32768) (16384) t_23 = true := combine_splitX2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitY2 t_18 t_23
private theorem c_24 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (98304) (-1032192) (32768) (16384) t_24 = true := combine_splitY2 (by decide) c_18 c_23
private def t_25 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,-1⟩ ⟨1,0⟩ ⟨172,24⟩ 5) (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitY2 (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨124,-16⟩ 5) (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨126,-2⟩ 5)) (.splitY2 (.leaf ⟨1,-1⟩ ⟨1,0⟩ ⟨140,8⟩ 5) (.splitX2 (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨104,-8⟩ 6) (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨122,0⟩ 5)))))
private theorem c_25 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (98304) (-999424) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,-1⟩ ⟨1,0⟩ ⟨188,16⟩ 7) (.leaf ⟨1,-1⟩ ⟨1,0⟩ ⟨184,36⟩ 7)) (.splitY3 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5) (.leaf ⟨144,-48⟩ ⟨-1,0⟩ ⟨-3,5⟩ 3))))
private theorem c_26 : checkTwoVarTree false (-950272) (163840) (32768) (32768) (98304) (-999424) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX2 t_25 t_26
private theorem c_27 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (98304) (-999424) (32768) (16384) t_27 = true := combine_splitX2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,-1⟩ ⟨1,0⟩ ⟨140,24⟩ 7) (.leaf ⟨1,-1⟩ ⟨1,0⟩ ⟨140,42⟩ 7)) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨110,0⟩ 5) (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨120,0⟩ 7)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨64,0⟩ 5) (.leaf ⟨0,-2⟩ ⟨1,0⟩ ⟨124,16⟩ 6))) (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)))
private theorem c_28 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (98304) (-999424) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 6) (.splitX2 (.leaf ⟨0,-2⟩ ⟨1,0⟩ ⟨118,2⟩ 6) .skip)) (.leaf ⟨142,14⟩ ⟨-1,0⟩ ⟨-4,6⟩ 3)) (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨130,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨114,0⟩ 4)) .skip) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨108,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨144,36⟩ 3)) .skip)) (.leaf ⟨144,14⟩ ⟨-1,0⟩ ⟨-3,5⟩ 3)))
private theorem c_29 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (98304) (-999424) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX2 t_28 t_29
private theorem c_30 : checkTwoVarTree false (-983040) (229376) (65536) (32768) (98304) (-999424) (32768) (16384) t_30 = true := combine_splitX2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitY2 t_27 t_30
private theorem c_31 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (98304) (-999424) (32768) (16384) t_31 = true := combine_splitY2 (by decide) c_27 c_30
private def t_32 : TwoVarTree := .splitY3 t_24 t_31
private theorem c_32 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (98304) (-1015808) (32768) (32768) t_32 = true := combine_splitY3 (by decide) c_24 c_31
private def t_33 : TwoVarTree := .splitX3 t_17 t_32
private theorem c_33 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (65536) (-1015808) (65536) (32768) t_33 = true := combine_splitX3 (by decide) c_17 c_32
private def t_34 : TwoVarTree := .skip
private theorem c_34 : checkTwoVarTree false (-851968) (196608) (65536) (65536) (65536) (-1015808) (65536) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX2 t_33 t_34
private theorem c_35 : checkTwoVarTree false (-917504) (196608) (131072) (65536) (65536) (-1015808) (65536) (32768) t_35 = true := combine_splitX2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitY2 t_12 t_35
private theorem c_36 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (65536) (-1015808) (65536) (32768) t_36 = true := combine_splitY2 (by decide) c_12 c_35
private def t_37 : TwoVarTree := (.splitY2 (.leaf ⟨140,36⟩ ⟨0,-1⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 4))
private theorem c_37 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (32768) (-950272) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,-1⟩ ⟨0,0⟩ 4) (.leaf ⟨144,2⟩ ⟨0,-1⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 3) (.splitY3 (.splitY2 (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨154,-16⟩ 5) (.leaf ⟨0,-1⟩ ⟨1,0⟩ ⟨148,-8⟩ 6)) (.leaf ⟨140,-12⟩ ⟨-1,0⟩ ⟨-4,8⟩ 2))))) (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 3))
private theorem c_38 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (98304) (-950272) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX3 t_37 t_38
private theorem c_39 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (65536) (-950272) (65536) (32768) t_39 = true := combine_splitX3 (by decide) c_37 c_38
private def t_40 : TwoVarTree := (.splitX3 (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY3 .skip (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-1,7⟩ 4)))
private theorem c_40 : checkTwoVarTree false (-851968) (65536) (65536) (65536) (65536) (-950272) (65536) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitX2 t_39 t_40
private theorem c_41 : checkTwoVarTree false (-917504) (65536) (131072) (65536) (65536) (-950272) (65536) (32768) t_41 = true := combine_splitX2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := (.splitX3 (.leaf ⟨146,14⟩ ⟨-1,0⟩ ⟨-2,3⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨144,-56⟩ ⟨-1,0⟩ ⟨0,8⟩ 2) (.leaf ⟨152,-8⟩ ⟨-1,0⟩ ⟨-4,4⟩ 5)) (.leaf ⟨160,8⟩ ⟨-1,0⟩ ⟨-3,4⟩ 3)))
private theorem c_42 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (65536) (-950272) (65536) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,13⟩ 2) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip)))
private theorem c_43 : checkTwoVarTree false (-851968) (196608) (65536) (65536) (65536) (-950272) (65536) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX2 t_42 t_43
private theorem c_44 : checkTwoVarTree false (-917504) (196608) (131072) (65536) (65536) (-950272) (65536) (32768) t_44 = true := combine_splitX2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitY2 t_41 t_44
private theorem c_45 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (65536) (-950272) (65536) (32768) t_45 = true := combine_splitY2 (by decide) c_41 c_44
private def t_46 : TwoVarTree := .splitY3 t_36 t_45
private theorem c_46 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (65536) (-983040) (65536) (65536) t_46 = true := combine_splitY3 (by decide) c_36 c_45

def s2_tree_5 : TwoVarTree := t_46
theorem s2_cert_5 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (65536) (-983040) (65536) (65536) s2_tree_5 = true := c_46

end DualSmale
