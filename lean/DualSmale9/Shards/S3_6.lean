import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.leaf ⟨134,16⟩ ⟨-1,1⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)))
private theorem c_0 : checkTwoVarTree true (-917504) (65536) (131072) (65536) (-458752) (819200) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨54,-22⟩ ⟨0,1⟩ ⟨-1,0⟩ 3) (.leaf ⟨76,-19⟩ ⟨0,1⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitY3 (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨65,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 2))))
private theorem c_1 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-458752) (819200) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.splitX2 (.leaf ⟨62,1⟩ ⟨0,1⟩ ⟨-1,-1⟩ 3) .skip))) (.leaf ⟨144,4⟩ ⟨0,1⟩ ⟨-2,-2⟩ 2))
private theorem c_2 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (-458752) (819200) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (-458752) (819200) (65536) (32768) t_3 = true := combine_splitX2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitY2 t_0 t_3
private theorem c_4 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-458752) (819200) (65536) (32768) t_4 = true := combine_splitY2 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨110,8⟩ ⟨-1,1⟩ ⟨0,0⟩ 4) (.leaf ⟨104,12⟩ ⟨-1,1⟩ ⟨-1,-1⟩ 4)) (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨56,-20⟩ ⟨0,1⟩ ⟨-1,0⟩ 3) (.splitX2 (.leaf ⟨60,-16⟩ ⟨0,1⟩ ⟨0,0⟩ 4) (.leaf ⟨64,-16⟩ ⟨0,1⟩ ⟨0,0⟩ 4))) (.leaf ⟨104,12⟩ ⟨-1,1⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitY3 (.leaf ⟨112,32⟩ ⟨-1,1⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨118,24⟩ ⟨-1,1⟩ ⟨0,0⟩ 3))))
private theorem c_5 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-491520) (868352) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨102,8⟩ ⟨-1,1⟩ ⟨0,0⟩ 4) (.leaf ⟨1,-1⟩ ⟨11,-21⟩ ⟨218,-18⟩ 3)) (.leaf ⟨104,10⟩ ⟨-1,1⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨110,12⟩ ⟨-1,1⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.leaf ⟨110,16⟩ ⟨-1,1⟩ ⟨0,0⟩ 3)))) (.splitX2 (.splitX3 (.leaf ⟨1,-1⟩ ⟨9,-20⟩ ⟨218,-34⟩ 3) (.leaf ⟨96,20⟩ ⟨-1,1⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨104,20⟩ ⟨-1,1⟩ ⟨0,0⟩ 4))))
private theorem c_6 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (-507904) (892928) (16384) (8192) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨6,-7⟩ ⟨148,68⟩ 3) (.leaf ⟨0,-1⟩ ⟨9,-39⟩ ⟨218,-22⟩ 2)) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨5,-5⟩ ⟨144,54⟩ 4) (.leaf ⟨0,-1⟩ ⟨11,-39⟩ ⟨218,-28⟩ 2)) .skip))
private theorem c_7 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (-507904) (909312) (16384) (8192) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (-507904) (901120) (16384) (16384) t_8 = true := combine_splitY3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitY3 (.leaf ⟨112,8⟩ ⟨-1,1⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,-1⟩ ⟨-1,-5⟩ ⟨196,-64⟩ 4) (.leaf ⟨128,0⟩ ⟨-1,1⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.leaf ⟨112,34⟩ ⟨-1,1⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨1,-1⟩ ⟨10,-21⟩ ⟨218,-18⟩ 6) (.splitX3 .skip (.leaf ⟨0,-1⟩ ⟨5,-24⟩ ⟨218,-72⟩ 3)))))
private theorem c_9 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (-475136) (901120) (16384) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX3 t_8 t_9
private theorem c_10 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (-491520) (901120) (32768) (16384) t_10 = true := combine_splitX3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .skip
private theorem c_11 : checkTwoVarTree true (-950272) (32768) (32768) (32768) (-491520) (901120) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (-491520) (901120) (32768) (16384) t_12 = true := combine_splitX2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨60,-22⟩ ⟨0,1⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨6,-7⟩ ⟨124,32⟩ 4)) (.leaf ⟨1,-1⟩ ⟨4,-15⟩ ⟨214,-60⟩ 5)) (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨5,-8⟩ ⟨128,24⟩ 4) .skip) (.splitY3 (.splitY2 (.leaf ⟨102,18⟩ ⟨-1,1⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨4,-11⟩ ⟨114,8⟩ 5)) (.leaf ⟨1,0⟩ ⟨3,-3⟩ ⟨142,54⟩ 3))))
private theorem c_13 : checkTwoVarTree true (-1015808) (81920) (32768) (16384) (-507904) (892928) (16384) (8192) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨18,-63⟩ ⟨136,14⟩ 4) (.leaf ⟨1,0⟩ ⟨11,-7⟩ ⟨146,56⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨14,-63⟩ ⟨132,0⟩ 3) (.leaf ⟨1,0⟩ ⟨10,-7⟩ ⟨134,44⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨7,-65⟩ ⟨138,-16⟩ 4) (.leaf ⟨1,0⟩ ⟨7,-5⟩ ⟨132,40⟩ 4)))
private theorem c_14 : checkTwoVarTree true (-1032192) (114688) (16384) (16384) (-507904) (892928) (16384) (8192) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨12,-8⟩ ⟨152,48⟩ 7) (.splitY3 (.leaf ⟨1,0⟩ ⟨6,-5⟩ ⟨136,38⟩ 3) (.leaf ⟨1,0⟩ ⟨5,-9⟩ ⟨118,8⟩ 5)))
private theorem c_15 : checkTwoVarTree true (-999424) (114688) (16384) (16384) (-507904) (892928) (16384) (8192) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (-1015808) (114688) (32768) (16384) (-507904) (892928) (16384) (8192) t_16 = true := combine_splitX2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitY2 t_13 t_16
private theorem c_17 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-507904) (892928) (16384) (8192) t_17 = true := combine_splitY2 (by decide) c_13 c_16
private def t_18 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨5,-10⟩ ⟨126,20⟩ 4) (.leaf ⟨0,0⟩ ⟨4,-41⟩ ⟨108,-12⟩ 4)) (.leaf ⟨1,0⟩ ⟨3,-3⟩ ⟨124,16⟩ 4)) (.leaf ⟨0,-1⟩ ⟨13,-38⟩ ⟨218,-40⟩ 2)) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨7,-8⟩ ⟨140,26⟩ 6) (.splitY3 (.leaf ⟨1,0⟩ ⟨7,-6⟩ ⟨130,32⟩ 3) (.leaf ⟨1,0⟩ ⟨7,-8⟩ ⟨136,32⟩ 3))) .skip))
private theorem c_18 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-507904) (909312) (16384) (8192) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-507904) (901120) (16384) (16384) t_19 = true := combine_splitY3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.leaf ⟨40,-16⟩ ⟨0,1⟩ ⟨-1,-1⟩ 6)
private theorem c_20 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-475136) (892928) (16384) (8192) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨-1,-64⟩ ⟨136,-8⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-16⟩ ⟨36,-6⟩ 4)) (.leaf ⟨0,-1⟩ ⟨10,-39⟩ ⟨218,-50⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨114,36⟩ 6)) (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨86,4⟩ 5) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨98,8⟩ 4)) .skip) (.leaf ⟨0,-1⟩ ⟨8,-38⟩ ⟨218,-10⟩ 2)))
private theorem c_21 : checkTwoVarTree true (-1015808) (81920) (32768) (16384) (-475136) (909312) (16384) (8192) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨2,-3⟩ ⟨106,16⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨124,32⟩ 3)) (.splitY3 (.leaf ⟨0,0⟩ ⟨0,-63⟩ ⟨128,-24⟩ 6) (.splitY2 (.leaf ⟨0,0⟩ ⟨9,-64⟩ ⟨144,-12⟩ 4) (.leaf ⟨0,0⟩ ⟨0,-8⟩ ⟨17,-4⟩ 4)))) (.leaf ⟨0,-1⟩ ⟨11,-31⟩ ⟨218,-40⟩ 3))
private theorem c_22 : checkTwoVarTree true (-1015808) (114688) (32768) (16384) (-475136) (909312) (16384) (8192) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-475136) (909312) (16384) (8192) t_23 = true := combine_splitY2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitY3 t_20 t_23
private theorem c_24 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-475136) (901120) (16384) (16384) t_24 = true := combine_splitY3 (by decide) c_20 c_23
private def t_25 : TwoVarTree := .splitX3 t_19 t_24
private theorem c_25 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-491520) (901120) (32768) (16384) t_25 = true := combine_splitX3 (by decide) c_19 c_24
private def t_26 : TwoVarTree := .skip
private theorem c_26 : checkTwoVarTree true (-950272) (98304) (32768) (32768) (-491520) (901120) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX2 t_25 t_26
private theorem c_27 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (-491520) (901120) (32768) (16384) t_27 = true := combine_splitX2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitY2 t_12 t_27
private theorem c_28 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-491520) (901120) (32768) (16384) t_28 = true := combine_splitY2 (by decide) c_12 c_27
private def t_29 : TwoVarTree := .splitY3 t_5 t_28
private theorem c_29 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-491520) (884736) (32768) (32768) t_29 = true := combine_splitY3 (by decide) c_5 c_28
private def t_30 : TwoVarTree := (.leaf ⟨104,8⟩ ⟨-1,1⟩ ⟨-1,-1⟩ 3)
private theorem c_30 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-425984) (868352) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitX2 (.leaf ⟨112,30⟩ ⟨-1,1⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨110,16⟩ ⟨-1,1⟩ ⟨-2,-2⟩ 4) (.leaf ⟨92,-36⟩ ⟨0,1⟩ ⟨-2,0⟩ 2)))
private theorem c_31 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (-425984) (901120) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨104,20⟩ ⟨-1,1⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨102,12⟩ ⟨-1,1⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨0,-1⟩ ⟨8,-43⟩ ⟨218,-54⟩ 6) (.leaf ⟨0,-1⟩ ⟨5,-35⟩ ⟨218,-48⟩ 4)))) (.leaf ⟨108,12⟩ ⟨-1,1⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitY3 (.leaf ⟨120,24⟩ ⟨-1,1⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨120,36⟩ ⟨-1,1⟩ ⟨0,0⟩ 3)))
private theorem c_32 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (-425984) (901120) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-425984) (901120) (32768) (16384) t_33 = true := combine_splitY2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitY3 t_30 t_33
private theorem c_34 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-425984) (884736) (32768) (32768) t_34 = true := combine_splitY3 (by decide) c_30 c_33
private def t_35 : TwoVarTree := .splitX3 t_29 t_34
private theorem c_35 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-458752) (884736) (65536) (32768) t_35 = true := combine_splitX3 (by decide) c_29 c_34
private def t_36 : TwoVarTree := .skip
private theorem c_36 : checkTwoVarTree true (-851968) (65536) (65536) (65536) (-458752) (884736) (65536) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX2 t_35 t_36
private theorem c_37 : checkTwoVarTree true (-917504) (65536) (131072) (65536) (-458752) (884736) (65536) (32768) t_37 = true := combine_splitX2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitY3 (.leaf ⟨60,-20⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨108,0⟩ ⟨-1,2⟩ ⟨-1,-1⟩ 4) (.splitX3 (.splitY2 (.leaf ⟨60,-12⟩ ⟨0,1⟩ ⟨0,0⟩ 4) (.leaf ⟨56,-18⟩ ⟨0,1⟩ ⟨0,0⟩ 8)) (.leaf ⟨62,-14⟩ ⟨0,1⟩ ⟨0,0⟩ 3))))
private theorem c_38 : checkTwoVarTree true (-1015808) (147456) (32768) (16384) (-507904) (868352) (16384) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨128,-8⟩ ⟨-1,2⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨48,-20⟩ ⟨58,79⟩ 4) (.leaf ⟨0,0⟩ ⟨33,-60⟩ ⟨120,28⟩ 4))) (.splitY3 (.leaf ⟨56,-22⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨7,-19⟩ ⟨52,0⟩ 3) (.leaf ⟨1,0⟩ ⟨8,-7⟩ ⟨120,20⟩ 3)) (.leaf ⟨112,4⟩ ⟨-1,2⟩ ⟨-1,-1⟩ 3))))
private theorem c_39 : checkTwoVarTree true (-1015808) (180224) (32768) (16384) (-507904) (868352) (16384) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-507904) (868352) (16384) (16384) t_40 = true := combine_splitY2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.leaf ⟨60,-16⟩ ⟨0,1⟩ ⟨0,0⟩ 3)
private theorem c_41 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-475136) (868352) (16384) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-491520) (868352) (32768) (16384) t_42 = true := combine_splitX3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨116,-42⟩ ⟨1,2⟩ ⟨-4,0⟩ 3) (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨11,-8⟩ ⟨154,32⟩ 5)) .skip))) (.splitY2 (.leaf ⟨102,24⟩ ⟨-1,1⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨116,-50⟩ ⟨1,2⟩ ⟨-4,0⟩ 2) (.splitX2 (.leaf ⟨64,-12⟩ ⟨0,1⟩ ⟨0,0⟩ 3) .skip))))
private theorem c_43 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (-491520) (868352) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX2 t_42 t_43
private theorem c_44 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (-491520) (868352) (32768) (16384) t_44 = true := combine_splitX2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨128,0⟩ ⟨-1,2⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨96,4⟩ ⟨63,167⟩ 3) (.leaf ⟨0,0⟩ ⟨96,-14⟩ ⟨74,153⟩ 3))) (.splitY3 (.leaf ⟨124,0⟩ ⟨-1,2⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨1,0⟩ ⟨15,-14⟩ ⟨122,16⟩ 6) (.leaf ⟨0,0⟩ ⟨29,-54⟩ ⟨144,24⟩ 7))))
private theorem c_45 : checkTwoVarTree true (-1015808) (212992) (32768) (16384) (-507904) (868352) (16384) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨67,128⟩ 6) (.splitX3 (.leaf ⟨0,0⟩ ⟨96,24⟩ ⟨27,175⟩ 3) (.leaf ⟨0,0⟩ ⟨33,-64⟩ ⟨120,8⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨21,-22⟩ ⟨138,24⟩ 4) (.leaf ⟨0,0⟩ ⟨28,-59⟩ ⟨128,16⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨9,-18⟩ ⟨48,8⟩ 4) (.leaf ⟨0,0⟩ ⟨14,-61⟩ ⟨144,-16⟩ 4))))
private theorem c_46 : checkTwoVarTree true (-1015808) (245760) (32768) (16384) (-507904) (868352) (16384) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY2 t_45 t_46
private theorem c_47 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-507904) (868352) (16384) (16384) t_47 = true := combine_splitY2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitY2 (.leaf ⟨124,-4⟩ ⟨-1,2⟩ ⟨0,0⟩ 3) (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨49,-84⟩ ⟨128,16⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨34,-73⟩ ⟨128,4⟩ 2) (.leaf ⟨0,0⟩ ⟨96,-12⟩ ⟨68,133⟩ 3))) (.splitY3 (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨1,0⟩ ⟨16,-16⟩ ⟨132,16⟩ 5) (.leaf ⟨0,0⟩ ⟨16,-63⟩ ⟨128,-2⟩ 3)))))
private theorem c_48 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-475136) (868352) (16384) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX3 t_47 t_48
private theorem c_49 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-491520) (868352) (32768) (16384) t_49 = true := combine_splitX3 (by decide) c_47 c_48
private def t_50 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨13,-10⟩ ⟨136,24⟩ 4) (.leafQ3 7)) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨15,-15⟩ ⟨142,16⟩ 4) (.leaf ⟨1,0⟩ ⟨13,-16⟩ ⟨126,8⟩ 4)) (.leafQ3 2))) (.splitY2 (.splitX2 (.leafQ3 5) .skip) (.leafQ3 5)))
private theorem c_50 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (-507904) (868352) (16384) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨9,-12⟩ ⟨130,8⟩ 3)) (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)) (.leafQ3 4)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨17,-15⟩ ⟨164,32⟩ 4) (.leaf ⟨1,0⟩ ⟨15,-14⟩ ⟨144,24⟩ 4)) (.leafQ3 3)))
private theorem c_51 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (-475136) (860160) (16384) (8192) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨11,-10⟩ ⟨148,24⟩ 4) (.splitY3 (.leaf ⟨1,0⟩ ⟨6,-7⟩ ⟨110,0⟩ 4) (.leaf ⟨1,0⟩ ⟨8,-11⟩ ⟨120,0⟩ 3))) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨12,-12⟩ ⟨148,10⟩ 5) (.splitY3 (.leaf ⟨1,0⟩ ⟨11,-12⟩ ⟨126,0⟩ 3) (.leaf ⟨1,0⟩ ⟨9,-12⟩ ⟨130,0⟩ 3))) (.leafQ3 3)))
private theorem c_52 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (-475136) (876544) (16384) (8192) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY3 t_51 t_52
private theorem c_53 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (-475136) (868352) (16384) (16384) t_53 = true := combine_splitY3 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitX3 t_50 t_53
private theorem c_54 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (-491520) (868352) (32768) (16384) t_54 = true := combine_splitX3 (by decide) c_50 c_53
private def t_55 : TwoVarTree := .splitX2 t_49 t_54
private theorem c_55 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (-491520) (868352) (32768) (16384) t_55 = true := combine_splitX2 (by decide) c_49 c_54
private def t_56 : TwoVarTree := .splitY2 t_44 t_55
private theorem c_56 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-491520) (868352) (32768) (16384) t_56 = true := combine_splitY2 (by decide) c_44 c_55
private def t_57 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨12,-28⟩ ⟨128,8⟩ 4) (.leaf ⟨1,0⟩ ⟨13,-23⟩ ⟨160,32⟩ 3)) (.splitY3 (.leaf ⟨0,0⟩ ⟨11,-64⟩ ⟨132,-4⟩ 3) (.leaf ⟨1,0⟩ ⟨9,-17⟩ ⟨124,12⟩ 4))) (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨6,-20⟩ ⟨148,12⟩ 4) (.leaf ⟨1,0⟩ ⟨9,-12⟩ ⟨146,20⟩ 3)) (.splitY3 (.leaf ⟨1,0⟩ ⟨8,-8⟩ ⟨136,24⟩ 3) (.leaf ⟨1,0⟩ ⟨4,-3⟩ ⟨138,28⟩ 3))))
private theorem c_57 : checkTwoVarTree true (-1015808) (147456) (32768) (16384) (-507904) (892928) (16384) (8192) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨17,-13⟩ ⟨132,32⟩ 3) (.leaf ⟨1,0⟩ ⟨15,-14⟩ ⟨136,28⟩ 3)) (.leaf ⟨0,0⟩ ⟨14,-63⟩ ⟨128,0⟩ 5)) (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨16,-15⟩ ⟨176,42⟩ 3) (.leaf ⟨1,0⟩ ⟨12,-11⟩ ⟨168,32⟩ 3)) (.splitY3 (.leaf ⟨1,0⟩ ⟨11,-12⟩ ⟨144,20⟩ 3) (.leaf ⟨1,0⟩ ⟨11,-12⟩ ⟨144,16⟩ 3))))
private theorem c_58 : checkTwoVarTree true (-1015808) (180224) (32768) (16384) (-507904) (892928) (16384) (8192) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitY2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-507904) (892928) (16384) (8192) t_59 = true := combine_splitY2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨13,-15⟩ ⟨156,32⟩ 3) (.leaf ⟨1,0⟩ ⟨11,-10⟩ ⟨148,16⟩ 3)) (.splitY3 (.leaf ⟨1,0⟩ ⟨12,-13⟩ ⟨144,32⟩ 3) (.leaf ⟨1,0⟩ ⟨8,-6⟩ ⟨152,48⟩ 3))) (.splitX3 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨14,-9⟩ ⟨168,56⟩ 3) .skip)))
private theorem c_60 : checkTwoVarTree true (-1015808) (147456) (32768) (16384) (-507904) (909312) (16384) (8192) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨11,-21⟩ ⟨158,12⟩ 4) (.splitY3 (.leaf ⟨1,0⟩ ⟨10,-17⟩ ⟨136,12⟩ 4) (.leaf ⟨1,0⟩ ⟨10,-16⟩ ⟨134,8⟩ 4))) (.splitX3 (.leaf ⟨1,0⟩ ⟨9,-9⟩ ⟨170,22⟩ 3) (.splitY3 (.leaf ⟨1,0⟩ ⟨7,-11⟩ ⟨130,2⟩ 4) (.leaf ⟨1,0⟩ ⟨7,-6⟩ ⟨146,16⟩ 3))))
private theorem c_61 : checkTwoVarTree true (-1015808) (180224) (32768) (16384) (-507904) (909312) (16384) (8192) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitY2 t_60 t_61
private theorem c_62 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-507904) (909312) (16384) (8192) t_62 = true := combine_splitY2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .splitY3 t_59 t_62
private theorem c_63 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-507904) (901120) (16384) (16384) t_63 = true := combine_splitY3 (by decide) c_59 c_62
private def t_64 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨112,0⟩ ⟨-1,2⟩ ⟨-1,-1⟩ 4) (.leaf ⟨0,-1⟩ ⟨15,-34⟩ ⟨218,-42⟩ 4)) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨5,-32⟩ ⟨64,-12⟩ 3) (.leaf ⟨1,0⟩ ⟨12,-13⟩ ⟨124,16⟩ 4)) (.leaf ⟨0,0⟩ ⟨25,-59⟩ ⟨120,8⟩ 7)) (.splitX3 (.leaf ⟨1,0⟩ ⟨8,-6⟩ ⟨138,32⟩ 5) (.splitY3 (.leaf ⟨0,0⟩ ⟨16,-53⟩ ⟨136,-4⟩ 4) (.leaf ⟨1,0⟩ ⟨14,-11⟩ ⟨150,40⟩ 3)))))
private theorem c_64 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-475136) (892928) (16384) (8192) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨14,-21⟩ ⟨152,40⟩ 4) (.splitY3 (.leaf ⟨0,0⟩ ⟨10,-31⟩ ⟨64,8⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨100,10⟩ 4))) (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨5,-11⟩ ⟨112,0⟩ 4) (.leaf ⟨1,0⟩ ⟨3,-3⟩ ⟨128,16⟩ 3)) (.leaf ⟨1,0⟩ ⟨6,-9⟩ ⟨126,18⟩ 4)))
private theorem c_65 : checkTwoVarTree true (-1015808) (147456) (32768) (16384) (-475136) (909312) (16384) (8192) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨16,-13⟩ ⟨148,40⟩ 3) (.leaf ⟨1,0⟩ ⟨16,-13⟩ ⟨150,36⟩ 3)) (.splitY3 (.leaf ⟨0,0⟩ ⟨7,-53⟩ ⟨104,0⟩ 3) (.leaf ⟨1,0⟩ ⟨19,-18⟩ ⟨166,58⟩ 3))) (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨8,-9⟩ ⟨122,4⟩ 3) (.leaf ⟨1,0⟩ ⟨10,-11⟩ ⟨144,16⟩ 3)) (.splitY3 (.leaf ⟨1,0⟩ ⟨7,-11⟩ ⟨112,0⟩ 3) (.leaf ⟨1,0⟩ ⟨3,-3⟩ ⟨130,16⟩ 3))))
private theorem c_66 : checkTwoVarTree true (-1015808) (180224) (32768) (16384) (-475136) (909312) (16384) (8192) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY2 t_65 t_66
private theorem c_67 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-475136) (909312) (16384) (8192) t_67 = true := combine_splitY2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitY3 t_64 t_67
private theorem c_68 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-475136) (901120) (16384) (16384) t_68 = true := combine_splitY3 (by decide) c_64 c_67
private def t_69 : TwoVarTree := .splitX3 t_63 t_68
private theorem c_69 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-491520) (901120) (32768) (16384) t_69 = true := combine_splitX3 (by decide) c_63 c_68
private def t_70 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitY2 (.splitX2 (.splitX3 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨4,-4⟩ ⟨112,8⟩ 3) .skip)) .skip) (.splitX2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨7,-6⟩ ⟨140,26⟩ 3)) .skip)) .skip))
private theorem c_70 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (-491520) (901120) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitX2 t_69 t_70
private theorem c_71 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (-491520) (901120) (32768) (16384) t_71 = true := combine_splitX2 (by decide) c_69 c_70
private def t_72 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨11,-61⟩ ⟨128,-24⟩ 4) (.leaf ⟨0,0⟩ ⟨7,-31⟩ ⟨64,-4⟩ 4)) (.splitX3 (.leaf ⟨1,0⟩ ⟨16,-17⟩ ⟨166,30⟩ 4) (.splitY3 (.leaf ⟨1,0⟩ ⟨10,-23⟩ ⟨150,4⟩ 3) (.leaf ⟨1,0⟩ ⟨12,-12⟩ ⟨136,8⟩ 3))))
private theorem c_72 : checkTwoVarTree true (-1015808) (212992) (32768) (16384) (-507904) (892928) (16384) (8192) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨21,-40⟩ ⟨168,16⟩ 4) (.leaf ⟨0,0⟩ ⟨80,24⟩ ⟨5,159⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨17,-16⟩ ⟨156,20⟩ 3) (.leaf ⟨1,0⟩ ⟨13,-21⟩ ⟨150,8⟩ 4)))
private theorem c_73 : checkTwoVarTree true (-1015808) (245760) (32768) (16384) (-507904) (892928) (16384) (8192) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitY2 t_72 t_73
private theorem c_74 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-507904) (892928) (16384) (8192) t_74 = true := combine_splitY2 (by decide) c_72 c_73
private def t_75 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨13,-21⟩ ⟨148,8⟩ 4) (.splitY3 (.leaf ⟨1,0⟩ ⟨12,-23⟩ ⟨146,8⟩ 3) (.leaf ⟨1,0⟩ ⟨14,-16⟩ ⟨136,8⟩ 3))) (.splitX3 (.leaf ⟨1,0⟩ ⟨14,-14⟩ ⟨184,20⟩ 3) (.leafQ3 6)))
private theorem c_75 : checkTwoVarTree true (-1015808) (212992) (32768) (16384) (-507904) (909312) (16384) (8192) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨14,-26⟩ ⟨148,0⟩ 3) (.leaf ⟨0,0⟩ ⟨20,-47⟩ ⟨112,16⟩ 4)) (.splitX3 (.leaf ⟨1,0⟩ ⟨13,-17⟩ ⟨180,0⟩ 3) (.leaf ⟨1,0⟩ ⟨13,-14⟩ ⟨168,16⟩ 4)))
private theorem c_76 : checkTwoVarTree true (-1015808) (245760) (32768) (16384) (-507904) (909312) (16384) (8192) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitY2 t_75 t_76
private theorem c_77 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-507904) (909312) (16384) (8192) t_77 = true := combine_splitY2 (by decide) c_75 c_76
private def t_78 : TwoVarTree := .splitY3 t_74 t_77
private theorem c_78 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-507904) (901120) (16384) (16384) t_78 = true := combine_splitY3 (by decide) c_74 c_77
private def t_79 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨24,-15⟩ ⟨150,46⟩ 4) (.leaf ⟨0,0⟩ ⟨24,-3⟩ ⟨20,39⟩ 4)) (.splitX3 (.leaf ⟨1,0⟩ ⟨13,-12⟩ ⟨142,22⟩ 5) (.leaf ⟨1,0⟩ ⟨20,-13⟩ ⟨160,56⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨96,-10⟩ ⟨77,161⟩ 3) (.leaf ⟨0,0⟩ ⟨96,-8⟩ ⟨77,149⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨15,-15⟩ ⟨150,18⟩ 4) (.leaf ⟨1,0⟩ ⟨13,-15⟩ ⟨130,8⟩ 5))))
private theorem c_79 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-475136) (892928) (16384) (8192) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨17,-17⟩ ⟨144,24⟩ 5) (.leaf ⟨0,0⟩ ⟨26,-59⟩ ⟨130,12⟩ 5)) (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨10,-11⟩ ⟨126,0⟩ 3) (.leaf ⟨1,0⟩ ⟨10,-11⟩ ⟨136,4⟩ 3)) (.splitY3 (.leaf ⟨1,0⟩ ⟨9,-11⟩ ⟨118,0⟩ 3) (.leaf ⟨1,0⟩ ⟨9,-11⟩ ⟨128,4⟩ 3))))
private theorem c_80 : checkTwoVarTree true (-1015808) (212992) (32768) (16384) (-475136) (909312) (16384) (8192) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨18,-19⟩ ⟨146,16⟩ 5) (.leaf ⟨0,0⟩ ⟨15,-29⟩ ⟨64,8⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨11,-14⟩ ⟨136,0⟩ 6) (.leaf ⟨1,0⟩ ⟨10,-16⟩ ⟨132,2⟩ 4)))
private theorem c_81 : checkTwoVarTree true (-1015808) (245760) (32768) (16384) (-475136) (909312) (16384) (8192) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitY2 t_80 t_81
private theorem c_82 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-475136) (909312) (16384) (8192) t_82 = true := combine_splitY2 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .splitY3 t_79 t_82
private theorem c_83 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-475136) (901120) (16384) (16384) t_83 = true := combine_splitY3 (by decide) c_79 c_82
private def t_84 : TwoVarTree := .splitX3 t_78 t_83
private theorem c_84 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-491520) (901120) (32768) (16384) t_84 = true := combine_splitX3 (by decide) c_78 c_83
private def t_85 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 3)) .skip) (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨8,-7⟩ ⟨162,30⟩ 3) (.leaf ⟨1,0⟩ ⟨10,-11⟩ ⟨146,18⟩ 3)) .skip) (.splitX2 (.leafQ3 7) .skip)) (.splitY2 .skip (.leafQ3 4))))
private theorem c_85 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (-491520) (901120) (32768) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX2 t_84 t_85
private theorem c_86 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (-491520) (901120) (32768) (16384) t_86 = true := combine_splitX2 (by decide) c_84 c_85
private def t_87 : TwoVarTree := .splitY2 t_71 t_86
private theorem c_87 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-491520) (901120) (32768) (16384) t_87 = true := combine_splitY2 (by decide) c_71 c_86
private def t_88 : TwoVarTree := .splitY3 t_56 t_87
private theorem c_88 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-491520) (884736) (32768) (32768) t_88 = true := combine_splitY3 (by decide) c_56 c_87
private def t_89 : TwoVarTree := (.splitY2 (.leaf ⟨72,-4⟩ ⟨0,1⟩ ⟨0,0⟩ 6) (.splitX2 (.leaf ⟨126,40⟩ ⟨-2,1⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 3))))
private theorem c_89 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-425984) (868352) (32768) (16384) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨62,-16⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨0,-1⟩ ⟨12,-49⟩ ⟨218,-42⟩ 4) (.leaf ⟨0,-1⟩ ⟨8,-31⟩ ⟨218,-72⟩ 5)) (.splitX2 (.leaf ⟨0,-1⟩ ⟨16,-56⟩ ⟨218,-34⟩ 3) (.splitX3 (.leaf ⟨1,0⟩ ⟨8,-11⟩ ⟨132,18⟩ 4) (.leaf ⟨0,-1⟩ ⟨9,-35⟩ ⟨218,-74⟩ 3))))) (.leaf ⟨62,-18⟩ ⟨0,1⟩ ⟨0,0⟩ 4))
private theorem c_90 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-425984) (901120) (32768) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨96,38⟩ ⟨-1,1⟩ ⟨0,0⟩ 4) (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨3,-8⟩ ⟨144,8⟩ 4)) .skip))) (.splitY3 (.leaf ⟨56,48⟩ ⟨-1,0⟩ ⟨0,-2⟩ 3) (.splitY2 (.leaf ⟨104,36⟩ ⟨-1,1⟩ ⟨0,0⟩ 3) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨152,32⟩ 3) (.leaf ⟨1,0⟩ ⟨7,-8⟩ ⟨148,24⟩ 3)) .skip))))
private theorem c_91 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (-425984) (901120) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitX2 t_90 t_91
private theorem c_92 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (-425984) (901120) (32768) (16384) t_92 = true := combine_splitX2 (by decide) c_90 c_91
private def t_93 : TwoVarTree := (.splitY2 (.leaf ⟨128,0⟩ ⟨-1,2⟩ ⟨0,0⟩ 4) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨96,2⟩ ⟨60,143⟩ 3) (.leaf ⟨0,0⟩ ⟨7,-43⟩ ⟨64,-14⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨15,-15⟩ ⟨136,20⟩ 3) (.leaf ⟨1,0⟩ ⟨9,-12⟩ ⟨114,8⟩ 4))))
private theorem c_93 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-442368) (892928) (16384) (8192) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨11,-30⟩ ⟨60,6⟩ 4) (.leaf ⟨0,0⟩ ⟨33,-60⟩ ⟨120,28⟩ 4)) (.splitX3 (.leaf ⟨1,0⟩ ⟨13,-19⟩ ⟨172,40⟩ 3) (.leaf ⟨1,0⟩ ⟨7,-24⟩ ⟨148,4⟩ 4))) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨18,-17⟩ ⟨136,24⟩ 3) (.leaf ⟨0,0⟩ ⟨10,-45⟩ ⟨78,-10⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨20,-13⟩ ⟨178,56⟩ 3) (.leaf ⟨1,0⟩ ⟨15,-21⟩ ⟨172,32⟩ 3))))
private theorem c_94 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-442368) (909312) (16384) (8192) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitY3 t_93 t_94
private theorem c_95 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-442368) (901120) (16384) (16384) t_95 = true := combine_splitY3 (by decide) c_93 c_94
private def t_96 : TwoVarTree := (.splitY3 (.leaf ⟨124,40⟩ ⟨-2,1⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨-1,2⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨1,0⟩ ⟨4,-14⟩ ⟨122,0⟩ 6) (.leaf ⟨64,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨96,-14⟩ ⟨65,145⟩ 3) (.leaf ⟨0,0⟩ ⟨32,-75⟩ ⟨128,24⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨5,-13⟩ ⟨118,0⟩ 4) (.leaf ⟨1,0⟩ ⟨10,-13⟩ ⟨140,12⟩ 4)))))
private theorem c_96 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-409600) (901120) (16384) (16384) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitX3 t_95 t_96
private theorem c_97 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-425984) (901120) (32768) (16384) t_97 = true := combine_splitX3 (by decide) c_95 c_96
private def t_98 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨7,-11⟩ ⟨128,8⟩ 4) (.leaf ⟨1,0⟩ ⟨6,-12⟩ ⟨116,0⟩ 4)) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨8,-13⟩ ⟨126,0⟩ 4) (.leaf ⟨1,0⟩ ⟨7,-13⟩ ⟨122,0⟩ 4)) (.leafQ3 3)))
private theorem c_98 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (-442368) (892928) (16384) (8192) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨5,-8⟩ ⟨134,4⟩ 4) (.leaf ⟨1,0⟩ ⟨4,-4⟩ ⟨136,8⟩ 4)) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨9,-12⟩ ⟨146,4⟩ 3) (.leaf ⟨1,0⟩ ⟨6,-12⟩ ⟨142,0⟩ 4)) .skip))
private theorem c_99 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (-442368) (909312) (16384) (8192) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitY3 t_98 t_99
private theorem c_100 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (-442368) (901120) (16384) (16384) t_100 = true := combine_splitY3 (by decide) c_98 c_99
private def t_101 : TwoVarTree := (.splitY2 (.leaf ⟨112,0⟩ ⟨1,2⟩ ⟨-4,-2⟩ 4) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨6,-12⟩ ⟨122,0⟩ 4) (.leaf ⟨1,0⟩ ⟨8,-9⟩ ⟨144,16⟩ 4)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨140,0⟩ 4) (.leaf ⟨1,0⟩ ⟨7,-7⟩ ⟨150,8⟩ 3))))
private theorem c_101 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (-409600) (892928) (16384) (8192) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨124,0⟩ 5) (.leaf ⟨1,0⟩ ⟨3,-4⟩ ⟨124,0⟩ 4)) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨130,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨130,0⟩ 4)) (.leafQ3 3)))
private theorem c_102 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (-409600) (909312) (16384) (8192) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitY3 t_101 t_102
private theorem c_103 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (-409600) (901120) (16384) (16384) t_103 = true := combine_splitY3 (by decide) c_101 c_102
private def t_104 : TwoVarTree := .splitX3 t_100 t_103
private theorem c_104 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (-425984) (901120) (32768) (16384) t_104 = true := combine_splitX3 (by decide) c_100 c_103
private def t_105 : TwoVarTree := .splitX2 t_97 t_104
private theorem c_105 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (-425984) (901120) (32768) (16384) t_105 = true := combine_splitX2 (by decide) c_97 c_104
private def t_106 : TwoVarTree := .splitY2 t_92 t_105
private theorem c_106 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-425984) (901120) (32768) (16384) t_106 = true := combine_splitY2 (by decide) c_92 c_105
private def t_107 : TwoVarTree := .splitY3 t_89 t_106
private theorem c_107 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-425984) (884736) (32768) (32768) t_107 = true := combine_splitY3 (by decide) c_89 c_106
private def t_108 : TwoVarTree := .splitX3 t_88 t_107
private theorem c_108 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-458752) (884736) (65536) (32768) t_108 = true := combine_splitX3 (by decide) c_88 c_107
private def t_109 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7) (.splitX2 (.leaf ⟨114,-30⟩ ⟨2,1⟩ ⟨-4,0⟩ 4) .skip)) .skip))
private theorem c_109 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (-458752) (884736) (65536) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitX2 t_108 t_109
private theorem c_110 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (-458752) (884736) (65536) (32768) t_110 = true := combine_splitX2 (by decide) c_108 c_109
private def t_111 : TwoVarTree := .splitY2 t_37 t_110
private theorem c_111 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-458752) (884736) (65536) (32768) t_111 = true := combine_splitY2 (by decide) c_37 c_110
private def t_112 : TwoVarTree := .splitY3 t_4 t_111
private theorem c_112 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-458752) (851968) (65536) (65536) t_112 = true := combine_splitY3 (by decide) c_4 c_111
private def t_113 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨102,-42⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨128,16⟩ ⟨-1,1⟩ ⟨0,0⟩ 3) (.leaf ⟨120,8⟩ ⟨-1,1⟩ ⟨-1,-1⟩ 2)))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitY2 (.leaf ⟨156,-16⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨116,-16⟩ ⟨0,1⟩ ⟨0,0⟩ 3) .skip)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))
private theorem c_113 : checkTwoVarTree true (-917504) (65536) (131072) (65536) (-327680) (851968) (65536) (65536) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_114 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (-327680) (819200) (65536) (32768) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := (.splitX2 (.leaf ⟨68,-24⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.leaf ⟨40,50⟩ ⟨-1,0⟩ ⟨0,-1⟩ 5))
private theorem c_115 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (-360448) (884736) (32768) (32768) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := (.splitY3 (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨96,28⟩ ⟨-2,1⟩ ⟨-1,-2⟩ 4))
private theorem c_116 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-360448) (884736) (32768) (32768) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := (.splitY3 (.leaf ⟨64,1⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitY3 (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨104,-40⟩ ⟨1,2⟩ ⟨-4,-2⟩ 4) (.splitX2 (.leaf ⟨0,-1⟩ ⟨15,-37⟩ ⟨218,-22⟩ 4) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨162,20⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨136,0⟩ 3))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_117 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (-360448) (884736) (32768) (32768) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := .splitX2 t_116 t_117
private theorem c_118 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (-360448) (884736) (32768) (32768) t_118 = true := combine_splitX2 (by decide) c_116 c_117
private def t_119 : TwoVarTree := .splitY2 t_115 t_118
private theorem c_119 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-360448) (884736) (32768) (32768) t_119 = true := combine_splitY2 (by decide) c_115 c_118
private def t_120 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)
private theorem c_120 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-294912) (884736) (32768) (32768) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := .splitX3 t_119 t_120
private theorem c_121 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-327680) (884736) (65536) (32768) t_121 = true := combine_splitX3 (by decide) c_119 c_120
private def t_122 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) .skip))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))
private theorem c_122 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (-327680) (884736) (65536) (32768) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := .splitX2 t_121 t_122
private theorem c_123 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (-327680) (884736) (65536) (32768) t_123 = true := combine_splitX2 (by decide) c_121 c_122
private def t_124 : TwoVarTree := .splitY3 t_114 t_123
private theorem c_124 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (-327680) (851968) (65536) (65536) t_124 = true := combine_splitY3 (by decide) c_114 c_123
private def t_125 : TwoVarTree := .splitY2 t_113 t_124
private theorem c_125 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-327680) (851968) (65536) (65536) t_125 = true := combine_splitY2 (by decide) c_113 c_124
private def t_126 : TwoVarTree := .splitX3 t_112 t_125
private theorem c_126 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-393216) (851968) (131072) (65536) t_126 = true := combine_splitX3 (by decide) c_112 c_125
private def t_127 : TwoVarTree := .skip
private theorem c_127 : checkTwoVarTree true (-655360) (131072) (131072) (131072) (-393216) (851968) (131072) (65536) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := .splitX2 t_126 t_127
private theorem c_128 : checkTwoVarTree true (-786432) (131072) (262144) (131072) (-393216) (851968) (131072) (65536) t_128 = true := combine_splitX2 (by decide) c_126 c_127

def s3_tree_6 : TwoVarTree := t_128
theorem s3_cert_6 : checkTwoVarTree true (-786432) (131072) (262144) (131072) (-393216) (851968) (131072) (65536) s3_tree_6 = true := c_128

end DualSmale
