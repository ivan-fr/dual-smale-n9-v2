import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨96,4⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 2)) (.splitX3 .skip (.leaf ⟨120,8⟩ ⟨0,0⟩ ⟨-1,1⟩ 2))) .skip)
private theorem c_0 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (-1015808) (32768) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY2 .skip (.leaf ⟨56,-18⟩ ⟨-1,0⟩ ⟨0,1⟩ 6)) .skip)
private theorem c_1 : checkTwoVarTree true (-491520) (868352) (32768) (16384) (-1032192) (16384) (16384) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨50,-28⟩ ⟨-1,0⟩ ⟨0,1⟩ 4) (.leaf ⟨1,-1⟩ ⟨200,-56⟩ ⟨-1,-4⟩ 3)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨110,8⟩ ⟨0,0⟩ ⟨-1,1⟩ 2)) (.splitX3 .skip (.leaf ⟨104,24⟩ ⟨0,0⟩ ⟨-1,1⟩ 3))) (.leaf ⟨1,-1⟩ ⟨182,-48⟩ ⟨3,-8⟩ 5))) (.splitX2 (.leaf ⟨1,0⟩ ⟨148,68⟩ ⟨6,-7⟩ 3) (.leaf ⟨0,-1⟩ ⟨218,-22⟩ ⟨9,-39⟩ 2)))
private theorem c_2 : checkTwoVarTree true (-507904) (901120) (16384) (16384) (-1032192) (16384) (16384) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨112,8⟩ ⟨0,0⟩ ⟨-1,1⟩ 3)) (.splitX3 .skip (.leaf ⟨108,8⟩ ⟨0,0⟩ ⟨-1,1⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨1,-1⟩ ⟨184,-48⟩ ⟨3,-9⟩ 4) (.leaf ⟨1,-1⟩ ⟨188,-64⟩ ⟨-1,-5⟩ 3)) (.splitY2 (.leaf ⟨0,-1⟩ ⟨204,-32⟩ ⟨5,-35⟩ 3) (.leaf ⟨1,-1⟩ ⟨186,-56⟩ ⟨2,-9⟩ 4))))
private theorem c_3 : checkTwoVarTree true (-475136) (901120) (16384) (16384) (-1032192) (16384) (16384) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-491520) (901120) (32768) (16384) (-1032192) (16384) (16384) (16384) t_4 = true := combine_splitX2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitY2 t_1 t_4
private theorem c_5 : checkTwoVarTree true (-491520) (884736) (32768) (32768) (-1032192) (16384) (16384) (16384) t_5 = true := combine_splitY2 (by decide) c_1 c_4
private def t_6 : TwoVarTree := (.leaf ⟨124,12⟩ ⟨0,0⟩ ⟨-1,1⟩ 2)
private theorem c_6 : checkTwoVarTree true (-491520) (884736) (32768) (32768) (-999424) (16384) (16384) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX3 t_5 t_6
private theorem c_7 : checkTwoVarTree true (-491520) (884736) (32768) (32768) (-1015808) (16384) (32768) (16384) t_7 = true := combine_splitX3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨102,10⟩ ⟨0,0⟩ ⟨-1,1⟩ 3)) (.splitX3 .skip (.leaf ⟨96,20⟩ ⟨0,0⟩ ⟨-1,1⟩ 3)))) .skip)
private theorem c_8 : checkTwoVarTree true (-491520) (868352) (32768) (16384) (-1032192) (49152) (16384) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,-1⟩ ⟨218,-26⟩ ⟨11,-22⟩ 4) (.splitY3 (.splitX3 (.splitY2 .skip (.leaf ⟨1,-1⟩ ⟨218,-28⟩ ⟨8,-19⟩ 3)) (.leaf ⟨102,8⟩ ⟨0,0⟩ ⟨-1,1⟩ 3)) (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨128,-20⟩ ⟨-2,-63⟩ 3) .skip)) (.leaf ⟨0,-1⟩ ⟨218,-30⟩ ⟨13,-38⟩ 2)))) (.splitX2 (.leaf ⟨1,0⟩ ⟨150,50⟩ ⟨9,-11⟩ 4) (.leaf ⟨0,-1⟩ ⟨218,-28⟩ ⟨11,-39⟩ 2)))
private theorem c_9 : checkTwoVarTree true (-507904) (901120) (16384) (16384) (-1032192) (49152) (16384) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨104,8⟩ ⟨0,0⟩ ⟨-1,1⟩ 3)) (.splitX3 .skip (.leaf ⟨96,30⟩ ⟨0,0⟩ ⟨-1,1⟩ 3))) (.splitX2 (.leaf ⟨1,-1⟩ ⟨218,-10⟩ ⟨14,-23⟩ 3) (.leaf ⟨1,-1⟩ ⟨218,-18⟩ ⟨9,-19⟩ 5)))
private theorem c_10 : checkTwoVarTree true (-475136) (901120) (16384) (16384) (-1032192) (49152) (16384) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (-491520) (901120) (32768) (16384) (-1032192) (49152) (16384) (16384) t_11 = true := combine_splitX2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitY2 t_8 t_11
private theorem c_12 : checkTwoVarTree true (-491520) (884736) (32768) (32768) (-1032192) (49152) (16384) (16384) t_12 = true := combine_splitY2 (by decide) c_8 c_11
private def t_13 : TwoVarTree := (.leaf ⟨112,24⟩ ⟨0,0⟩ ⟨-1,1⟩ 3)
private theorem c_13 : checkTwoVarTree true (-491520) (884736) (32768) (32768) (-999424) (49152) (16384) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX3 t_12 t_13
private theorem c_14 : checkTwoVarTree true (-491520) (884736) (32768) (32768) (-1015808) (49152) (32768) (16384) t_14 = true := combine_splitX3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitY3 t_7 t_14
private theorem c_15 : checkTwoVarTree true (-491520) (884736) (32768) (32768) (-1015808) (32768) (32768) (32768) t_15 = true := combine_splitY3 (by decide) c_7 c_14
private def t_16 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨112,24⟩ ⟨0,0⟩ ⟨-1,1⟩ 3)) (.splitX3 .skip (.leaf ⟨110,8⟩ ⟨0,0⟩ ⟨-1,1⟩ 3))) .skip)) (.leaf ⟨94,-14⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 2))
private theorem c_16 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-1015808) (16384) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨104,24⟩ ⟨0,0⟩ ⟨-1,1⟩ 3)) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.leaf ⟨102,8⟩ ⟨0,0⟩ ⟨-1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨136,8⟩ ⟨4,-63⟩ 4)) (.splitY3 (.leaf ⟨104,8⟩ ⟨0,0⟩ ⟨-1,1⟩ 4) (.splitX3 .skip (.leaf ⟨104,20⟩ ⟨0,0⟩ ⟨-1,1⟩ 3))))))) .skip)) (.leaf ⟨120,12⟩ ⟨0,0⟩ ⟨-1,1⟩ 3))
private theorem c_17 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-1015808) (49152) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitY3 t_16 t_17
private theorem c_18 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-1015808) (32768) (32768) (32768) t_18 = true := combine_splitY3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitX2 t_15 t_18
private theorem c_19 : checkTwoVarTree true (-458752) (884736) (65536) (32768) (-1015808) (32768) (32768) (32768) t_19 = true := combine_splitX2 (by decide) c_15 c_18
private def t_20 : TwoVarTree := .splitY2 t_0 t_19
private theorem c_20 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-1015808) (32768) (32768) (32768) t_20 = true := combine_splitY2 (by decide) c_0 c_19
private def t_21 : TwoVarTree := (.leaf ⟨138,-58⟩ ⟨0,0⟩ ⟨-1,1⟩ 2)
private theorem c_21 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-950272) (32768) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-983040) (32768) (65536) (32768) t_22 = true := combine_splitX3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨64,-2⟩ ⟨-1,0⟩ ⟨0,1⟩ 2)) (.splitX3 .skip (.leaf ⟨56,-18⟩ ⟨-1,0⟩ ⟨0,1⟩ 3))) .skip)
private theorem c_23 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (-1015808) (98304) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨96,8⟩ ⟨0,0⟩ ⟨-1,1⟩ 4)) (.splitY2 .skip (.splitX3 .skip (.leaf ⟨0,-1⟩ ⟨218,-36⟩ ⟨15,-44⟩ 5)))) .skip) (.leaf ⟨104,22⟩ ⟨0,0⟩ ⟨-1,1⟩ 3)) (.splitX3 (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨0,-1⟩ ⟨218,-50⟩ ⟨13,-49⟩ 5) .skip)) .skip) (.leaf ⟨40,-12⟩ ⟨-1,-1⟩ ⟨0,1⟩ 6)))
private theorem c_24 : checkTwoVarTree true (-491520) (868352) (32768) (16384) (-1015808) (98304) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨120,0⟩ ⟨6,-61⟩ 6) (.leaf ⟨0,0⟩ ⟨138,0⟩ ⟨5,-64⟩ 3)) (.leaf ⟨1,0⟩ ⟨132,24⟩ ⟨6,-12⟩ 5)) (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨120,4⟩ ⟨8,-61⟩ 4) (.leaf ⟨0,0⟩ ⟨138,6⟩ ⟨7,-64⟩ 3)) (.leaf ⟨1,0⟩ ⟨146,50⟩ ⟨9,-8⟩ 3)))
private theorem c_25 : checkTwoVarTree true (-516096) (892928) (8192) (8192) (-1032192) (81920) (16384) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,-1⟩ ⟨206,-76⟩ ⟨0,-42⟩ 3) (.leaf ⟨94,14⟩ ⟨0,0⟩ ⟨-1,1⟩ 5)) (.splitX3 .skip (.leaf ⟨1,-1⟩ ⟨218,-50⟩ ⟨9,-19⟩ 3)))
private theorem c_26 : checkTwoVarTree true (-499712) (892928) (8192) (8192) (-1032192) (81920) (16384) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX2 t_25 t_26
private theorem c_27 : checkTwoVarTree true (-507904) (892928) (16384) (8192) (-1032192) (81920) (16384) (16384) t_27 = true := combine_splitX2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨156,42⟩ ⟨5,-7⟩ 5)
private theorem c_28 : checkTwoVarTree true (-507904) (892928) (16384) (8192) (-999424) (81920) (16384) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX3 t_27 t_28
private theorem c_29 : checkTwoVarTree true (-507904) (892928) (16384) (8192) (-1015808) (81920) (32768) (16384) t_29 = true := combine_splitX3 (by decide) c_27 c_28
private def t_30 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.splitX3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨9,-63⟩ 3)) (.leaf ⟨1,0⟩ ⟨148,44⟩ ⟨12,-11⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨64,2⟩ ⟨8,-31⟩ 5) (.leaf ⟨1,0⟩ ⟨156,40⟩ ⟨12,-19⟩ 4))) (.splitY3 (.splitX3 .skip (.leaf ⟨1,-1⟩ ⟨218,-62⟩ ⟨5,-17⟩ 3)) (.splitX3 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨134,-8⟩ ⟨7,-63⟩ 5) (.leaf ⟨1,0⟩ ⟨140,58⟩ ⟨9,-5⟩ 3))))) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨0,1⟩ 3))
private theorem c_30 : checkTwoVarTree true (-507904) (892928) (16384) (8192) (-1015808) (114688) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitY3 t_29 t_30
private theorem c_31 : checkTwoVarTree true (-507904) (892928) (16384) (8192) (-1015808) (98304) (32768) (32768) t_31 = true := combine_splitY3 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨126,18⟩ ⟨5,-12⟩ 4) (.leaf ⟨0,0⟩ ⟨108,-12⟩ ⟨4,-41⟩ 4)) (.leaf ⟨1,0⟩ ⟨132,24⟩ ⟨3,-3⟩ 3)) (.leaf ⟨0,-1⟩ ⟨218,-40⟩ ⟨13,-38⟩ 2)) (.leaf ⟨1,0⟩ ⟨126,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨140,26⟩ ⟨7,-8⟩ 6) (.leaf ⟨1,0⟩ ⟨154,44⟩ ⟨11,-20⟩ 5)) (.leaf ⟨1,0⟩ ⟨138,4⟩ ⟨0,0⟩ 3)))
private theorem c_32 : checkTwoVarTree true (-507904) (909312) (16384) (8192) (-1015808) (98304) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (-507904) (901120) (16384) (16384) (-1015808) (98304) (32768) (32768) t_33 = true := combine_splitY2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨96,8⟩ ⟨0,0⟩ ⟨-1,1⟩ 5) (.leaf ⟨1,-1⟩ ⟨218,-24⟩ ⟨12,-22⟩ 2)) (.splitY3 (.leaf ⟨0,-1⟩ ⟨210,-18⟩ ⟨13,-39⟩ 3) (.splitX3 .skip (.leaf ⟨100,12⟩ ⟨0,0⟩ ⟨-1,1⟩ 3))))) (.splitX3 .skip (.splitX2 (.leaf ⟨1,-1⟩ ⟨214,-40⟩ ⟨8,-19⟩ 3) .skip)))
private theorem c_34 : checkTwoVarTree true (-475136) (892928) (16384) (8192) (-1032192) (81920) (16384) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨1,-1⟩ ⟨218,-34⟩ ⟨10,-20⟩ 3) (.splitX3 (.splitY2 .skip (.leaf ⟨1,-1⟩ ⟨218,-58⟩ ⟨6,-15⟩ 3)) (.leaf ⟨0,-1⟩ ⟨218,-40⟩ ⟨11,-39⟩ 2))) (.splitY3 (.splitX3 .skip (.splitY2 (.leaf ⟨1,0⟩ ⟨116,40⟩ ⟨3,-5⟩ 3) (.leaf ⟨0,-1⟩ ⟨218,-38⟩ ⟨7,-39⟩ 2))) (.splitX3 .skip (.splitY2 (.leaf ⟨1,0⟩ ⟨96,16⟩ ⟨4,-6⟩ 4) (.leaf ⟨0,-1⟩ ⟨218,-46⟩ ⟨8,-39⟩ 2)))))
private theorem c_35 : checkTwoVarTree true (-475136) (909312) (16384) (8192) (-1032192) (81920) (16384) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitY2 t_34 t_35
private theorem c_36 : checkTwoVarTree true (-475136) (901120) (16384) (16384) (-1032192) (81920) (16384) (16384) t_36 = true := combine_splitY2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 3)
private theorem c_37 : checkTwoVarTree true (-475136) (901120) (16384) (16384) (-999424) (81920) (16384) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX3 t_36 t_37
private theorem c_38 : checkTwoVarTree true (-475136) (901120) (16384) (16384) (-1015808) (81920) (32768) (16384) t_38 = true := combine_splitX3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨1,-1⟩ ⟨216,-52⟩ ⟨10,-23⟩ 3)) (.leaf ⟨0,-1⟩ ⟨218,-66⟩ ⟨7,-45⟩ 3))) .skip)
private theorem c_39 : checkTwoVarTree true (-475136) (892928) (16384) (8192) (-1032192) (114688) (16384) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨19,-62⟩ 4)) (.leaf ⟨0,-1⟩ ⟨218,-42⟩ ⟨12,-39⟩ 2)) (.splitX3 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨120,32⟩ ⟨5,-5⟩ 3)) (.leaf ⟨1,0⟩ ⟨114,20⟩ ⟨4,-5⟩ 4))) (.splitY3 (.splitX3 .skip (.splitY2 (.leaf ⟨1,-1⟩ ⟨218,-50⟩ ⟨10,-23⟩ 3) (.leaf ⟨0,-1⟩ ⟨218,-52⟩ ⟨9,-38⟩ 2))) (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨64,-22⟩ ⟨-5,-31⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨48,0⟩ ⟨5,-19⟩ 4)))))
private theorem c_40 : checkTwoVarTree true (-475136) (909312) (16384) (8192) (-1032192) (114688) (16384) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY2 t_39 t_40
private theorem c_41 : checkTwoVarTree true (-475136) (901120) (16384) (16384) (-1032192) (114688) (16384) (16384) t_41 = true := combine_splitY2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨0,1⟩ 6)
private theorem c_42 : checkTwoVarTree true (-475136) (901120) (16384) (16384) (-999424) (114688) (16384) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX3 t_41 t_42
private theorem c_43 : checkTwoVarTree true (-475136) (901120) (16384) (16384) (-1015808) (114688) (32768) (16384) t_43 = true := combine_splitX3 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitY3 t_38 t_43
private theorem c_44 : checkTwoVarTree true (-475136) (901120) (16384) (16384) (-1015808) (98304) (32768) (32768) t_44 = true := combine_splitY3 (by decide) c_38 c_43
private def t_45 : TwoVarTree := .splitX2 t_33 t_44
private theorem c_45 : checkTwoVarTree true (-491520) (901120) (32768) (16384) (-1015808) (98304) (32768) (32768) t_45 = true := combine_splitX2 (by decide) c_33 c_44
private def t_46 : TwoVarTree := .splitY2 t_24 t_45
private theorem c_46 : checkTwoVarTree true (-491520) (884736) (32768) (32768) (-1015808) (98304) (32768) (32768) t_46 = true := combine_splitY2 (by decide) c_24 c_45
private def t_47 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,2⟩ ⟨8,-61⟩ 4) .skip) (.leaf ⟨0,0⟩ ⟨140,4⟩ ⟨6,-63⟩ 5)) (.leaf ⟨1,-1⟩ ⟨218,-4⟩ ⟨13,-23⟩ 3)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨16,0⟩ ⟨1,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨64,10⟩ ⟨3,-31⟩ 4))) .skip)))) .skip)) (.leaf ⟨110,16⟩ ⟨0,0⟩ ⟨-1,1⟩ 3))
private theorem c_47 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-1015808) (81920) (32768) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨9,-62⟩ 7)) .skip))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,-1⟩ ⟨218,2⟩ ⟨13,-51⟩ 5)))) .skip)) (.splitY2 (.leaf ⟨102,16⟩ ⟨0,0⟩ ⟨-1,1⟩ 5) (.splitX2 (.splitY2 (.leaf ⟨96,28⟩ ⟨0,0⟩ ⟨-1,1⟩ 4) (.leaf ⟨0,-1⟩ ⟨218,-68⟩ ⟨5,-31⟩ 4)) (.splitY3 (.leaf ⟨104,16⟩ ⟨0,0⟩ ⟨-1,1⟩ 4) (.splitX3 (.leaf ⟨46,-12⟩ ⟨-1,-1⟩ ⟨0,1⟩ 3) (.leaf ⟨108,16⟩ ⟨0,0⟩ ⟨-1,1⟩ 2))))))
private theorem c_48 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-1015808) (114688) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitY3 t_47 t_48
private theorem c_49 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-1015808) (98304) (32768) (32768) t_49 = true := combine_splitY3 (by decide) c_47 c_48
private def t_50 : TwoVarTree := .splitX2 t_46 t_49
private theorem c_50 : checkTwoVarTree true (-458752) (884736) (65536) (32768) (-1015808) (98304) (32768) (32768) t_50 = true := combine_splitX2 (by decide) c_46 c_49
private def t_51 : TwoVarTree := .splitY2 t_23 t_50
private theorem c_51 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-1015808) (98304) (32768) (32768) t_51 = true := combine_splitY2 (by decide) c_23 c_50
private def t_52 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 3)
private theorem c_52 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-950272) (98304) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX3 t_51 t_52
private theorem c_53 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-983040) (98304) (65536) (32768) t_53 = true := combine_splitX3 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitY3 t_22 t_53
private theorem c_54 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-983040) (65536) (65536) (65536) t_54 = true := combine_splitY3 (by decide) c_22 c_53
private def t_55 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨108,4⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 2)) (.splitX3 .skip (.leaf ⟨126,12⟩ ⟨0,0⟩ ⟨-1,1⟩ 3))) .skip)) (.leaf ⟨120,-48⟩ ⟨0,0⟩ ⟨0,1⟩ 2))
private theorem c_55 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-983040) (32768) (65536) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨116,16⟩ ⟨0,0⟩ ⟨-1,1⟩ 4)) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 (.leaf ⟨1,-1⟩ ⟨188,-32⟩ ⟨6,-16⟩ 5) (.leaf ⟨1,0⟩ ⟨104,32⟩ ⟨0,0⟩ 4)) (.splitY2 .skip (.splitY3 (.leaf ⟨104,28⟩ ⟨0,0⟩ ⟨-1,1⟩ 3) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨78,0⟩ ⟨0,0⟩ 4)))))) .skip)))) .skip)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 4))
private theorem c_56 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-983040) (98304) (65536) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitY3 t_55 t_56
private theorem c_57 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-983040) (65536) (65536) (65536) t_57 = true := combine_splitY3 (by decide) c_55 c_56
private def t_58 : TwoVarTree := .splitX2 t_54 t_57
private theorem c_58 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-983040) (65536) (65536) (65536) t_58 = true := combine_splitX2 (by decide) c_54 c_57
private def t_59 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_59 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-851968) (65536) (65536) (65536) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-917504) (65536) (131072) (65536) t_60 = true := combine_splitX3 (by decide) c_58 c_59

def s3_tree_58 : TwoVarTree := t_60
theorem s3_cert_58 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-917504) (65536) (131072) (65536) s3_tree_58 = true := c_60

end DualSmale
