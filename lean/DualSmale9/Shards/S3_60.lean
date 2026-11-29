import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨166,54⟩ ⟨5,-8⟩ 4) (.leaf ⟨1,0⟩ ⟨180,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨110,10⟩ ⟨0,-2⟩ 4)) (.leaf ⟨1,0⟩ ⟨186,0⟩ ⟨0,0⟩ 2))) .skip)
private theorem c_0 : checkTwoVarTree true (-507904) (933888) (16384) (16384) (-1015808) (32768) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,-1⟩ ⟨218,-22⟩ ⟨3,-40⟩ 3) (.leaf ⟨1,0⟩ ⟨156,4⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨0,-1⟩ ⟨218,-46⟩ ⟨9,-32⟩ 3) (.leaf ⟨1,0⟩ ⟨150,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨156,28⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨164,-16⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨1,0⟩ ⟨152,24⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨174,-16⟩ ⟨0,0⟩ 2))))
private theorem c_1 : checkTwoVarTree true (-475136) (933888) (16384) (16384) (-1015808) (32768) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (-491520) (933888) (32768) (16384) (-1015808) (32768) (32768) (32768) t_2 = true := combine_splitX2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)
private theorem c_3 : checkTwoVarTree true (-491520) (933888) (32768) (16384) (-950272) (32768) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-491520) (933888) (32768) (16384) (-983040) (32768) (65536) (32768) t_4 = true := combine_splitX3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨136,24⟩ ⟨4,-4⟩ 3)) (.leaf ⟨1,0⟩ ⟨132,-16⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨144,16⟩ ⟨7,-11⟩ 3)) (.leaf ⟨1,0⟩ ⟨138,-16⟩ ⟨0,0⟩ 3))) .skip)
private theorem c_5 : checkTwoVarTree true (-507904) (933888) (16384) (16384) (-1015808) (98304) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,-1⟩ ⟨218,-48⟩ ⟨8,-37⟩ 3) (.leaf ⟨1,0⟩ ⟨146,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨122,18⟩ ⟨2,-3⟩ 4) (.leaf ⟨0,-1⟩ ⟨218,-58⟩ ⟨8,-39⟩ 2)) (.leaf ⟨1,0⟩ ⟨142,0⟩ ⟨0,0⟩ 3)))
private theorem c_6 : checkTwoVarTree true (-475136) (925696) (16384) (8192) (-1015808) (98304) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨112,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨144,8⟩ ⟨2,-9⟩ 3)) (.leaf ⟨1,0⟩ ⟨182,-16⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨170,26⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨184,24⟩ ⟨3,-12⟩ 3)) (.leaf ⟨1,0⟩ ⟨190,-16⟩ ⟨0,0⟩ 3)))
private theorem c_7 : checkTwoVarTree true (-475136) (942080) (16384) (8192) (-1015808) (98304) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (-475136) (933888) (16384) (16384) (-1015808) (98304) (32768) (32768) t_8 = true := combine_splitY2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitX2 t_5 t_8
private theorem c_9 : checkTwoVarTree true (-491520) (933888) (32768) (16384) (-1015808) (98304) (32768) (32768) t_9 = true := combine_splitX2 (by decide) c_5 c_8
private def t_10 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 2)
private theorem c_10 : checkTwoVarTree true (-491520) (933888) (32768) (16384) (-950272) (98304) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (-491520) (933888) (32768) (16384) (-983040) (98304) (65536) (32768) t_11 = true := combine_splitX3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitY3 t_4 t_11
private theorem c_12 : checkTwoVarTree true (-491520) (933888) (32768) (16384) (-983040) (65536) (65536) (65536) t_12 = true := combine_splitY3 (by decide) c_4 c_11
private def t_13 : TwoVarTree := .skip
private theorem c_13 : checkTwoVarTree true (-491520) (966656) (32768) (16384) (-983040) (65536) (65536) (65536) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (-491520) (950272) (32768) (32768) (-983040) (65536) (65536) (65536) t_14 = true := combine_splitY2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,-1⟩ ⟨198,-64⟩ ⟨0,-5⟩ 4) (.leaf ⟨0,-1⟩ ⟨218,-74⟩ ⟨2,-27⟩ 3)) (.splitY2 (.leaf ⟨1,-1⟩ ⟨182,-56⟩ ⟨0,-5⟩ 5) (.leaf ⟨1,0⟩ ⟨136,72⟩ ⟨6,-7⟩ 3))) (.leaf ⟨1,0⟩ ⟨116,0⟩ ⟨0,0⟩ 4))
private theorem c_15 : checkTwoVarTree true (-442368) (925696) (16384) (8192) (-1015808) (16384) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨120,8⟩ ⟨2,-61⟩ 4) .skip) (.leaf ⟨0,-1⟩ ⟨218,-72⟩ ⟨4,-28⟩ 2)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨106,18⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨138,-6⟩ ⟨-5,-64⟩ 4) (.leaf ⟨1,0⟩ ⟨136,0⟩ ⟨0,-13⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨136,4⟩ ⟨1,-64⟩ 4) (.leaf ⟨1,0⟩ ⟨136,16⟩ ⟨2,-4⟩ 3))))
private theorem c_16 : checkTwoVarTree true (-450560) (925696) (8192) (8192) (-1032192) (49152) (16384) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY2 (.leaf ⟨1,-1⟩ ⟨192,-56⟩ ⟨2,-8⟩ 5) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨152,54⟩ ⟨7,-23⟩ 3) (.leaf ⟨1,0⟩ ⟨134,18⟩ ⟨3,-10⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨132,16⟩ ⟨5,-19⟩ 6) (.leaf ⟨1,0⟩ ⟨148,32⟩ ⟨4,-12⟩ 3))))
private theorem c_17 : checkTwoVarTree true (-434176) (925696) (8192) (8192) (-1032192) (49152) (16384) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (-442368) (925696) (16384) (8192) (-1032192) (49152) (16384) (16384) t_18 = true := combine_splitX2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨140,16⟩ ⟨0,0⟩ 4)
private theorem c_19 : checkTwoVarTree true (-442368) (925696) (16384) (8192) (-999424) (49152) (16384) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX3 t_18 t_19
private theorem c_20 : checkTwoVarTree true (-442368) (925696) (16384) (8192) (-1015808) (49152) (32768) (16384) t_20 = true := combine_splitX3 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitY3 t_15 t_20
private theorem c_21 : checkTwoVarTree true (-442368) (925696) (16384) (8192) (-1015808) (32768) (32768) (32768) t_21 = true := combine_splitY3 (by decide) c_15 c_20
private def t_22 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨126,10⟩ ⟨1,-4⟩ 5) (.leaf ⟨1,0⟩ ⟨114,16⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨152,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨148,20⟩ ⟨4,-9⟩ 4) (.leaf ⟨1,0⟩ ⟨140,28⟩ ⟨3,-8⟩ 4)) (.leaf ⟨1,0⟩ ⟨158,0⟩ ⟨0,0⟩ 3)))
private theorem c_22 : checkTwoVarTree true (-442368) (942080) (16384) (8192) (-1015808) (32768) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (-442368) (933888) (16384) (16384) (-1015808) (32768) (32768) (32768) t_23 = true := combine_splitY2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,-1⟩ ⟨174,-48⟩ ⟨-2,-5⟩ 8) (.leaf ⟨1,-1⟩ ⟨186,-56⟩ ⟨-2,-5⟩ 3)) (.splitY2 .skip (.leaf ⟨1,-1⟩ ⟨184,-48⟩ ⟨-1,-7⟩ 4))) (.leaf ⟨104,32⟩ ⟨-2,-2⟩ ⟨-1,1⟩ 2))
private theorem c_24 : checkTwoVarTree true (-409600) (925696) (16384) (8192) (-1015808) (16384) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,-1⟩ ⟨178,-48⟩ ⟨2,-9⟩ 5) (.leaf ⟨1,-1⟩ ⟨206,-26⟩ ⟨4,-14⟩ 4)) (.leaf ⟨1,-1⟩ ⟨192,-56⟩ ⟨0,-6⟩ 3)) (.splitY2 .skip (.leaf ⟨1,-1⟩ ⟨184,-48⟩ ⟨2,-9⟩ 4))) (.leaf ⟨118,16⟩ ⟨0,0⟩ ⟨-1,1⟩ 3))
private theorem c_25 : checkTwoVarTree true (-409600) (925696) (16384) (8192) (-1015808) (49152) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (-409600) (925696) (16384) (8192) (-1015808) (32768) (32768) (32768) t_26 = true := combine_splitY3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,-1⟩ ⟨212,-56⟩ ⟨5,-23⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨112,42⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_27 : checkTwoVarTree true (-409600) (942080) (16384) (8192) (-1015808) (16384) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨122,32⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨98,20⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨0,-1⟩ ⟨218,-14⟩ ⟨9,-31⟩ 2))) (.leaf ⟨1,0⟩ ⟨96,8⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨130,0⟩ ⟨0,0⟩ 3))
private theorem c_28 : checkTwoVarTree true (-409600) (942080) (16384) (8192) (-1015808) (49152) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitY3 t_27 t_28
private theorem c_29 : checkTwoVarTree true (-409600) (942080) (16384) (8192) (-1015808) (32768) (32768) (32768) t_29 = true := combine_splitY3 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitY2 t_26 t_29
private theorem c_30 : checkTwoVarTree true (-409600) (933888) (16384) (16384) (-1015808) (32768) (32768) (32768) t_30 = true := combine_splitY2 (by decide) c_26 c_29
private def t_31 : TwoVarTree := .splitX2 t_23 t_30
private theorem c_31 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (-1015808) (32768) (32768) (32768) t_31 = true := combine_splitX2 (by decide) c_23 c_30
private def t_32 : TwoVarTree := (.leaf ⟨108,-28⟩ ⟨-2,0⟩ ⟨0,1⟩ 2)
private theorem c_32 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (-950272) (32768) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX3 t_31 t_32
private theorem c_33 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (-983040) (32768) (65536) (32768) t_33 = true := combine_splitX3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,-1⟩ ⟨218,-74⟩ ⟨3,-32⟩ 2)) (.splitX3 .skip (.leaf ⟨0,-1⟩ ⟨218,-48⟩ ⟨4,-39⟩ 2))) (.leaf ⟨0,-1⟩ ⟨218,-48⟩ ⟨3,-39⟩ 2)) (.leaf ⟨1,-1⟩ ⟨218,-8⟩ ⟨13,-24⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 4))
private theorem c_34 : checkTwoVarTree true (-442368) (925696) (16384) (8192) (-1015808) (81920) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,-1⟩ ⟨218,-82⟩ ⟨5,-31⟩ 2)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨76,0⟩ ⟨5,-32⟩ 3))) (.splitY3 (.leaf ⟨1,0⟩ ⟨102,16⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨92,8⟩ ⟨0,0⟩ 4))) (.splitY2 (.leaf ⟨0,-1⟩ ⟨216,-48⟩ ⟨3,-43⟩ 3) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨152,48⟩ ⟨6,-8⟩ 3)) (.leaf ⟨1,0⟩ ⟨92,12⟩ ⟨0,0⟩ 6))))
private theorem c_35 : checkTwoVarTree true (-442368) (925696) (16384) (8192) (-1032192) (114688) (16384) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨124,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨140,16⟩ ⟨0,0⟩ 3))
private theorem c_36 : checkTwoVarTree true (-442368) (925696) (16384) (8192) (-999424) (114688) (16384) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX3 t_35 t_36
private theorem c_37 : checkTwoVarTree true (-442368) (925696) (16384) (8192) (-1015808) (114688) (32768) (16384) t_37 = true := combine_splitX3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .splitY3 t_34 t_37
private theorem c_38 : checkTwoVarTree true (-442368) (925696) (16384) (8192) (-1015808) (98304) (32768) (32768) t_38 = true := combine_splitY3 (by decide) c_34 c_37
private def t_39 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨178,56⟩ ⟨9,-12⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨134,18⟩ ⟨4,-10⟩ 4) (.leaf ⟨1,0⟩ ⟨148,16⟩ ⟨4,-12⟩ 3))) (.leaf ⟨1,0⟩ ⟨160,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨172,32⟩ ⟨9,-12⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨154,40⟩ ⟨8,-12⟩ 3) (.leaf ⟨1,0⟩ ⟨130,12⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨164,0⟩ ⟨0,0⟩ 3)))
private theorem c_39 : checkTwoVarTree true (-442368) (942080) (16384) (8192) (-1015808) (98304) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (-442368) (933888) (16384) (16384) (-1015808) (98304) (32768) (32768) t_40 = true := combine_splitY2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨1,-1⟩ ⟨192,-64⟩ ⟨0,-6⟩ 3) (.leaf ⟨0,-1⟩ ⟨218,-12⟩ ⟨13,-30⟩ 2)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨88,4⟩ ⟨0,0⟩ 7)))) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨136,58⟩ ⟨7,-7⟩ 3) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨100,16⟩ ⟨0,0⟩ 3))))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 6))
private theorem c_41 : checkTwoVarTree true (-409600) (925696) (16384) (8192) (-1015808) (81920) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨128,36⟩ ⟨6,-7⟩ 4) .skip)) (.splitX2 (.leaf ⟨0,-1⟩ ⟨218,-8⟩ ⟨4,-51⟩ 3) .skip)) (.splitX2 (.leaf ⟨1,0⟩ ⟨132,0⟩ ⟨4,-12⟩ 5) (.leaf ⟨0,-1⟩ ⟨218,-54⟩ ⟨7,-25⟩ 3)))
private theorem c_42 : checkTwoVarTree true (-409600) (925696) (16384) (8192) (-1015808) (114688) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitY3 t_41 t_42
private theorem c_43 : checkTwoVarTree true (-409600) (925696) (16384) (8192) (-1015808) (98304) (32768) (32768) t_43 = true := combine_splitY3 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,-1⟩ ⟨218,-10⟩ ⟨9,-38⟩ 3) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,-1⟩ ⟨214,-30⟩ ⟨10,-27⟩ 2)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨122,28⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨174,20⟩ ⟨2,-6⟩ 3))
private theorem c_44 : checkTwoVarTree true (-409600) (942080) (16384) (8192) (-1015808) (81920) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,-1⟩ ⟨218,-18⟩ ⟨11,-38⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨108,24⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨104,8⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨104,8⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨130,0⟩ ⟨0,0⟩ 4))
private theorem c_45 : checkTwoVarTree true (-409600) (942080) (16384) (8192) (-1015808) (114688) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY3 t_44 t_45
private theorem c_46 : checkTwoVarTree true (-409600) (942080) (16384) (8192) (-1015808) (98304) (32768) (32768) t_46 = true := combine_splitY3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitY2 t_43 t_46
private theorem c_47 : checkTwoVarTree true (-409600) (933888) (16384) (16384) (-1015808) (98304) (32768) (32768) t_47 = true := combine_splitY2 (by decide) c_43 c_46
private def t_48 : TwoVarTree := .splitX2 t_40 t_47
private theorem c_48 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (-1015808) (98304) (32768) (32768) t_48 = true := combine_splitX2 (by decide) c_40 c_47
private def t_49 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 2)
private theorem c_49 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (-950272) (98304) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (-983040) (98304) (65536) (32768) t_50 = true := combine_splitX3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitY3 t_33 t_50
private theorem c_51 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (-983040) (65536) (65536) (65536) t_51 = true := combine_splitY3 (by decide) c_33 c_50
private def t_52 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨144,16⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨200,-16⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) .skip)
private theorem c_52 : checkTwoVarTree true (-442368) (966656) (16384) (16384) (-1015808) (32768) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,16⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨186,50⟩ ⟨4,-13⟩ 3)) (.leaf ⟨1,0⟩ ⟨174,-16⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨128,16⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨176,-16⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨164,0⟩ ⟨0,0⟩ 4))
private theorem c_53 : checkTwoVarTree true (-409600) (966656) (16384) (16384) (-1015808) (32768) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitX2 t_52 t_53
private theorem c_54 : checkTwoVarTree true (-425984) (966656) (32768) (16384) (-1015808) (32768) (32768) (32768) t_54 = true := combine_splitX2 (by decide) c_52 c_53
private def t_55 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)
private theorem c_55 : checkTwoVarTree true (-425984) (966656) (32768) (16384) (-950272) (32768) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitX3 t_54 t_55
private theorem c_56 : checkTwoVarTree true (-425984) (966656) (32768) (16384) (-983040) (32768) (65536) (32768) t_56 = true := combine_splitX3 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) .skip) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,-1⟩ ⟨218,-10⟩ ⟨8,-37⟩ 3) (.leaf ⟨1,0⟩ ⟨166,-16⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨0,-1⟩ ⟨218,-12⟩ ⟨9,-40⟩ 3) (.leaf ⟨1,0⟩ ⟨156,-16⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨190,10⟩ ⟨0,0⟩ 4))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 2))
private theorem c_57 : checkTwoVarTree true (-425984) (966656) (32768) (16384) (-983040) (98304) (65536) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY3 t_56 t_57
private theorem c_58 : checkTwoVarTree true (-425984) (966656) (32768) (16384) (-983040) (65536) (65536) (65536) t_58 = true := combine_splitY3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitY2 t_51 t_58
private theorem c_59 : checkTwoVarTree true (-425984) (950272) (32768) (32768) (-983040) (65536) (65536) (65536) t_59 = true := combine_splitY2 (by decide) c_51 c_58
private def t_60 : TwoVarTree := .splitX2 t_14 t_59
private theorem c_60 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (-983040) (65536) (65536) (65536) t_60 = true := combine_splitX2 (by decide) c_14 c_59
private def t_61 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_61 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (-851968) (65536) (65536) (65536) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX3 t_60 t_61
private theorem c_62 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (-917504) (65536) (131072) (65536) t_62 = true := combine_splitX3 (by decide) c_60 c_61
private def t_63 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨160,16⟩ ⟨8,-11⟩ 5) (.leaf ⟨1,0⟩ ⟨142,-16⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨136,0⟩ ⟨8,-11⟩ 4)) (.leaf ⟨1,0⟩ ⟨146,-16⟩ ⟨0,0⟩ 3))) .skip)
private theorem c_63 : checkTwoVarTree true (-507904) (933888) (16384) (16384) (-1015808) (163840) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨164,38⟩ ⟨12,-21⟩ 3) (.leaf ⟨1,0⟩ ⟨146,20⟩ ⟨9,-11⟩ 3)) (.leaf ⟨1,0⟩ ⟨174,52⟩ ⟨13,-22⟩ 4)) (.leaf ⟨1,0⟩ ⟨138,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨160,36⟩ ⟨15,-18⟩ 3) (.leaf ⟨1,0⟩ ⟨126,0⟩ ⟨7,-11⟩ 3)) (.leaf ⟨1,0⟩ ⟨166,40⟩ ⟨13,-22⟩ 4)) (.leaf ⟨1,0⟩ ⟨186,24⟩ ⟨6,-7⟩ 4)))
private theorem c_64 : checkTwoVarTree true (-475136) (925696) (16384) (8192) (-1015808) (163840) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨138,8⟩ ⟨3,-4⟩ 3)) (.leaf ⟨1,0⟩ ⟨196,-16⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨138,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨122,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨188,-14⟩ ⟨0,0⟩ 3)))
private theorem c_65 : checkTwoVarTree true (-475136) (942080) (16384) (8192) (-1015808) (163840) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitY2 t_64 t_65
private theorem c_66 : checkTwoVarTree true (-475136) (933888) (16384) (16384) (-1015808) (163840) (32768) (32768) t_66 = true := combine_splitY2 (by decide) c_64 c_65
private def t_67 : TwoVarTree := .splitX2 t_63 t_66
private theorem c_67 : checkTwoVarTree true (-491520) (933888) (32768) (16384) (-1015808) (163840) (32768) (32768) t_67 = true := combine_splitX2 (by decide) c_63 c_66
private def t_68 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-15⟩ 4) (.leaf ⟨1,0⟩ ⟨214,-68⟩ ⟨0,0⟩ 4))
private theorem c_68 : checkTwoVarTree true (-491520) (933888) (32768) (16384) (-950272) (163840) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitX3 t_67 t_68
private theorem c_69 : checkTwoVarTree true (-491520) (933888) (32768) (16384) (-983040) (163840) (65536) (32768) t_69 = true := combine_splitX3 (by decide) c_67 c_68
private def t_70 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨21,-39⟩ 6) (.leaf ⟨1,0⟩ ⟨148,-16⟩ ⟨0,0⟩ 4)) (.splitX3 (.leaf ⟨1,0⟩ ⟨174,2⟩ ⟨9,-11⟩ 5) (.leaf ⟨1,0⟩ ⟨168,-16⟩ ⟨9,-11⟩ 4))) .skip)
private theorem c_70 : checkTwoVarTree true (-507904) (933888) (16384) (16384) (-1015808) (229376) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨132,4⟩ ⟨10,-11⟩ 4) (.leaf ⟨1,0⟩ ⟨160,32⟩ ⟨15,-21⟩ 3)) (.splitX2 (.leaf ⟨1,0⟩ ⟨144,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨146,4⟩ ⟨9,-12⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨148,4⟩ ⟨15,-18⟩ 3) (.leaf ⟨1,0⟩ ⟨128,2⟩ ⟨12,-19⟩ 5)) (.splitX2 (.leaf ⟨1,0⟩ ⟨194,26⟩ ⟨15,-15⟩ 3) (.leaf ⟨1,0⟩ ⟨134,0⟩ ⟨8,-11⟩ 4))))
private theorem c_71 : checkTwoVarTree true (-475136) (925696) (16384) (8192) (-1015808) (229376) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨140,0⟩ ⟨0,0⟩ 7) (.leaf ⟨1,0⟩ ⟨156,-16⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6))
private theorem c_72 : checkTwoVarTree true (-475136) (942080) (16384) (8192) (-1015808) (229376) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (-475136) (933888) (16384) (16384) (-1015808) (229376) (32768) (32768) t_73 = true := combine_splitY2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitX2 t_70 t_73
private theorem c_74 : checkTwoVarTree true (-491520) (933888) (32768) (16384) (-1015808) (229376) (32768) (32768) t_74 = true := combine_splitX2 (by decide) c_70 c_73
private def t_75 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨140,0⟩ ⟨7,-12⟩ 5) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_75 : checkTwoVarTree true (-491520) (933888) (32768) (16384) (-950272) (229376) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX3 t_74 t_75
private theorem c_76 : checkTwoVarTree true (-491520) (933888) (32768) (16384) (-983040) (229376) (65536) (32768) t_76 = true := combine_splitX3 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .splitY3 t_69 t_76
private theorem c_77 : checkTwoVarTree true (-491520) (933888) (32768) (16384) (-983040) (196608) (65536) (65536) t_77 = true := combine_splitY3 (by decide) c_69 c_76
private def t_78 : TwoVarTree := .skip
private theorem c_78 : checkTwoVarTree true (-491520) (966656) (32768) (16384) (-983040) (196608) (65536) (65536) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitY2 t_77 t_78
private theorem c_79 : checkTwoVarTree true (-491520) (950272) (32768) (32768) (-983040) (196608) (65536) (65536) t_79 = true := combine_splitY2 (by decide) c_77 c_78
private def t_80 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨96,12⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨72,6⟩ ⟨7,-31⟩ 4))) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨94,10⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨108,4⟩ ⟨4,-8⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨148,20⟩ ⟨7,-16⟩ 2)))) (.leaf ⟨0,-1⟩ ⟨218,-48⟩ ⟨7,-44⟩ 3)) (.splitX2 (.leaf ⟨1,0⟩ ⟨116,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨132,8⟩ ⟨0,0⟩ 4)))
private theorem c_80 : checkTwoVarTree true (-442368) (925696) (16384) (8192) (-1015808) (147456) (32768) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨144,4⟩ ⟨16,-61⟩ 5)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨142,2⟩ ⟨18,-61⟩ 4))) (.leaf ⟨1,0⟩ ⟨128,24⟩ ⟨6,-7⟩ 3)) (.leaf ⟨0,-1⟩ ⟨218,-38⟩ ⟨13,-48⟩ 3)) (.splitX2 (.leaf ⟨1,0⟩ ⟨150,8⟩ ⟨7,-12⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨112,0⟩ ⟨4,-12⟩ 4) (.leaf ⟨1,0⟩ ⟨126,4⟩ ⟨0,0⟩ 3))))
private theorem c_81 : checkTwoVarTree true (-442368) (925696) (16384) (8192) (-1015808) (180224) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitY3 t_80 t_81
private theorem c_82 : checkTwoVarTree true (-442368) (925696) (16384) (8192) (-1015808) (163840) (32768) (32768) t_82 = true := combine_splitY3 (by decide) c_80 c_81
private def t_83 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,8⟩ ⟨2,-4⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨110,0⟩ ⟨3,-12⟩ 4) (.leaf ⟨1,0⟩ ⟨152,16⟩ ⟨7,-10⟩ 3))) (.leaf ⟨1,0⟩ ⟨138,-16⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨132,0⟩ ⟨3,-12⟩ 4) (.leaf ⟨1,0⟩ ⟨140,8⟩ ⟨6,-12⟩ 5)) (.leaf ⟨1,0⟩ ⟨148,-12⟩ ⟨0,0⟩ 5)))
private theorem c_83 : checkTwoVarTree true (-442368) (942080) (16384) (8192) (-1015808) (163840) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitY2 t_82 t_83
private theorem c_84 : checkTwoVarTree true (-442368) (933888) (16384) (16384) (-1015808) (163840) (32768) (32768) t_84 = true := combine_splitY2 (by decide) c_82 c_83
private def t_85 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,-1⟩ ⟨214,-36⟩ ⟨9,-43⟩ 5) .skip) (.leaf ⟨0,-1⟩ ⟨218,8⟩ ⟨13,-39⟩ 4)) (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨0,-1⟩ ⟨218,-70⟩ ⟨8,-31⟩ 3) (.leaf ⟨1,0⟩ ⟨140,8⟩ ⟨5,-12⟩ 3)) (.leaf ⟨0,-1⟩ ⟨218,-6⟩ ⟨14,-37⟩ 3))))
private theorem c_85 : checkTwoVarTree true (-409600) (925696) (16384) (8192) (-1015808) (163840) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨128,16⟩ ⟨6,-11⟩ 4) (.leaf ⟨1,0⟩ ⟨124,8⟩ ⟨2,-4⟩ 3)) (.splitY2 (.leaf ⟨1,0⟩ ⟨122,36⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨112,0⟩ ⟨3,-11⟩ 5))) (.leaf ⟨1,0⟩ ⟨130,0⟩ ⟨0,0⟩ 6))
private theorem c_86 : checkTwoVarTree true (-409600) (942080) (16384) (8192) (-1015808) (147456) (32768) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨128,4⟩ ⟨5,-16⟩ 5) (.leaf ⟨1,0⟩ ⟨112,2⟩ ⟨5,-14⟩ 4)) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨5,-11⟩ 3)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨116,4⟩ ⟨4,-9⟩ 4))) (.splitX2 (.leaf ⟨1,0⟩ ⟨136,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨142,16⟩ ⟨0,0⟩ 3)))
private theorem c_87 : checkTwoVarTree true (-409600) (942080) (16384) (8192) (-1015808) (180224) (32768) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitY3 t_86 t_87
private theorem c_88 : checkTwoVarTree true (-409600) (942080) (16384) (8192) (-1015808) (163840) (32768) (32768) t_88 = true := combine_splitY3 (by decide) c_86 c_87
private def t_89 : TwoVarTree := .splitY2 t_85 t_88
private theorem c_89 : checkTwoVarTree true (-409600) (933888) (16384) (16384) (-1015808) (163840) (32768) (32768) t_89 = true := combine_splitY2 (by decide) c_85 c_88
private def t_90 : TwoVarTree := .splitX2 t_84 t_89
private theorem c_90 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (-1015808) (163840) (32768) (32768) t_90 = true := combine_splitX2 (by decide) c_84 c_89
private def t_91 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_91 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (-950272) (163840) (32768) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitX3 t_90 t_91
private theorem c_92 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (-983040) (163840) (65536) (32768) t_92 = true := combine_splitX3 (by decide) c_90 c_91
private def t_93 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨162,48⟩ ⟨16,-15⟩ 3)) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨122,2⟩ ⟨8,-10⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨164,22⟩ ⟨8,-22⟩ 4) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨3,-12⟩ 3)))) (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨136,16⟩ ⟨10,-14⟩ 3) (.leaf ⟨1,0⟩ ⟨130,0⟩ ⟨7,-13⟩ 3)) (.splitY2 (.leaf ⟨1,0⟩ ⟨170,56⟩ ⟨16,-20⟩ 3) (.leaf ⟨1,0⟩ ⟨186,48⟩ ⟨15,-18⟩ 3)))))
private theorem c_93 : checkTwoVarTree true (-442368) (925696) (16384) (8192) (-1015808) (229376) (32768) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨192,40⟩ ⟨12,-12⟩ 3) (.leaf ⟨1,0⟩ ⟨126,0⟩ ⟨3,-12⟩ 5)) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨186,20⟩ ⟨15,-22⟩ 3) (.leaf ⟨1,0⟩ ⟨130,0⟩ ⟨7,-15⟩ 4)) (.splitX2 (.leaf ⟨1,0⟩ ⟨156,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨154,4⟩ ⟨0,0⟩ 4))))
private theorem c_94 : checkTwoVarTree true (-442368) (942080) (16384) (8192) (-1015808) (229376) (32768) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitY2 t_93 t_94
private theorem c_95 : checkTwoVarTree true (-442368) (933888) (16384) (16384) (-1015808) (229376) (32768) (32768) t_95 = true := combine_splitY2 (by decide) c_93 c_94
private def t_96 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨146,40⟩ ⟨11,-10⟩ 4) (.leaf ⟨1,0⟩ ⟨124,0⟩ ⟨2,-12⟩ 5)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨132,36⟩ ⟨10,-10⟩ 4) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨138,18⟩ ⟨9,-11⟩ 3))) (.splitY3 (.leaf ⟨1,0⟩ ⟨124,8⟩ ⟨7,-11⟩ 4) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨136,0⟩ ⟨5,-12⟩ 3))))))
private theorem c_96 : checkTwoVarTree true (-409600) (925696) (16384) (8192) (-1015808) (212992) (32768) (16384) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨130,0⟩ ⟨3,-12⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨122,0⟩ ⟨5,-14⟩ 3))) (.leaf ⟨0,-1⟩ ⟨218,-82⟩ ⟨8,-37⟩ 3)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨130,10⟩ ⟨8,-11⟩ 3)) .skip) (.splitY3 (.leaf ⟨1,0⟩ ⟨130,16⟩ ⟨9,-11⟩ 5) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨132,0⟩ ⟨8,-11⟩ 3))))))
private theorem c_97 : checkTwoVarTree true (-409600) (925696) (16384) (8192) (-1015808) (245760) (32768) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitY3 t_96 t_97
private theorem c_98 : checkTwoVarTree true (-409600) (925696) (16384) (8192) (-1015808) (229376) (32768) (32768) t_98 = true := combine_splitY3 (by decide) c_96 c_97
private def t_99 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨130,2⟩ ⟨7,-10⟩ 3)) (.leaf ⟨1,0⟩ ⟨148,44⟩ ⟨14,-14⟩ 5)) (.splitX2 (.leaf ⟨1,0⟩ ⟨136,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨134,4⟩ ⟨5,-8⟩ 4))) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨152,14⟩ ⟨8,-9⟩ 3)) .skip) (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨154,16⟩ ⟨8,-9⟩ 3) (.leaf ⟨1,0⟩ ⟨144,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨146,12⟩ ⟨8,-15⟩ 5))))
private theorem c_99 : checkTwoVarTree true (-409600) (942080) (16384) (8192) (-1015808) (229376) (32768) (32768) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitY2 t_98 t_99
private theorem c_100 : checkTwoVarTree true (-409600) (933888) (16384) (16384) (-1015808) (229376) (32768) (32768) t_100 = true := combine_splitY2 (by decide) c_98 c_99
private def t_101 : TwoVarTree := .splitX2 t_95 t_100
private theorem c_101 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (-1015808) (229376) (32768) (32768) t_101 = true := combine_splitX2 (by decide) c_95 c_100
private def t_102 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨1,0⟩ ⟨210,-16⟩ ⟨1,-4⟩ 4)))
private theorem c_102 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (-950272) (229376) (32768) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitX3 t_101 t_102
private theorem c_103 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (-983040) (229376) (65536) (32768) t_103 = true := combine_splitX3 (by decide) c_101 c_102
private def t_104 : TwoVarTree := .splitY3 t_92 t_103
private theorem c_104 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (-983040) (196608) (65536) (65536) t_104 = true := combine_splitY3 (by decide) c_92 c_103
private def t_105 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) .skip) (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨136,0⟩ ⟨3,-12⟩ 4)) (.leaf ⟨1,0⟩ ⟨148,-16⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨134,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨184,54⟩ ⟨8,-12⟩ 3)) (.leaf ⟨1,0⟩ ⟨142,-16⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨150,-16⟩ ⟨0,0⟩ 6)))
private theorem c_105 : checkTwoVarTree true (-425984) (966656) (32768) (16384) (-1015808) (163840) (32768) (32768) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨212,-90⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨218,-90⟩ ⟨0,0⟩ 3))
private theorem c_106 : checkTwoVarTree true (-425984) (966656) (32768) (16384) (-950272) (163840) (32768) (32768) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitX3 t_105 t_106
private theorem c_107 : checkTwoVarTree true (-425984) (966656) (32768) (16384) (-983040) (163840) (65536) (32768) t_107 = true := combine_splitX3 (by decide) c_105 c_106
private def t_108 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip) (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨148,4⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨204,26⟩ ⟨5,-7⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨162,0⟩ ⟨9,-12⟩ 3) (.leaf ⟨1,0⟩ ⟨194,44⟩ ⟨15,-21⟩ 3)) (.leaf ⟨1,0⟩ ⟨160,0⟩ ⟨0,0⟩ 5))) (.leaf ⟨1,0⟩ ⟨170,-16⟩ ⟨0,0⟩ 6)))
private theorem c_108 : checkTwoVarTree true (-425984) (966656) (32768) (16384) (-1015808) (229376) (32768) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨214,-90⟩ ⟨0,0⟩ 5))
private theorem c_109 : checkTwoVarTree true (-425984) (966656) (32768) (16384) (-950272) (229376) (32768) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitX3 t_108 t_109
private theorem c_110 : checkTwoVarTree true (-425984) (966656) (32768) (16384) (-983040) (229376) (65536) (32768) t_110 = true := combine_splitX3 (by decide) c_108 c_109
private def t_111 : TwoVarTree := .splitY3 t_107 t_110
private theorem c_111 : checkTwoVarTree true (-425984) (966656) (32768) (16384) (-983040) (196608) (65536) (65536) t_111 = true := combine_splitY3 (by decide) c_107 c_110
private def t_112 : TwoVarTree := .splitY2 t_104 t_111
private theorem c_112 : checkTwoVarTree true (-425984) (950272) (32768) (32768) (-983040) (196608) (65536) (65536) t_112 = true := combine_splitY2 (by decide) c_104 c_111
private def t_113 : TwoVarTree := .splitX2 t_79 t_112
private theorem c_113 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (-983040) (196608) (65536) (65536) t_113 = true := combine_splitX2 (by decide) c_79 c_112
private def t_114 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_114 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (-851968) (196608) (65536) (65536) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := .splitX3 t_113 t_114
private theorem c_115 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (-917504) (196608) (131072) (65536) t_115 = true := combine_splitX3 (by decide) c_113 c_114
private def t_116 : TwoVarTree := .splitY3 t_62 t_115
private theorem c_116 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (-917504) (131072) (131072) (131072) t_116 = true := combine_splitY3 (by decide) c_62 c_115
private def t_117 : TwoVarTree := .skip
private theorem c_117 : checkTwoVarTree true (-458752) (1015808) (65536) (32768) (-917504) (131072) (131072) (131072) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := .splitY2 t_116 t_117
private theorem c_118 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (-917504) (131072) (131072) (131072) t_118 = true := combine_splitY2 (by decide) c_116 c_117

def s3_tree_60 : TwoVarTree := t_118
theorem s3_cert_60 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (-917504) (131072) (131072) (131072) s3_tree_60 = true := c_118

end DualSmale
