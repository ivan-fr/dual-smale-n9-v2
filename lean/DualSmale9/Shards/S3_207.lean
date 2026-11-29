import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨156,-12⟩ ⟨-1,-6⟩ 7)) (.splitY3 (.splitY2 (.splitX3 .skip (.leaf ⟨2,5⟩ ⟨200,6⟩ ⟨0,-2⟩ 8)) (.leaf ⟨2,3⟩ ⟨130,-18⟩ ⟨0,-1⟩ 4)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨2,3⟩ ⟨146,-18⟩ ⟨0,-1⟩ 3))))))
private theorem c_0 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-901120) (409600) (16384) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨152,0⟩ ⟨1,-1⟩ 3))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨138,0⟩ ⟨1,-1⟩ 4)))) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨126,-6⟩ ⟨0,-2⟩ 2) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨1,-24⟩ 6)))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨82,-2⟩ ⟨-1,-2⟩ 4)))))
private theorem c_1 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-868352) (409600) (16384) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨152,0⟩ ⟨1,-1⟩ 5) (.leaf ⟨1,3⟩ ⟨170,-2⟩ ⟨0,-1⟩ 5)) (.splitY2 (.leaf ⟨1,1⟩ ⟨196,16⟩ ⟨1,-2⟩ 5) (.leaf ⟨1,2⟩ ⟨154,-14⟩ ⟨0,-1⟩ 3)))
private theorem c_2 : checkTwoVarTree true (32768) (966656) (32768) (16384) (-868352) (409600) (16384) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-868352) (409600) (16384) (16384) t_3 = true := combine_splitY2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitX3 t_0 t_3
private theorem c_4 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-884736) (409600) (32768) (16384) t_4 = true := combine_splitX3 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨150,0⟩ ⟨1,-1⟩ 4))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨2,3⟩ ⟨218,-10⟩ ⟨0,-2⟩ 3))) .skip)))
private theorem c_5 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-901120) (442368) (16384) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨2,3⟩ ⟨202,-2⟩ ⟨0,-3⟩ 4))) .skip)) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨2,3⟩ ⟨142,-4⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,1⟩ ⟨134,0⟩ ⟨0,-2⟩ 4)) (.splitX2 (.leaf ⟨1,2⟩ ⟨134,-2⟩ ⟨0,-1⟩ 3) (.leaf ⟨2,3⟩ ⟨144,-40⟩ ⟨0,-1⟩ 5))) (.splitY2 (.leaf ⟨2,3⟩ ⟨190,-2⟩ ⟨0,-2⟩ 5) (.leaf ⟨1,1⟩ ⟨178,-14⟩ ⟨0,-2⟩ 4))))
private theorem c_6 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-868352) (442368) (16384) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX3 t_5 t_6
private theorem c_7 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-884736) (442368) (32768) (16384) t_7 = true := combine_splitX3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitY3 t_4 t_7
private theorem c_8 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-884736) (425984) (32768) (32768) t_8 = true := combine_splitY3 (by decide) c_4 c_7
private def t_9 : TwoVarTree := .skip
private theorem c_9 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-901120) (409600) (16384) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 .skip (.leaf ⟨1,2⟩ ⟨170,-8⟩ ⟨-2,-5⟩ 6)) (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨160,12⟩ ⟨-1,-7⟩ 2) (.leaf ⟨3,7⟩ ⟨158,-28⟩ ⟨0,-1⟩ 4)) (.splitY2 (.splitX3 .skip (.leaf ⟨2,5⟩ ⟨150,-34⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨72,0⟩ ⟨-1,-12⟩ 6)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨3,7⟩ ⟨162,-32⟩ ⟨0,-1⟩ 7) (.leaf ⟨0,0⟩ ⟨72,0⟩ ⟨-1,-12⟩ 5)))))
private theorem c_10 : checkTwoVarTree true (81920) (966656) (16384) (16384) (-901120) (409600) (16384) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨204,68⟩ ⟨1,-4⟩ 3)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨144,4⟩ ⟨0,-6⟩ 2))) (.splitX3 .skip (.leaf ⟨0,2⟩ ⟨89,25⟩ ⟨1,-1⟩ 6))) (.leaf ⟨0,3⟩ ⟨186,90⟩ ⟨2,0⟩ 4))
private theorem c_11 : checkTwoVarTree true (114688) (966656) (16384) (16384) (-901120) (409600) (16384) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-901120) (409600) (16384) (16384) t_12 = true := combine_splitX2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitY2 t_9 t_12
private theorem c_13 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-901120) (409600) (16384) (16384) t_13 = true := combine_splitY2 (by decide) c_9 c_12
private def t_14 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨204,20⟩ ⟨-3,-15⟩ 5))) (.splitX2 (.leaf ⟨1,1⟩ ⟨176,8⟩ ⟨-1,-7⟩ 3) (.splitY2 (.leaf ⟨4,7⟩ ⟨160,-34⟩ ⟨1,-1⟩ 3) (.splitX3 (.leaf ⟨4,7⟩ ⟨136,-42⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,1⟩ ⟨214,24⟩ ⟨0,-2⟩ 2)))))
private theorem c_14 : checkTwoVarTree true (81920) (933888) (16384) (16384) (-868352) (401408) (16384) (8192) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.leaf ⟨1,3⟩ ⟨192,28⟩ ⟨0,-3⟩ 3) (.leaf ⟨3,8⟩ ⟨146,-18⟩ ⟨0,-1⟩ 4)) (.splitY2 (.leaf ⟨4,7⟩ ⟨132,-40⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,1⟩ ⟨208,16⟩ ⟨-1,-4⟩ 2)))))
private theorem c_15 : checkTwoVarTree true (81920) (933888) (16384) (16384) (-868352) (417792) (16384) (8192) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY3 t_14 t_15
private theorem c_16 : checkTwoVarTree true (81920) (933888) (16384) (16384) (-868352) (409600) (16384) (16384) t_16 = true := combine_splitY3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨206,54⟩ ⟨0,-9⟩ 3) (.leaf ⟨1,1⟩ ⟨206,38⟩ ⟨-1,-9⟩ 7))) (.leaf ⟨2,3⟩ ⟨176,-2⟩ ⟨1,-1⟩ 3)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨210,64⟩ ⟨1,-2⟩ 3))))
private theorem c_17 : checkTwoVarTree true (114688) (933888) (16384) (16384) (-868352) (409600) (16384) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-868352) (409600) (16384) (16384) t_18 = true := combine_splitX2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨212,32⟩ ⟨0,-4⟩ 4) (.leaf ⟨3,8⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨0,3⟩ ⟨154,30⟩ ⟨1,-1⟩ 8))
private theorem c_19 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-868352) (409600) (16384) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-868352) (409600) (16384) (16384) t_20 = true := combine_splitY2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitX3 t_13 t_20
private theorem c_21 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-884736) (409600) (32768) (16384) t_21 = true := combine_splitX3 (by decide) c_13 c_20
private def t_22 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨168,16⟩ ⟨1,-7⟩ 3) (.splitY2 .skip (.leaf ⟨3,7⟩ ⟨162,-44⟩ ⟨0,-1⟩ 6))))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨184,30⟩ ⟨1,-12⟩ 3))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨88,56⟩ ⟨1,-2⟩ 4))))))
private theorem c_22 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-901120) (442368) (16384) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨186,32⟩ ⟨0,-7⟩ 4))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨200,56⟩ ⟨1,-4⟩ 4))) .skip)) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨144,32⟩ ⟨1,-7⟩ 3) (.leaf ⟨1,2⟩ ⟨162,-2⟩ ⟨-1,-3⟩ 3)) (.leaf ⟨1,0⟩ ⟨184,56⟩ ⟨0,-12⟩ 4)) (.splitY2 (.leaf ⟨1,1⟩ ⟨192,76⟩ ⟨2,-3⟩ 5) (.leaf ⟨0,1⟩ ⟨126,90⟩ ⟨1,-2⟩ 3))))
private theorem c_23 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-868352) (442368) (16384) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX3 t_22 t_23
private theorem c_24 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-884736) (442368) (32768) (16384) t_24 = true := combine_splitX3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitY3 t_21 t_24
private theorem c_25 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-884736) (425984) (32768) (32768) t_25 = true := combine_splitY3 (by decide) c_21 c_24
private def t_26 : TwoVarTree := .splitX2 t_8 t_25
private theorem c_26 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-884736) (425984) (32768) (32768) t_26 = true := combine_splitX2 (by decide) c_8 c_25
private def t_27 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,-13⟩ ⟨0,0⟩ 3) (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨142,6⟩ ⟨0,-3⟩ 6) (.splitX2 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨176,60⟩ ⟨2,-5⟩ 3)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨136,0⟩ ⟨1,-2⟩ 3)))) (.leaf ⟨64,0⟩ ⟨0,-7⟩ ⟨0,0⟩ 2))) (.leaf ⟨1,1⟩ ⟨122,0⟩ ⟨1,-1⟩ 7))
private theorem c_27 : checkTwoVarTree true (16384) (933888) (16384) (16384) (-819200) (425984) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨2,-27⟩ ⟨0,0⟩ 3) (.splitX3 (.splitY3 (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨64,0⟩ ⟨1,-14⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,1⟩ ⟨138,6⟩ ⟨1,-2⟩ 3)) (.splitY2 (.leaf ⟨1,1⟩ ⟨174,58⟩ ⟨3,-6⟩ 3) (.splitX3 .skip (.leaf ⟨3,8⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))) (.splitX3 .skip (.leaf ⟨1,2⟩ ⟨130,2⟩ ⟨0,-3⟩ 5))) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,1⟩ ⟨154,50⟩ ⟨1,-2⟩ 2))))
private theorem c_28 : checkTwoVarTree true (49152) (925696) (16384) (8192) (-819200) (425984) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.leaf ⟨1,1⟩ ⟨154,54⟩ ⟨1,-2⟩ 4)
private theorem c_29 : checkTwoVarTree true (49152) (942080) (16384) (8192) (-819200) (425984) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (49152) (933888) (16384) (16384) (-819200) (425984) (32768) (32768) t_30 = true := combine_splitY2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitX2 t_27 t_30
private theorem c_31 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-819200) (425984) (32768) (32768) t_31 = true := combine_splitX2 (by decide) c_27 c_30
private def t_32 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨202,-18⟩ ⟨-1,-2⟩ 3) (.leaf ⟨1,1⟩ ⟨208,-36⟩ ⟨1,-4⟩ 5)) (.leaf ⟨1,1⟩ ⟨194,-44⟩ ⟨0,-2⟩ 3)) (.splitY2 (.leaf ⟨2,3⟩ ⟨218,-42⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨110,-86⟩ ⟨-2,0⟩ 5)))
private theorem c_32 : checkTwoVarTree true (32768) (966656) (32768) (16384) (-819200) (425984) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-819200) (425984) (32768) (32768) t_33 = true := combine_splitY2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨-5,-12⟩ ⟨0,0⟩ 2) (.leaf ⟨1,3⟩ ⟨218,44⟩ ⟨-1,-5⟩ 4)) (.leaf ⟨128,0⟩ ⟨-5,-13⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitX2 (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨158,54⟩ ⟨1,-3⟩ 2) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨216,56⟩ ⟨1,-2⟩ 2))) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨-5,-12⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,1⟩ ⟨160,8⟩ ⟨-1,-7⟩ 4)) (.leaf ⟨1,3⟩ ⟨218,-16⟩ ⟨0,-3⟩ 5)))
private theorem c_34 : checkTwoVarTree true (81920) (925696) (16384) (8192) (-819200) (425984) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨218,28⟩ ⟨0,-2⟩ 3) (.leaf ⟨0,1⟩ ⟨218,80⟩ ⟨-1,-3⟩ 3)) (.splitX3 (.leaf ⟨1,1⟩ ⟨204,34⟩ ⟨0,-4⟩ 4) (.leaf ⟨0,1⟩ ⟨154,72⟩ ⟨1,-1⟩ 3)))
private theorem c_35 : checkTwoVarTree true (81920) (942080) (16384) (8192) (-819200) (425984) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitY2 t_34 t_35
private theorem c_36 : checkTwoVarTree true (81920) (933888) (16384) (16384) (-819200) (425984) (32768) (32768) t_36 = true := combine_splitY2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,3⟩ ⟨170,86⟩ ⟨1,-3⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨142,-16⟩ ⟨-1,-5⟩ 3) (.leaf ⟨1,1⟩ ⟨176,66⟩ ⟨1,-4⟩ 3)) (.leaf ⟨0,3⟩ ⟨190,68⟩ ⟨-1,-7⟩ 3))) (.leaf ⟨3,9⟩ ⟨146,-14⟩ ⟨0,-2⟩ 5))
private theorem c_37 : checkTwoVarTree true (114688) (933888) (16384) (16384) (-819200) (425984) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-819200) (425984) (32768) (32768) t_38 = true := combine_splitX2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitX2 (.leaf ⟨0,3⟩ ⟨218,78⟩ ⟨2,-1⟩ 5) (.splitY2 (.splitY3 (.leaf ⟨3,7⟩ ⟨214,-86⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨204,86⟩ ⟨1,-7⟩ 4) (.leaf ⟨0,1⟩ ⟨154,-32⟩ ⟨0,-1⟩ 3))) (.leaf ⟨5,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_39 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-819200) (425984) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-819200) (425984) (32768) (32768) t_40 = true := combine_splitY2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitX2 t_33 t_40
private theorem c_41 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-819200) (425984) (32768) (32768) t_41 = true := combine_splitX2 (by decide) c_33 c_40
private def t_42 : TwoVarTree := .splitX3 t_26 t_41
private theorem c_42 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-851968) (425984) (65536) (32768) t_42 = true := combine_splitX3 (by decide) c_26 c_41
private def t_43 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨186,26⟩ ⟨2,-4⟩ 4) (.splitX3 (.leaf ⟨1,0⟩ ⟨168,-8⟩ ⟨0,-7⟩ 5) (.leaf ⟨1,2⟩ ⟨180,-28⟩ ⟨0,-1⟩ 4))) (.leaf ⟨1,0⟩ ⟨202,22⟩ ⟨2,-4⟩ 5)) (.splitY2 (.leaf ⟨2,3⟩ ⟨178,-18⟩ ⟨0,-2⟩ 7) (.leaf ⟨1,2⟩ ⟨154,26⟩ ⟨1,-2⟩ 3))) (.splitX2 (.leaf ⟨0,1⟩ ⟨154,-8⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,1⟩ ⟨218,56⟩ ⟨1,-2⟩ 3)))
private theorem c_43 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-851968) (425984) (65536) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨218,-34⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,1⟩ ⟨218,-50⟩ ⟨0,-1⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))
private theorem c_44 : checkTwoVarTree true (32768) (1032192) (32768) (16384) (-851968) (425984) (65536) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitY2 t_43 t_44
private theorem c_45 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (-851968) (425984) (65536) (32768) t_45 = true := combine_splitY2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨178,22⟩ ⟨0,-2⟩ 3) (.splitX3 (.leaf ⟨1,0⟩ ⟨164,14⟩ ⟨0,-7⟩ 4) (.leaf ⟨3,6⟩ ⟨214,-80⟩ ⟨0,-1⟩ 4))) (.leaf ⟨1,0⟩ ⟨184,22⟩ ⟨0,-2⟩ 4)) (.splitY2 (.leaf ⟨0,3⟩ ⟨186,90⟩ ⟨2,0⟩ 4) (.splitY3 (.leaf ⟨0,3⟩ ⟨154,-10⟩ ⟨0,-1⟩ 5) (.splitX3 (.leaf ⟨0,1⟩ ⟨136,76⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,1⟩ ⟨38,-4⟩ ⟨0,0⟩ 3)))))
private theorem c_46 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-884736) (425984) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitX2 (.leaf ⟨0,1⟩ ⟨154,-40⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨212,-12⟩ ⟨0,-1⟩ 3))
private theorem c_47 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-819200) (425984) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX3 t_46 t_47
private theorem c_48 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-851968) (425984) (65536) (32768) t_48 = true := combine_splitX3 (by decide) c_46 c_47
private def t_49 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨194,-68⟩ ⟨0,-2⟩ 3) (.leaf ⟨0,1⟩ ⟨134,-8⟩ ⟨0,-1⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨38,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨0,3⟩ ⟨154,-14⟩ ⟨0,-1⟩ 5)) (.leaf ⟨0,3⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))
private theorem c_49 : checkTwoVarTree true (98304) (1032192) (32768) (16384) (-851968) (425984) (65536) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY2 t_48 t_49
private theorem c_50 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (-851968) (425984) (65536) (32768) t_50 = true := combine_splitY2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitX2 t_45 t_50
private theorem c_51 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-851968) (425984) (65536) (32768) t_51 = true := combine_splitX2 (by decide) c_45 c_50
private def t_52 : TwoVarTree := .splitY2 t_42 t_51
private theorem c_52 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-851968) (425984) (65536) (32768) t_52 = true := combine_splitY2 (by decide) c_42 c_51
private def t_53 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨154,16⟩ ⟨1,-5⟩ 5) (.leaf ⟨1,0⟩ ⟨160,-2⟩ ⟨1,-6⟩ 3))) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨2,3⟩ ⟨154,-18⟩ ⟨0,-2⟩ 4)) .skip) (.splitX2 (.leaf ⟨1,2⟩ ⟨178,14⟩ ⟨2,-3⟩ 4) (.splitY2 (.leaf ⟨1,2⟩ ⟨138,22⟩ ⟨2,-1⟩ 2) (.splitY3 (.leaf ⟨2,7⟩ ⟨170,-4⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,1⟩ ⟨140,2⟩ ⟨1,-1⟩ 2))))))))
private theorem c_53 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-884736) (475136) (32768) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨168,16⟩ ⟨3,-6⟩ 4))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨132,0⟩ ⟨1,-1⟩ 3))) .skip))))
private theorem c_54 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-884736) (507904) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY3 t_53 t_54
private theorem c_55 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-884736) (491520) (32768) (32768) t_55 = true := combine_splitY3 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .skip
private theorem c_56 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-901120) (475136) (16384) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .skip
private theorem c_57 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-868352) (475136) (16384) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨200,72⟩ ⟨2,-7⟩ 2)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨144,16⟩ ⟨0,-7⟩ 3))) .skip) (.leaf ⟨1,0⟩ ⟨158,26⟩ ⟨2,-7⟩ 6))
private theorem c_58 : checkTwoVarTree true (81920) (966656) (16384) (16384) (-868352) (475136) (16384) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨1,3⟩ ⟨140,0⟩ ⟨1,-1⟩ 4) (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨158,38⟩ ⟨1,-1⟩ 3))) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,4⟩ ⟨180,32⟩ ⟨1,-5⟩ 4)))) (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨152,0⟩ ⟨-1,-7⟩ 3) (.leaf ⟨3,7⟩ ⟨158,-44⟩ ⟨0,-1⟩ 6)) (.leaf ⟨0,1⟩ ⟨98,84⟩ ⟨1,-2⟩ 3)))
private theorem c_59 : checkTwoVarTree true (114688) (966656) (16384) (16384) (-868352) (475136) (16384) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX2 t_58 t_59
private theorem c_60 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-868352) (475136) (16384) (16384) t_60 = true := combine_splitX2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitY2 t_57 t_60
private theorem c_61 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-868352) (475136) (16384) (16384) t_61 = true := combine_splitY2 (by decide) c_57 c_60
private def t_62 : TwoVarTree := .splitX3 t_56 t_61
private theorem c_62 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-884736) (475136) (32768) (16384) t_62 = true := combine_splitX3 (by decide) c_56 c_61
private def t_63 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨168,16⟩ ⟨2,-7⟩ 3))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨3,7⟩ ⟨158,-42⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,1⟩ ⟨106,84⟩ ⟨1,-2⟩ 2)))) .skip))))
private theorem c_63 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-884736) (507904) (32768) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitY3 t_62 t_63
private theorem c_64 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-884736) (491520) (32768) (32768) t_64 = true := combine_splitY3 (by decide) c_62 c_63
private def t_65 : TwoVarTree := .splitX2 t_55 t_64
private theorem c_65 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-884736) (491520) (32768) (32768) t_65 = true := combine_splitX2 (by decide) c_55 c_64
private def t_66 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨134,-2⟩ ⟨2,-6⟩ 3)) (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨118,0⟩ ⟨1,-4⟩ 5))) (.splitX2 (.leaf ⟨1,2⟩ ⟨168,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,1⟩ ⟨144,-16⟩ ⟨1,-1⟩ 2))) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨168,8⟩ ⟨3,-6⟩ 5)))
private theorem c_66 : checkTwoVarTree true (16384) (991232) (16384) (8192) (-884736) (491520) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨178,-8⟩ ⟨1,-7⟩ 4) (.leaf ⟨1,2⟩ ⟨168,-32⟩ ⟨1,-1⟩ 4)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨140,0⟩ ⟨1,-1⟩ 4)) (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨144,0⟩ ⟨1,-1⟩ 3))) (.splitX2 (.leaf ⟨1,2⟩ ⟨144,-16⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,2⟩ ⟨156,-16⟩ ⟨1,-1⟩ 3))))
private theorem c_67 : checkTwoVarTree true (16384) (1007616) (16384) (8192) (-884736) (491520) (32768) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY2 t_66 t_67
private theorem c_68 : checkTwoVarTree true (16384) (999424) (16384) (16384) (-884736) (491520) (32768) (32768) t_68 = true := combine_splitY2 (by decide) c_66 c_67
private def t_69 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.splitX2 (.leaf ⟨1,1⟩ ⟨134,-6⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,2⟩ ⟨176,12⟩ ⟨0,-4⟩ 4)) .skip) (.leaf ⟨1,1⟩ ⟨212,-8⟩ ⟨0,-3⟩ 4)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨130,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,2⟩ ⟨160,-12⟩ ⟨0,-2⟩ 5))))
private theorem c_69 : checkTwoVarTree true (49152) (991232) (16384) (8192) (-884736) (491520) (32768) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨170,-18⟩ ⟨0,-3⟩ 3) (.splitY2 (.leaf ⟨1,2⟩ ⟨158,-12⟩ ⟨0,-2⟩ 3) (.leaf ⟨1,4⟩ ⟨162,-2⟩ ⟨0,-1⟩ 4))) (.leaf ⟨1,1⟩ ⟨204,-20⟩ ⟨0,-1⟩ 3)) (.leaf ⟨1,1⟩ ⟨138,0⟩ ⟨1,-1⟩ 6))
private theorem c_70 : checkTwoVarTree true (49152) (1007616) (16384) (8192) (-884736) (491520) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitY2 t_69 t_70
private theorem c_71 : checkTwoVarTree true (49152) (999424) (16384) (16384) (-884736) (491520) (32768) (32768) t_71 = true := combine_splitY2 (by decide) c_69 c_70
private def t_72 : TwoVarTree := .splitX2 t_68 t_71
private theorem c_72 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-884736) (491520) (32768) (32768) t_72 = true := combine_splitX2 (by decide) c_68 c_71
private def t_73 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨190,-16⟩ ⟨1,-1⟩ 8) (.splitX3 (.leaf ⟨1,2⟩ ⟨192,0⟩ ⟨1,-1⟩ 6) (.leaf ⟨1,1⟩ ⟨202,-20⟩ ⟨1,-1⟩ 3))) (.leaf ⟨1,2⟩ ⟨200,-32⟩ ⟨1,-1⟩ 6)) (.splitY2 (.leaf ⟨1,0⟩ ⟨188,22⟩ ⟨3,-4⟩ 5) (.leaf ⟨1,0⟩ ⟨218,26⟩ ⟨3,-4⟩ 3)))
private theorem c_73 : checkTwoVarTree true (32768) (1032192) (32768) (16384) (-884736) (491520) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitY2 t_72 t_73
private theorem c_74 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (-884736) (491520) (32768) (32768) t_74 = true := combine_splitY2 (by decide) c_72 c_73
private def t_75 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨114,-2⟩ ⟨0,-1⟩ 4)) (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨118,-8⟩ ⟨0,-1⟩ 4))) (.leaf ⟨1,2⟩ ⟨174,22⟩ ⟨1,-2⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨160,32⟩ ⟨3,-7⟩ 5))) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨172,14⟩ ⟨1,-7⟩ 4) (.leaf ⟨1,4⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨1,2⟩ ⟨154,-2⟩ ⟨1,-1⟩ 6) (.leaf ⟨1,2⟩ ⟨154,-2⟩ ⟨1,-2⟩ 3))))
private theorem c_75 : checkTwoVarTree true (81920) (999424) (16384) (16384) (-884736) (491520) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,3⟩ ⟨156,-6⟩ ⟨1,-1⟩ 3) .skip) (.leaf ⟨1,0⟩ ⟨144,8⟩ ⟨-1,-7⟩ 3)) (.leaf ⟨1,3⟩ ⟨156,-12⟩ ⟨1,-1⟩ 5)) (.leaf ⟨0,1⟩ ⟨130,84⟩ ⟨1,-2⟩ 3)) (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨150,12⟩ ⟨0,-7⟩ 2) (.leaf ⟨3,7⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,3⟩ ⟨184,32⟩ ⟨1,-2⟩ 3))))
private theorem c_76 : checkTwoVarTree true (114688) (991232) (16384) (8192) (-884736) (491520) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨166,-6⟩ ⟨-1,-7⟩ 2) (.leaf ⟨3,7⟩ ⟨192,-64⟩ ⟨0,-1⟩ 5)) (.leaf ⟨0,1⟩ ⟨112,86⟩ ⟨1,-2⟩ 3)) (.leaf ⟨0,3⟩ ⟨154,-8⟩ ⟨0,-1⟩ 4)) (.splitX3 (.leaf ⟨1,0⟩ ⟨162,-24⟩ ⟨-1,-7⟩ 4) (.leaf ⟨0,1⟩ ⟨184,90⟩ ⟨3,-10⟩ 4)))
private theorem c_77 : checkTwoVarTree true (114688) (1007616) (16384) (8192) (-884736) (491520) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (114688) (999424) (16384) (16384) (-884736) (491520) (32768) (32768) t_78 = true := combine_splitY2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitX2 t_75 t_78
private theorem c_79 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-884736) (491520) (32768) (32768) t_79 = true := combine_splitX2 (by decide) c_75 c_78
private def t_80 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨180,22⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨218,-50⟩ ⟨0,-1⟩ 3)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨144,76⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,4⟩ ⟨218,-40⟩ ⟨0,-1⟩ 3)) (.leaf ⟨2,3⟩ ⟨192,-50⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,1⟩ ⟨106,0⟩ ⟨0,-1⟩ 5)))
private theorem c_80 : checkTwoVarTree true (98304) (1032192) (32768) (16384) (-884736) (491520) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitY2 t_79 t_80
private theorem c_81 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (-884736) (491520) (32768) (32768) t_81 = true := combine_splitY2 (by decide) c_79 c_80
private def t_82 : TwoVarTree := .splitX2 t_74 t_81
private theorem c_82 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-884736) (491520) (32768) (32768) t_82 = true := combine_splitX2 (by decide) c_74 c_81
private def t_83 : TwoVarTree := .splitY2 t_65 t_82
private theorem c_83 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-884736) (491520) (32768) (32768) t_83 = true := combine_splitY2 (by decide) c_65 c_82
private def t_84 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨160,26⟩ ⟨2,-7⟩ 6)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨188,52⟩ ⟨3,-5⟩ 4)))) (.splitY3 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨134,-4⟩ ⟨0,-3⟩ 5)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨130,-6⟩ ⟨1,-2⟩ 3)))))
private theorem c_84 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-835584) (475136) (16384) (16384) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,2⟩ ⟨122,0⟩ ⟨1,-5⟩ 7) (.leaf ⟨1,2⟩ ⟨124,0⟩ ⟨0,-3⟩ 5)) (.leaf ⟨1,1⟩ ⟨212,10⟩ ⟨1,-2⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨156,8⟩ ⟨0,-2⟩ 3) (.leaf ⟨1,1⟩ ⟨194,0⟩ ⟨0,-7⟩ 4)) (.leaf ⟨1,2⟩ ⟨202,-14⟩ ⟨0,-3⟩ 4)))
private theorem c_85 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-802816) (475136) (16384) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX3 t_84 t_85
private theorem c_86 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-819200) (475136) (32768) (16384) t_86 = true := combine_splitX3 (by decide) c_84 c_85
private def t_87 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨116,-6⟩ ⟨0,-1⟩ 5) (.splitY2 (.leaf ⟨2,3⟩ ⟨118,-28⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,2⟩ ⟨182,22⟩ ⟨1,-2⟩ 2))) (.leaf ⟨1,2⟩ ⟨146,-18⟩ ⟨0,-1⟩ 3)) (.splitX3 (.leaf ⟨1,1⟩ ⟨218,-2⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,2⟩ ⟨214,-34⟩ ⟨0,-1⟩ 2))) (.splitY2 (.leaf ⟨1,1⟩ ⟨218,82⟩ ⟨1,-2⟩ 6) (.leaf ⟨1,2⟩ ⟨154,-22⟩ ⟨0,-1⟩ 4)))
private theorem c_87 : checkTwoVarTree true (32768) (966656) (32768) (16384) (-819200) (475136) (32768) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitY2 t_86 t_87
private theorem c_88 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-819200) (475136) (32768) (16384) t_88 = true := combine_splitY2 (by decide) c_86 c_87
private def t_89 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨204,64⟩ ⟨4,-3⟩ 2)) .skip) (.leaf ⟨1,1⟩ ⟨150,2⟩ ⟨2,-3⟩ 3)) (.leaf ⟨1,1⟩ ⟨134,-8⟩ ⟨1,-2⟩ 5)) (.splitX2 (.leaf ⟨1,1⟩ ⟨170,-6⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,2⟩ ⟨104,-16⟩ ⟨0,-1⟩ 7))) (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨140,0⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨126,-2⟩ ⟨0,-2⟩ 3)) (.leaf ⟨1,1⟩ ⟨208,10⟩ ⟨1,-3⟩ 4))))
private theorem c_89 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-835584) (507904) (16384) (16384) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨154,8⟩ ⟨2,-3⟩ 3)) (.leaf ⟨1,1⟩ ⟨130,-2⟩ ⟨1,-2⟩ 4)) .skip) (.splitX2 (.leaf ⟨1,2⟩ ⟨94,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,2⟩ ⟨136,0⟩ ⟨1,-2⟩ 4))) (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨1,1⟩ ⟨130,0⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,2⟩ ⟨138,6⟩ ⟨1,-2⟩ 4)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨130,2⟩ ⟨0,-2⟩ 4))) (.leaf ⟨1,1⟩ ⟨178,12⟩ ⟨2,-3⟩ 6)))
private theorem c_90 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-802816) (507904) (16384) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitX2 (.leaf ⟨1,2⟩ ⟨142,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨2,5⟩ ⟨198,-18⟩ ⟨0,-1⟩ 5))
private theorem c_91 : checkTwoVarTree true (32768) (966656) (32768) (16384) (-802816) (507904) (16384) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitY2 t_90 t_91
private theorem c_92 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-802816) (507904) (16384) (16384) t_92 = true := combine_splitY2 (by decide) c_90 c_91
private def t_93 : TwoVarTree := .splitX3 t_89 t_92
private theorem c_93 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-819200) (507904) (32768) (16384) t_93 = true := combine_splitX3 (by decide) c_89 c_92
private def t_94 : TwoVarTree := .splitY3 t_88 t_93
private theorem c_94 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-819200) (491520) (32768) (32768) t_94 = true := combine_splitY3 (by decide) c_88 c_93
private def t_95 : TwoVarTree := (.splitY2 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨178,32⟩ ⟨1,-7⟩ 5)) (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨184,60⟩ ⟨2,-7⟩ 2) (.splitX3 (.leaf ⟨3,8⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,1⟩ ⟨218,40⟩ ⟨1,-2⟩ 2))) (.splitY2 (.leaf ⟨1,1⟩ ⟨176,8⟩ ⟨0,-7⟩ 3) (.leaf ⟨1,1⟩ ⟨200,44⟩ ⟨0,-4⟩ 2))))
private theorem c_95 : checkTwoVarTree true (81920) (933888) (16384) (16384) (-835584) (466944) (16384) (8192) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨3,8⟩ ⟨148,-20⟩ ⟨0,-1⟩ 4)) (.splitY2 (.leaf ⟨3,8⟩ ⟨132,-18⟩ ⟨0,-1⟩ 5) (.leaf ⟨1,1⟩ ⟨214,32⟩ ⟨1,-4⟩ 2)))))
private theorem c_96 : checkTwoVarTree true (81920) (933888) (16384) (16384) (-835584) (483328) (16384) (8192) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitY3 t_95 t_96
private theorem c_97 : checkTwoVarTree true (81920) (933888) (16384) (16384) (-835584) (475136) (16384) (16384) t_97 = true := combine_splitY3 (by decide) c_95 c_96
private def t_98 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.splitX3 .skip (.leaf ⟨1,2⟩ ⟨128,-4⟩ ⟨1,-1⟩ 3)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨184,70⟩ ⟨2,-3⟩ 3))) .skip) (.splitX2 (.leaf ⟨1,2⟩ ⟨96,-18⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,4⟩ ⟨186,40⟩ ⟨1,-3⟩ 4)))
private theorem c_98 : checkTwoVarTree true (114688) (933888) (16384) (16384) (-835584) (475136) (16384) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitX2 t_97 t_98
private theorem c_99 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-835584) (475136) (16384) (16384) t_99 = true := combine_splitX2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨178,-12⟩ ⟨-1,-6⟩ 3) (.leaf ⟨1,1⟩ ⟨196,36⟩ ⟨1,-4⟩ 3)) (.leaf ⟨1,1⟩ ⟨218,24⟩ ⟨1,-2⟩ 3)) (.splitY2 (.leaf ⟨0,1⟩ ⟨102,88⟩ ⟨1,-2⟩ 5) (.leaf ⟨0,3⟩ ⟨218,46⟩ ⟨2,-1⟩ 3)))
private theorem c_100 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-802816) (475136) (16384) (16384) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitX3 t_99 t_100
private theorem c_101 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-819200) (475136) (32768) (16384) t_101 = true := combine_splitX3 (by decide) c_99 c_100
private def t_102 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨218,52⟩ ⟨1,-2⟩ 5) (.leaf ⟨0,1⟩ ⟨162,46⟩ ⟨1,-6⟩ 7)) (.splitY2 (.leaf ⟨0,3⟩ ⟨154,40⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨190,88⟩ ⟨1,-2⟩ 4)))
private theorem c_102 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-819200) (475136) (32768) (16384) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitY2 t_101 t_102
private theorem c_103 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-819200) (475136) (32768) (16384) t_103 = true := combine_splitY2 (by decide) c_101 c_102
private def t_104 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨192,64⟩ ⟨3,-7⟩ 4))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨128,-4⟩ ⟨1,-1⟩ 3))) .skip))
private theorem c_104 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-835584) (507904) (16384) (16384) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨154,24⟩ ⟨2,-3⟩ 3) (.leaf ⟨1,1⟩ ⟨190,62⟩ ⟨2,-7⟩ 3)) (.splitX2 (.leaf ⟨1,1⟩ ⟨192,-30⟩ ⟨0,-3⟩ 3) (.leaf ⟨1,1⟩ ⟨218,22⟩ ⟨1,-2⟩ 2))) (.splitY2 (.splitX2 (.leaf ⟨1,3⟩ ⟨122,-14⟩ ⟨1,-1⟩ 8) (.leaf ⟨0,4⟩ ⟨194,40⟩ ⟨1,-2⟩ 4)) (.leaf ⟨0,1⟩ ⟨134,90⟩ ⟨3,-4⟩ 4)))
private theorem c_105 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-835584) (507904) (16384) (16384) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitY2 t_104 t_105
private theorem c_106 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-835584) (507904) (16384) (16384) t_106 = true := combine_splitY2 (by decide) c_104 c_105
private def t_107 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨154,44⟩ ⟨2,-3⟩ 3) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨154,18⟩ ⟨1,-2⟩ 2))) (.leaf ⟨3,8⟩ ⟨134,-10⟩ ⟨1,-1⟩ 5)) (.splitX3 .skip (.leaf ⟨3,8⟩ ⟨142,-2⟩ ⟨1,-1⟩ 4))) (.splitX2 (.leaf ⟨1,1⟩ ⟨138,-36⟩ ⟨0,-3⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨212,32⟩ ⟨1,-4⟩ 2) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨218,26⟩ ⟨1,-2⟩ 2))) (.leaf ⟨1,3⟩ ⟨218,24⟩ ⟨1,-2⟩ 2))))
private theorem c_107 : checkTwoVarTree true (81920) (933888) (16384) (16384) (-802816) (507904) (16384) (16384) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,3⟩ ⟨182,18⟩ ⟨0,-3⟩ 4) (.leaf ⟨1,1⟩ ⟨176,48⟩ ⟨1,-4⟩ 4)) (.splitX2 (.leaf ⟨1,1⟩ ⟨212,28⟩ ⟨0,-4⟩ 3) (.leaf ⟨-2,5⟩ ⟨172,86⟩ ⟨1,-2⟩ 4)))
private theorem c_108 : checkTwoVarTree true (114688) (933888) (16384) (16384) (-802816) (507904) (16384) (16384) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitX2 t_107 t_108
private theorem c_109 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-802816) (507904) (16384) (16384) t_109 = true := combine_splitX2 (by decide) c_107 c_108
private def t_110 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨154,26⟩ ⟨1,-2⟩ 2) (.leaf ⟨1,1⟩ ⟨112,-86⟩ ⟨0,-2⟩ 3)) (.leaf ⟨0,5⟩ ⟨182,26⟩ ⟨0,-1⟩ 4))
private theorem c_110 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-802816) (507904) (16384) (16384) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitY2 t_109 t_110
private theorem c_111 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-802816) (507904) (16384) (16384) t_111 = true := combine_splitY2 (by decide) c_109 c_110
private def t_112 : TwoVarTree := .splitX3 t_106 t_111
private theorem c_112 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-819200) (507904) (32768) (16384) t_112 = true := combine_splitX3 (by decide) c_106 c_111
private def t_113 : TwoVarTree := .splitY3 t_103 t_112
private theorem c_113 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-819200) (491520) (32768) (32768) t_113 = true := combine_splitY3 (by decide) c_103 c_112
private def t_114 : TwoVarTree := .splitX2 t_94 t_113
private theorem c_114 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-819200) (491520) (32768) (32768) t_114 = true := combine_splitX2 (by decide) c_94 c_113
private def t_115 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨1,2⟩ ⟨156,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨156,32⟩ ⟨1,-3⟩ 4)) (.leaf ⟨1,1⟩ ⟨196,-26⟩ ⟨0,-1⟩ 4)) (.splitX2 (.leaf ⟨0,1⟩ ⟨212,-18⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,3⟩ ⟨160,-76⟩ ⟨0,0⟩ 6)))
private theorem c_115 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (-819200) (491520) (32768) (32768) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨194,-50⟩ ⟨0,-2⟩ 4) (.splitY2 (.leaf ⟨1,1⟩ ⟨33,-18⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,4⟩ ⟨216,-44⟩ ⟨0,-1⟩ 6))) (.splitX2 (.leaf ⟨0,1⟩ ⟨40,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨64,-16⟩ ⟨0,-1⟩ 4)))
private theorem c_116 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (-819200) (491520) (32768) (32768) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := .splitX2 t_115 t_116
private theorem c_117 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-819200) (491520) (32768) (32768) t_117 = true := combine_splitX2 (by decide) c_115 c_116
private def t_118 : TwoVarTree := .splitY2 t_114 t_117
private theorem c_118 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-819200) (491520) (32768) (32768) t_118 = true := combine_splitY2 (by decide) c_114 c_117
private def t_119 : TwoVarTree := .splitX3 t_83 t_118
private theorem c_119 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-851968) (491520) (65536) (32768) t_119 = true := combine_splitX3 (by decide) c_83 c_118
private def t_120 : TwoVarTree := .splitY3 t_52 t_119
private theorem c_120 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-851968) (458752) (65536) (65536) t_120 = true := combine_splitY3 (by decide) c_52 c_119

def s3_tree_207 : TwoVarTree := t_120
theorem s3_cert_207 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-851968) (458752) (65536) (65536) s3_tree_207 = true := c_120

end DualSmale
