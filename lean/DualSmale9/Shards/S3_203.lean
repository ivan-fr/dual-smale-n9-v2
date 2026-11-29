import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,-13⟩ ⟨0,0⟩ 3) (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,-13⟩ ⟨0,0⟩ 5) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,-13⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨1,1⟩ ⟨126,14⟩ ⟨0,-3⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_0 : checkTwoVarTree true (16384) (933888) (16384) (16384) (-884736) (294912) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨1,-13⟩ ⟨0,0⟩ 7)
private theorem c_1 : checkTwoVarTree true (49152) (933888) (16384) (16384) (-884736) (278528) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitY3 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,-13⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_2 : checkTwoVarTree true (49152) (925696) (16384) (8192) (-884736) (311296) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨174,18⟩ ⟨-1,-7⟩ 6) (.leaf ⟨1,1⟩ ⟨172,40⟩ ⟨0,-7⟩ 4)) (.leaf ⟨1,3⟩ ⟨206,66⟩ ⟨2,-2⟩ 3)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨218,36⟩ ⟨-1,-9⟩ 3)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨2,-27⟩ ⟨0,0⟩ 3))) (.leaf ⟨3,7⟩ ⟨198,-18⟩ ⟨1,-1⟩ 4))) (.leaf ⟨64,0⟩ ⟨1,-14⟩ ⟨0,0⟩ 5))
private theorem c_3 : checkTwoVarTree true (49152) (942080) (16384) (8192) (-884736) (311296) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (49152) (933888) (16384) (16384) (-884736) (311296) (32768) (16384) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitY3 t_1 t_4
private theorem c_5 : checkTwoVarTree true (49152) (933888) (16384) (16384) (-884736) (294912) (32768) (32768) t_5 = true := combine_splitY3 (by decide) c_1 c_4
private def t_6 : TwoVarTree := .splitX2 t_0 t_5
private theorem c_6 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-884736) (294912) (32768) (32768) t_6 = true := combine_splitX2 (by decide) c_0 c_5
private def t_7 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨-3,-14⟩ ⟨0,0⟩ 1)
private theorem c_7 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-819200) (294912) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-851968) (294912) (65536) (32768) t_8 = true := combine_splitX3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitY2 (.leaf ⟨1,1⟩ ⟨218,76⟩ ⟨1,-2⟩ 5) (.splitY3 (.leaf ⟨3,7⟩ ⟨218,-26⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,1⟩ ⟨218,8⟩ ⟨0,-2⟩ 3)))
private theorem c_9 : checkTwoVarTree true (16384) (966656) (16384) (16384) (-884736) (294912) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,3⟩ ⟨84,22⟩ ⟨0,-1⟩ 3) (.leaf ⟨3,7⟩ ⟨218,-42⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,1⟩ ⟨218,86⟩ ⟨0,-3⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨214,32⟩ ⟨0,-4⟩ 2) (.leaf ⟨2,5⟩ ⟨134,-20⟩ ⟨0,-1⟩ 7)) (.leaf ⟨0,0⟩ ⟨112,-2⟩ ⟨-1,-8⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨108,8⟩ ⟨0,-7⟩ 7) (.leaf ⟨0,1⟩ ⟨146,90⟩ ⟨1,-2⟩ 3)))
private theorem c_10 : checkTwoVarTree true (49152) (966656) (16384) (16384) (-884736) (294912) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (32768) (966656) (32768) (16384) (-884736) (294912) (32768) (32768) t_11 = true := combine_splitX2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨-3,-14⟩ ⟨0,0⟩ 1)
private theorem c_12 : checkTwoVarTree true (32768) (966656) (32768) (16384) (-819200) (294912) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX3 t_11 t_12
private theorem c_13 : checkTwoVarTree true (32768) (966656) (32768) (16384) (-851968) (294912) (65536) (32768) t_13 = true := combine_splitX3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitY2 t_8 t_13
private theorem c_14 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-851968) (294912) (65536) (32768) t_14 = true := combine_splitY2 (by decide) c_8 c_13
private def t_15 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitX3 (.splitY3 (.splitX2 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨3,-27⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨-5,-11⟩ ⟨0,0⟩ 5)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨128,0⟩ ⟨-5,-13⟩ ⟨0,0⟩ 3)))
private theorem c_15 : checkTwoVarTree true (81920) (925696) (16384) (8192) (-884736) (294912) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨218,90⟩ ⟨3,-4⟩ 4) (.leaf ⟨128,0⟩ ⟨-5,-13⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitX2 (.leaf ⟨3,4⟩ ⟨162,-18⟩ ⟨1,-1⟩ 2) (.leaf ⟨1,1⟩ ⟨154,58⟩ ⟨1,-2⟩ 3)) (.leaf ⟨128,0⟩ ⟨-5,-12⟩ ⟨0,0⟩ 2)))
private theorem c_16 : checkTwoVarTree true (81920) (942080) (16384) (8192) (-884736) (294912) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (81920) (933888) (16384) (16384) (-884736) (294912) (32768) (32768) t_17 = true := combine_splitY2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨-5,-12⟩ ⟨0,0⟩ 2) (.leaf ⟨1,3⟩ ⟨194,16⟩ ⟨1,-3⟩ 4)) (.leaf ⟨128,0⟩ ⟨-5,-13⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitY3 (.splitX2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨7,-45⟩ ⟨0,0⟩ 7)) (.splitX3 .skip (.leaf ⟨1,3⟩ ⟨218,44⟩ ⟨1,-4⟩ 5))) (.leaf ⟨128,0⟩ ⟨-5,-13⟩ ⟨0,0⟩ 2))) (.leaf ⟨1,1⟩ ⟨154,10⟩ ⟨1,-1⟩ 5))
private theorem c_18 : checkTwoVarTree true (114688) (933888) (16384) (16384) (-884736) (294912) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-884736) (294912) (32768) (32768) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_20 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-819200) (294912) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX3 t_19 t_20
private theorem c_21 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-851968) (294912) (65536) (32768) t_21 = true := combine_splitX3 (by decide) c_19 c_20
private def t_22 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨3,11⟩ ⟨164,-10⟩ ⟨0,-1⟩ 8) (.leaf ⟨1,5⟩ ⟨218,-8⟩ ⟨-1,-5⟩ 3)) (.leaf ⟨0,1⟩ ⟨218,52⟩ ⟨-1,-4⟩ 4)) (.splitX3 (.leaf ⟨1,1⟩ ⟨218,90⟩ ⟨2,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨218,90⟩ ⟨1,-2⟩ 2))) (.leaf ⟨0,1⟩ ⟨190,90⟩ ⟨1,-2⟩ 4))
private theorem c_22 : checkTwoVarTree true (81920) (966656) (16384) (16384) (-884736) (294912) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,-4⟩ 8) (.leaf ⟨0,1⟩ ⟨132,28⟩ ⟨0,-1⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨2,-9⟩ 7) (.leaf ⟨5,7⟩ ⟨150,-90⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨25,0⟩ ⟨0,-1⟩ 3))) (.splitY3 (.leaf ⟨5,9⟩ ⟨216,-90⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,1⟩ ⟨200,90⟩ ⟨1,-2⟩ 3)))
private theorem c_23 : checkTwoVarTree true (114688) (966656) (16384) (16384) (-884736) (294912) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-884736) (294912) (32768) (32768) t_24 = true := combine_splitX2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_25 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-819200) (294912) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-851968) (294912) (65536) (32768) t_26 = true := combine_splitX3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitY2 t_21 t_26
private theorem c_27 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-851968) (294912) (65536) (32768) t_27 = true := combine_splitY2 (by decide) c_21 c_26
private def t_28 : TwoVarTree := .splitX2 t_14 t_27
private theorem c_28 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-851968) (294912) (65536) (32768) t_28 = true := combine_splitX2 (by decide) c_14 c_27
private def t_29 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨150,18⟩ ⟨0,-2⟩ 4))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨126,0⟩ ⟨0,-2⟩ 5)))) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨32,0⟩ ⟨0,-3⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨1,1⟩ ⟨184,30⟩ ⟨-1,-7⟩ 3) (.leaf ⟨2,5⟩ ⟨206,-22⟩ ⟨1,-1⟩ 2))))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨190,46⟩ ⟨0,-5⟩ 4))))) (.leaf ⟨128,0⟩ ⟨0,-13⟩ ⟨0,0⟩ 6))
private theorem c_29 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-884736) (344064) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,2⟩ ⟨142,46⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨154,-6⟩ ⟨0,-1⟩ 3)) (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨2,3⟩ ⟨202,-2⟩ ⟨-2,-5⟩ 4) (.splitY2 (.leaf ⟨1,1⟩ ⟨188,34⟩ ⟨-1,-7⟩ 5) (.leaf ⟨3,7⟩ ⟨140,-16⟩ ⟨0,-1⟩ 5))) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨0,-13⟩ 6)) (.leaf ⟨1,0⟩ ⟨200,48⟩ ⟨0,-5⟩ 4)))
private theorem c_30 : checkTwoVarTree true (32768) (966656) (32768) (16384) (-884736) (344064) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitY2 t_29 t_30
private theorem c_31 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-884736) (344064) (32768) (16384) t_31 = true := combine_splitY2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,-3⟩ 5) (.leaf ⟨1,1⟩ ⟨134,8⟩ ⟨1,-3⟩ 4)) (.leaf ⟨1,1⟩ ⟨130,-20⟩ ⟨0,-1⟩ 5)) (.splitY2 (.splitX2 (.leaf ⟨1,2⟩ ⟨130,22⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,2⟩ ⟨138,6⟩ ⟨0,-3⟩ 4)) (.leaf ⟨1,1⟩ ⟨194,32⟩ ⟨1,-1⟩ 4))))
private theorem c_32 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-901120) (376832) (16384) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,-13⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,-13⟩ ⟨0,0⟩ 2))) (.leaf ⟨1,1⟩ ⟨136,0⟩ ⟨1,-1⟩ 6))
private theorem c_33 : checkTwoVarTree true (16384) (933888) (16384) (16384) (-868352) (376832) (16384) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨158,62⟩ ⟨1,-3⟩ 7) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitX2 (.splitY2 (.leaf ⟨2,3⟩ ⟨202,30⟩ ⟨0,-4⟩ 2) (.leaf ⟨1,3⟩ ⟨210,52⟩ ⟨1,-2⟩ 2)) (.splitY2 (.leaf ⟨3,7⟩ ⟨208,-18⟩ ⟨0,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨200,32⟩ ⟨0,-4⟩ 2))))
private theorem c_34 : checkTwoVarTree true (49152) (933888) (16384) (16384) (-868352) (376832) (16384) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-868352) (376832) (16384) (16384) t_35 = true := combine_splitX2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨154,42⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,4⟩ ⟨212,-6⟩ ⟨0,-1⟩ 4)) (.splitY2 (.leaf ⟨1,1⟩ ⟨218,56⟩ ⟨1,-2⟩ 3) (.leaf ⟨3,7⟩ ⟨218,-50⟩ ⟨0,-1⟩ 4)))
private theorem c_36 : checkTwoVarTree true (32768) (966656) (32768) (16384) (-868352) (376832) (16384) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitY2 t_35 t_36
private theorem c_37 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-868352) (376832) (16384) (16384) t_37 = true := combine_splitY2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .splitX3 t_32 t_37
private theorem c_38 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-884736) (376832) (32768) (16384) t_38 = true := combine_splitX3 (by decide) c_32 c_37
private def t_39 : TwoVarTree := .splitY3 t_31 t_38
private theorem c_39 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-884736) (360448) (32768) (32768) t_39 = true := combine_splitY3 (by decide) c_31 c_38
private def t_40 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨202,90⟩ ⟨2,-1⟩ 3))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨2,5⟩ ⟨178,-18⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,1⟩ ⟨154,54⟩ ⟨1,-1⟩ 2))))) (.splitY3 (.splitX3 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨154,18⟩ ⟨1,-2⟩ 3)) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨218,72⟩ ⟨1,-4⟩ 4))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨184,22⟩ ⟨1,-1⟩ 3))))) (.splitX2 (.leaf ⟨128,0⟩ ⟨-5,-12⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨8,-47⟩ ⟨0,0⟩ 5)))
private theorem c_40 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-884736) (344064) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨180,32⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,3⟩ ⟨178,60⟩ ⟨1,-2⟩ 3)) (.splitY2 (.splitX3 (.leaf ⟨1,1⟩ ⟨216,82⟩ ⟨1,-4⟩ 6) (.leaf ⟨0,1⟩ ⟨194,84⟩ ⟨0,-3⟩ 4)) (.splitX3 (.leaf ⟨0,1⟩ ⟨150,86⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨132,0⟩ ⟨0,-5⟩ 2))))
private theorem c_41 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-884736) (344064) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-884736) (344064) (32768) (16384) t_42 = true := combine_splitY2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨4,7⟩ ⟨172,-40⟩ ⟨1,-1⟩ 4)))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨80,58⟩ ⟨1,-2⟩ 3) (.leaf ⟨3,5⟩ ⟨218,-84⟩ ⟨-2,-4⟩ 3)))) .skip))
private theorem c_43 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-901120) (376832) (16384) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨150,-8⟩ ⟨-2,-7⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨4,7⟩ ⟨172,-48⟩ ⟨1,-1⟩ 5) (.splitX3 .skip (.leaf ⟨4,7⟩ ⟨144,-48⟩ ⟨0,-1⟩ 6))) (.splitY3 (.splitX3 (.leaf ⟨4,7⟩ ⟨144,-46⟩ ⟨0,-1⟩ 5) (.leaf ⟨1,1⟩ ⟨218,72⟩ ⟨1,-3⟩ 2)) (.leaf ⟨4,7⟩ ⟨140,-40⟩ ⟨0,-1⟩ 6))))
private theorem c_44 : checkTwoVarTree true (81920) (958464) (16384) (8192) (-901120) (376832) (16384) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨3,7⟩ ⟨148,-24⟩ ⟨0,-1⟩ 5) (.leaf ⟨1,2⟩ ⟨202,22⟩ ⟨-1,-4⟩ 2)) (.leaf ⟨2,5⟩ ⟨148,-32⟩ ⟨0,-1⟩ 4))
private theorem c_45 : checkTwoVarTree true (81920) (974848) (16384) (8192) (-901120) (376832) (16384) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (81920) (966656) (16384) (16384) (-901120) (376832) (16384) (16384) t_46 = true := combine_splitY2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := (.splitY2 (.leaf ⟨2,3⟩ ⟨166,-38⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,4⟩ ⟨202,50⟩ ⟨0,-3⟩ 4))
private theorem c_47 : checkTwoVarTree true (114688) (966656) (16384) (16384) (-901120) (376832) (16384) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-901120) (376832) (16384) (16384) t_48 = true := combine_splitX2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitY2 t_43 t_48
private theorem c_49 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-901120) (376832) (16384) (16384) t_49 = true := combine_splitY2 (by decide) c_43 c_48
private def t_50 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨128,0⟩ ⟨-5,-11⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨-5,-12⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨1,1⟩ ⟨164,56⟩ ⟨1,-2⟩ 3) (.splitY2 .skip (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨204,56⟩ ⟨1,-3⟩ 2))))) (.leaf ⟨1,1⟩ ⟨192,48⟩ ⟨1,-2⟩ 4))
private theorem c_50 : checkTwoVarTree true (81920) (933888) (16384) (16384) (-868352) (376832) (16384) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨192,42⟩ ⟨0,-8⟩ 6) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨210,56⟩ ⟨0,-9⟩ 3))) (.leaf ⟨1,1⟩ ⟨154,12⟩ ⟨1,-2⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨64,0⟩ ⟨4,-23⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨212,32⟩ ⟨-1,-9⟩ 4))) (.leaf ⟨1,3⟩ ⟨218,48⟩ ⟨2,-1⟩ 2)))
private theorem c_51 : checkTwoVarTree true (114688) (925696) (16384) (8192) (-868352) (376832) (16384) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨2,3⟩ ⟨164,-36⟩ ⟨1,-1⟩ 2) (.leaf ⟨0,1⟩ ⟨98,40⟩ ⟨0,-3⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨218,40⟩ ⟨-1,-9⟩ 5) (.leaf ⟨1,1⟩ ⟨218,40⟩ ⟨-1,-9⟩ 4)) (.leaf ⟨3,9⟩ ⟨140,-34⟩ ⟨0,-1⟩ 8)))
private theorem c_52 : checkTwoVarTree true (114688) (942080) (16384) (8192) (-868352) (376832) (16384) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY2 t_51 t_52
private theorem c_53 : checkTwoVarTree true (114688) (933888) (16384) (16384) (-868352) (376832) (16384) (16384) t_53 = true := combine_splitY2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitX2 t_50 t_53
private theorem c_54 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-868352) (376832) (16384) (16384) t_54 = true := combine_splitX2 (by decide) c_50 c_53
private def t_55 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨212,54⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨190,86⟩ ⟨0,-3⟩ 3)) (.splitY2 (.leaf ⟨0,1⟩ ⟨152,66⟩ ⟨0,-3⟩ 5) (.leaf ⟨0,1⟩ ⟨210,80⟩ ⟨0,-3⟩ 3)))
private theorem c_55 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-868352) (376832) (16384) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY2 t_54 t_55
private theorem c_56 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-868352) (376832) (16384) (16384) t_56 = true := combine_splitY2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .splitX3 t_49 t_56
private theorem c_57 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-884736) (376832) (32768) (16384) t_57 = true := combine_splitX3 (by decide) c_49 c_56
private def t_58 : TwoVarTree := .splitY3 t_42 t_57
private theorem c_58 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-884736) (360448) (32768) (32768) t_58 = true := combine_splitY3 (by decide) c_42 c_57
private def t_59 : TwoVarTree := .splitX2 t_39 t_58
private theorem c_59 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-884736) (360448) (32768) (32768) t_59 = true := combine_splitX2 (by decide) c_39 c_58
private def t_60 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨0,1⟩ ⟨218,84⟩ ⟨-1,-3⟩ 4) (.leaf ⟨0,1⟩ ⟨150,-8⟩ ⟨0,-1⟩ 7))) (.splitY2 (.leaf ⟨128,0⟩ ⟨-5,-13⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨0,1⟩ ⟨154,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨212,16⟩ ⟨0,-1⟩ 3))))
private theorem c_60 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-819200) (360448) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitX3 t_59 t_60
private theorem c_61 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-851968) (360448) (65536) (32768) t_61 = true := combine_splitX3 (by decide) c_59 c_60
private def t_62 : TwoVarTree := .splitY3 t_28 t_61
private theorem c_62 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-851968) (327680) (65536) (65536) t_62 = true := combine_splitY3 (by decide) c_28 c_61
private def t_63 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,2⟩ ⟨218,-34⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,2⟩ ⟨218,-62⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,1⟩ ⟨218,84⟩ ⟨0,-3⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨218,10⟩ ⟨1,-2⟩ 6) (.splitY2 (.leaf ⟨1,2⟩ ⟨154,-18⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,1⟩ ⟨96,-74⟩ ⟨-2,-2⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_63 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-851968) (327680) (65536) (65536) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨152,-2⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,3⟩ ⟨218,-30⟩ ⟨0,-1⟩ 6)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))
private theorem c_64 : checkTwoVarTree true (32768) (1032192) (32768) (16384) (-851968) (327680) (65536) (65536) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitY2 t_63 t_64
private theorem c_65 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (-851968) (327680) (65536) (65536) t_65 = true := combine_splitY2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,3⟩ ⟨32,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨154,44⟩ ⟨0,-1⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_66 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-851968) (294912) (65536) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨4,7⟩ ⟨218,-58⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨218,76⟩ ⟨0,-3⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨218,76⟩ ⟨0,-3⟩ 3) (.leaf ⟨5,11⟩ ⟨128,0⟩ ⟨0,0⟩ 8)) (.leaf ⟨0,1⟩ ⟨218,80⟩ ⟨0,-2⟩ 3))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 6))
private theorem c_67 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-851968) (360448) (65536) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY3 t_66 t_67
private theorem c_68 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-851968) (327680) (65536) (65536) t_68 = true := combine_splitY3 (by decide) c_66 c_67
private def t_69 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-1⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨154,-36⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))
private theorem c_69 : checkTwoVarTree true (98304) (1032192) (32768) (16384) (-851968) (327680) (65536) (65536) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitY2 t_68 t_69
private theorem c_70 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (-851968) (327680) (65536) (65536) t_70 = true := combine_splitY2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .splitX2 t_65 t_70
private theorem c_71 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-851968) (327680) (65536) (65536) t_71 = true := combine_splitX2 (by decide) c_65 c_70
private def t_72 : TwoVarTree := .splitY2 t_62 t_71
private theorem c_72 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-851968) (327680) (65536) (65536) t_72 = true := combine_splitY2 (by decide) c_62 c_71

def s3_tree_203 : TwoVarTree := t_72
theorem s3_cert_203 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-851968) (327680) (65536) (65536) s3_tree_203 = true := c_72

end DualSmale
