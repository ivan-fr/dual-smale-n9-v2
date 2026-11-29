import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨-2,12⟩ ⟨128,-2⟩ ⟨1,0⟩ 4)) (.splitY2 (.leaf ⟨0,2⟩ ⟨94,-2⟩ ⟨1,0⟩ 4) (.leaf ⟨-3,12⟩ ⟨128,0⟩ ⟨1,0⟩ 5)))) (.splitY2 (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨94,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨-1,2⟩ ⟨196,60⟩ ⟨1,1⟩ 3))) (.splitY2 .skip (.leaf ⟨-15,79⟩ ⟨106,16⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨-2,24⟩ ⟨138,-2⟩ ⟨1,0⟩ 4) (.leaf ⟨-1,4⟩ ⟨108,0⟩ ⟨1,0⟩ 6)))))
private theorem c_0 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-1015808) (16384) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨126,-8⟩ ⟨1,0⟩ 3)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,7⟩ ⟨128,-10⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨136,-16⟩ ⟨1,0⟩ 3)))) (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨94,-2⟩ ⟨1,0⟩ 6)) (.splitY2 .skip (.leaf ⟨1,87⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨-2,10⟩ ⟨126,0⟩ ⟨1,0⟩ 4) (.leaf ⟨-1,6⟩ ⟨122,0⟩ ⟨1,0⟩ 4)))))
private theorem c_1 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-1015808) (49152) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY3 t_0 t_1
private theorem c_2 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-1015808) (32768) (32768) (32768) t_2 = true := combine_splitY3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨39,122⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨-2,49⟩ ⟨64,0⟩ ⟨0,0⟩ 4))
private theorem c_3 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-950272) (32768) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-983040) (32768) (65536) (32768) t_4 = true := combine_splitX3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨-1,3⟩ ⟨126,-2⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨136,-20⟩ ⟨1,0⟩ 5))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,10⟩ ⟨118,-4⟩ ⟨1,0⟩ 3))) (.splitX2 (.leaf ⟨0,1⟩ ⟨120,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,4⟩ ⟨128,0⟩ ⟨1,0⟩ 4)))))
private theorem c_5 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-1015808) (81920) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨0,5⟩ ⟨128,-8⟩ ⟨1,0⟩ 5) (.leaf ⟨0,1⟩ ⟨128,-2⟩ ⟨1,0⟩ 7))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-1,4⟩ ⟨120,-8⟩ ⟨1,0⟩ 3))) (.splitX2 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,1⟩ ⟨130,0⟩ ⟨1,0⟩ 4)))))
private theorem c_6 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-1015808) (114688) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY3 t_5 t_6
private theorem c_7 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-1015808) (98304) (32768) (32768) t_7 = true := combine_splitY3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨128,8⟩ ⟨1,0⟩ 4) (.leaf ⟨0,1⟩ ⟨144,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨170,32⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨136,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,1⟩ ⟨144,4⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨174,32⟩ ⟨1,0⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨164,16⟩ ⟨1,0⟩ 5) (.leaf ⟨-2,4⟩ ⟨160,32⟩ ⟨1,0⟩ 5)))
private theorem c_8 : checkTwoVarTree true (278528) (933888) (16384) (16384) (-950272) (98304) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.leaf ⟨-4,97⟩ ⟨128,0⟩ ⟨0,0⟩ 5)
private theorem c_9 : checkTwoVarTree true (311296) (933888) (16384) (16384) (-950272) (98304) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-950272) (98304) (32768) (32768) t_10 = true := combine_splitX2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitX3 t_7 t_10
private theorem c_11 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-983040) (98304) (65536) (32768) t_11 = true := combine_splitX3 (by decide) c_7 c_10
private def t_12 : TwoVarTree := .splitY3 t_4 t_11
private theorem c_12 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-983040) (65536) (65536) (65536) t_12 = true := combine_splitY3 (by decide) c_4 c_11
private def t_13 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,42⟩ ⟨180,6⟩ ⟨0,1⟩ 3)) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨152,-20⟩ ⟨1,0⟩ 4))) (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨122,-4⟩ ⟨1,0⟩ 3)) (.leaf ⟨1,3⟩ ⟨136,-18⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨144,16⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,3⟩ ⟨136,-20⟩ ⟨1,0⟩ 4) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨160,16⟩ ⟨1,0⟩ 3))))
private theorem c_13 : checkTwoVarTree true (278528) (966656) (16384) (16384) (-1015808) (32768) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨104,-8⟩ ⟨1,0⟩ 4))) (.leaf ⟨0,0⟩ ⟨134,0⟩ ⟨1,0⟩ 5)) (.splitX3 (.splitX2 .skip (.leaf ⟨-2,39⟩ ⟨172,8⟩ ⟨0,1⟩ 3)) (.leaf ⟨0,0⟩ ⟨154,-2⟩ ⟨1,0⟩ 4))) (.splitY3 (.splitX3 (.leaf ⟨0,37⟩ ⟨192,8⟩ ⟨0,1⟩ 6) (.leaf ⟨0,0⟩ ⟨170,16⟩ ⟨1,0⟩ 3)) (.splitX3 (.leaf ⟨-4,33⟩ ⟨182,20⟩ ⟨0,1⟩ 5) (.leaf ⟨0,0⟩ ⟨164,32⟩ ⟨1,0⟩ 3))))
private theorem c_14 : checkTwoVarTree true (311296) (966656) (16384) (16384) (-1015808) (32768) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-1015808) (32768) (32768) (32768) t_15 = true := combine_splitX2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3))
private theorem c_16 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-950272) (32768) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX3 t_15 t_16
private theorem c_17 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-983040) (32768) (65536) (32768) t_17 = true := combine_splitX3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨144,0⟩ ⟨1,0⟩ 4)) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨148,0⟩ ⟨1,0⟩ 5))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨124,4⟩ ⟨1,0⟩ 4) (.leaf ⟨0,1⟩ ⟨136,-4⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,2⟩ ⟨154,30⟩ ⟨1,0⟩ 3)) (.splitX3 (.leaf ⟨0,1⟩ ⟨136,0⟩ ⟨1,0⟩ 7) (.leaf ⟨0,1⟩ ⟨172,16⟩ ⟨1,0⟩ 3))))
private theorem c_18 : checkTwoVarTree true (278528) (966656) (16384) (16384) (-1015808) (98304) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,8⟩ ⟨124,-2⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,2⟩ ⟨146,16⟩ ⟨1,0⟩ 4)) (.splitX3 (.splitX2 .skip (.leaf ⟨2,5⟩ ⟨144,-24⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨156,16⟩ ⟨1,0⟩ 4)))
private theorem c_19 : checkTwoVarTree true (311296) (958464) (16384) (8192) (-1015808) (98304) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨144,0⟩ ⟨1,0⟩ 3) (.leaf ⟨0,1⟩ ⟨146,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨172,32⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨144,8⟩ ⟨1,0⟩ 3) (.leaf ⟨0,1⟩ ⟨140,16⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,2⟩ ⟨182,32⟩ ⟨1,0⟩ 3)))
private theorem c_20 : checkTwoVarTree true (311296) (974848) (16384) (8192) (-1015808) (98304) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitY2 t_19 t_20
private theorem c_21 : checkTwoVarTree true (311296) (966656) (16384) (16384) (-1015808) (98304) (32768) (32768) t_21 = true := combine_splitY2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitX2 t_18 t_21
private theorem c_22 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-1015808) (98304) (32768) (32768) t_22 = true := combine_splitX2 (by decide) c_18 c_21
private def t_23 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨174,48⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨168,0⟩ ⟨1,-1⟩ 5)) (.leaf ⟨-5,44⟩ ⟨112,2⟩ ⟨0,0⟩ 4))
private theorem c_23 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-950272) (98304) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX3 t_22 t_23
private theorem c_24 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-983040) (98304) (65536) (32768) t_24 = true := combine_splitX3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitY3 t_17 t_24
private theorem c_25 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-983040) (65536) (65536) (65536) t_25 = true := combine_splitY3 (by decide) c_17 c_24
private def t_26 : TwoVarTree := .splitY2 t_12 t_25
private theorem c_26 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-983040) (65536) (65536) (65536) t_26 = true := combine_splitY2 (by decide) c_12 c_25
private def t_27 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨108,4⟩ ⟨-5,-144⟩ ⟨0,0⟩ 4) (.leaf ⟨116,-2⟩ ⟨-25,-160⟩ ⟨0,0⟩ 7))) (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 4) (.leaf ⟨3,86⟩ ⟨126,-16⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 4) (.leaf ⟨-1,10⟩ ⟨126,0⟩ ⟨1,0⟩ 4)))))
private theorem c_27 : checkTwoVarTree true (344064) (925696) (16384) (8192) (-1015808) (32768) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨1,3⟩ ⟨120,-46⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 5)))) (.leaf ⟨-5,40⟩ ⟨68,6⟩ ⟨0,0⟩ 6)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨120,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨130,0⟩ ⟨1,0⟩ 4))))
private theorem c_28 : checkTwoVarTree true (344064) (942080) (16384) (8192) (-1015808) (32768) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitY2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (344064) (933888) (16384) (16384) (-1015808) (32768) (32768) (32768) t_29 = true := combine_splitY2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨-12,91⟩ ⟨136,4⟩ ⟨0,0⟩ 5)) (.splitX3 .skip (.leaf ⟨-3,46⟩ ⟨64,0⟩ ⟨0,0⟩ 4))) (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨98,-16⟩ ⟨1,0⟩ 5)) (.leaf ⟨1,38⟩ ⟨200,20⟩ ⟨0,1⟩ 3)) (.leaf ⟨-12,65⟩ ⟨120,6⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,12⟩ ⟨130,-10⟩ ⟨1,0⟩ 5)) (.leaf ⟨5,29⟩ ⟨184,36⟩ ⟨0,1⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 5))))
private theorem c_30 : checkTwoVarTree true (376832) (933888) (16384) (16384) (-1015808) (32768) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX2 t_29 t_30
private theorem c_31 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-1015808) (32768) (32768) (32768) t_31 = true := combine_splitX2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitX2 (.leaf ⟨2,83⟩ ⟨136,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨-2,35⟩ ⟨64,8⟩ ⟨0,0⟩ 3))
private theorem c_32 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-950272) (32768) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX3 t_31 t_32
private theorem c_33 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-983040) (32768) (65536) (32768) t_33 = true := combine_splitX3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨0,51⟩ ⟨160,4⟩ ⟨0,1⟩ 2) (.leaf ⟨2,4⟩ ⟨128,-20⟩ ⟨1,0⟩ 3)) (.leaf ⟨2,52⟩ ⟨174,2⟩ ⟨0,1⟩ 3))) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,12⟩ ⟨128,2⟩ ⟨1,0⟩ 3)) (.splitY2 (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.leaf ⟨1,4⟩ ⟨128,0⟩ ⟨1,0⟩ 3)))))
private theorem c_34 : checkTwoVarTree true (344064) (925696) (16384) (8192) (-1015808) (98304) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨138,0⟩ ⟨1,0⟩ 3))) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨152,-16⟩ ⟨1,0⟩ 8)))
private theorem c_35 : checkTwoVarTree true (344064) (942080) (16384) (8192) (-1015808) (98304) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitY2 t_34 t_35
private theorem c_36 : checkTwoVarTree true (344064) (933888) (16384) (16384) (-1015808) (98304) (32768) (32768) t_36 = true := combine_splitY2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨-3,46⟩ ⟨64,0⟩ ⟨0,0⟩ 6)) (.splitX3 .skip (.leaf ⟨2,52⟩ ⟨178,0⟩ ⟨0,1⟩ 4))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-3,33⟩ ⟨176,36⟩ ⟨0,1⟩ 3) (.leaf ⟨1,4⟩ ⟨134,-24⟩ ⟨1,0⟩ 6)) (.leaf ⟨0,0⟩ ⟨156,0⟩ ⟨1,0⟩ 5)) (.splitX3 (.splitX2 (.leaf ⟨-5,42⟩ ⟨176,18⟩ ⟨0,1⟩ 3) (.leaf ⟨0,4⟩ ⟨120,0⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3))))
private theorem c_37 : checkTwoVarTree true (376832) (933888) (16384) (16384) (-1015808) (98304) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-1015808) (98304) (32768) (32768) t_38 = true := combine_splitX2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨-3,-128⟩ ⟨0,0⟩ 4) (.leaf ⟨-4,69⟩ ⟨142,2⟩ ⟨0,0⟩ 5))
private theorem c_39 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-950272) (98304) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX3 t_38 t_39
private theorem c_40 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-983040) (98304) (65536) (32768) t_40 = true := combine_splitX3 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitY3 t_33 t_40
private theorem c_41 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-983040) (65536) (65536) (65536) t_41 = true := combine_splitY3 (by decide) c_33 c_40
private def t_42 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 4) (.splitY2 (.leaf ⟨0,0⟩ ⟨112,-14⟩ ⟨1,0⟩ 5) (.leaf ⟨1,2⟩ ⟨122,-12⟩ ⟨1,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨1,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨0,4⟩ ⟨124,-16⟩ ⟨1,0⟩ 4) (.splitY2 (.leaf ⟨1,4⟩ ⟨120,-6⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨126,-8⟩ ⟨1,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨158,0⟩ ⟨1,0⟩ 3)))
private theorem c_42 : checkTwoVarTree true (344064) (958464) (16384) (8192) (-1015808) (32768) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨132,-14⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨142,-18⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨170,16⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 6))
private theorem c_43 : checkTwoVarTree true (344064) (974848) (16384) (8192) (-1015808) (32768) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY2 t_42 t_43
private theorem c_44 : checkTwoVarTree true (344064) (966656) (16384) (16384) (-1015808) (32768) (32768) (32768) t_44 = true := combine_splitY2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨5,8⟩ ⟨152,-74⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨112,-2⟩ ⟨1,0⟩ 3)) (.leaf ⟨-1,12⟩ ⟨130,0⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨148,16⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨120,0⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨118,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨162,16⟩ ⟨1,0⟩ 3)))
private theorem c_45 : checkTwoVarTree true (376832) (958464) (16384) (8192) (-1015808) (32768) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3))
private theorem c_46 : checkTwoVarTree true (376832) (974848) (16384) (8192) (-1015808) (32768) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY2 t_45 t_46
private theorem c_47 : checkTwoVarTree true (376832) (966656) (16384) (16384) (-1015808) (32768) (32768) (32768) t_47 = true := combine_splitY2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitX2 t_44 t_47
private theorem c_48 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-1015808) (32768) (32768) (32768) t_48 = true := combine_splitX2 (by decide) c_44 c_47
private def t_49 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨196,64⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨216,72⟩ ⟨1,0⟩ 3))
private theorem c_49 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-950272) (32768) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-983040) (32768) (65536) (32768) t_50 = true := combine_splitX3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,4⟩ ⟨120,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,4⟩ ⟨128,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨148,16⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,4⟩ ⟨128,0⟩ ⟨1,0⟩ 3) (.leaf ⟨0,1⟩ ⟨132,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨160,16⟩ ⟨1,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 5))
private theorem c_51 : checkTwoVarTree true (344064) (966656) (16384) (16384) (-1015808) (98304) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨134,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨176,16⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨168,16⟩ ⟨1,0⟩ 6))
private theorem c_52 : checkTwoVarTree true (376832) (966656) (16384) (16384) (-1015808) (98304) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX2 t_51 t_52
private theorem c_53 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-1015808) (98304) (32768) (32768) t_53 = true := combine_splitX2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := (.splitX2 (.leaf ⟨2,45⟩ ⟨122,-14⟩ ⟨0,0⟩ 3) (.leaf ⟨2,13⟩ ⟨48,0⟩ ⟨0,0⟩ 3))
private theorem c_54 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-950272) (98304) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX3 t_53 t_54
private theorem c_55 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-983040) (98304) (65536) (32768) t_55 = true := combine_splitX3 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitY3 t_50 t_55
private theorem c_56 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-983040) (65536) (65536) (65536) t_56 = true := combine_splitY3 (by decide) c_50 c_55
private def t_57 : TwoVarTree := .splitY2 t_41 t_56
private theorem c_57 : checkTwoVarTree true (360448) (950272) (32768) (32768) (-983040) (65536) (65536) (65536) t_57 = true := combine_splitY2 (by decide) c_41 c_56
private def t_58 : TwoVarTree := .splitX2 t_26 t_57
private theorem c_58 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-983040) (65536) (65536) (65536) t_58 = true := combine_splitX2 (by decide) c_26 c_57
private def t_59 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)
private theorem c_59 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-851968) (65536) (65536) (65536) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-917504) (65536) (131072) (65536) t_60 = true := combine_splitX3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨1,0⟩ 4))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨134,10⟩ ⟨1,0⟩ 4)))) (.splitY2 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨132,0⟩ ⟨1,0⟩ 5) (.leaf ⟨0,1⟩ ⟨134,0⟩ ⟨1,0⟩ 4))))) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨132,0⟩ ⟨1,0⟩ 8) (.leaf ⟨0,1⟩ ⟨138,-4⟩ ⟨1,0⟩ 4))))))
private theorem c_61 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-1015808) (163840) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨124,16⟩ ⟨1,0⟩ 4) (.leaf ⟨0,1⟩ ⟨144,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨176,32⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨128,8⟩ ⟨1,0⟩ 4) (.leaf ⟨0,1⟩ ⟨136,10⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,6⟩ ⟨182,30⟩ ⟨1,0⟩ 3)))
private theorem c_62 : checkTwoVarTree true (278528) (925696) (16384) (8192) (-950272) (163840) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitY3 (.leaf ⟨0,1⟩ ⟨170,16⟩ ⟨1,0⟩ 5) (.splitX3 (.leaf ⟨0,1⟩ ⟨160,10⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨180,0⟩ ⟨1,-1⟩ 3)))
private theorem c_63 : checkTwoVarTree true (278528) (942080) (16384) (8192) (-950272) (163840) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitY2 t_62 t_63
private theorem c_64 : checkTwoVarTree true (278528) (933888) (16384) (16384) (-950272) (163840) (32768) (32768) t_64 = true := combine_splitY2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨-1,47⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨-1,46⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨120,0⟩ ⟨1,-1⟩ 5))) (.leaf ⟨-3,65⟩ ⟨128,0⟩ ⟨0,0⟩ 7))
private theorem c_65 : checkTwoVarTree true (311296) (933888) (16384) (16384) (-950272) (163840) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitX2 t_64 t_65
private theorem c_66 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-950272) (163840) (32768) (32768) t_66 = true := combine_splitX2 (by decide) c_64 c_65
private def t_67 : TwoVarTree := .splitX3 t_61 t_66
private theorem c_67 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-983040) (163840) (65536) (32768) t_67 = true := combine_splitX3 (by decide) c_61 c_66
private def t_68 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨144,20⟩ ⟨1,0⟩ 4))) .skip))) .skip)
private theorem c_68 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-1015808) (229376) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨0,2⟩ ⟨146,-26⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,3⟩ ⟨118,-24⟩ ⟨1,-1⟩ 3))) (.splitY2 (.leaf ⟨1,1⟩ ⟨106,-32⟩ ⟨1,-1⟩ 4) (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨152,24⟩ ⟨1,0⟩ 2)) (.leaf ⟨0,1⟩ ⟨80,0⟩ ⟨1,-1⟩ 6)))) (.leaf ⟨0,1⟩ ⟨122,0⟩ ⟨1,-1⟩ 6))
private theorem c_69 : checkTwoVarTree true (278528) (925696) (16384) (8192) (-950272) (212992) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitX3 (.splitY3 (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.leaf ⟨-2,6⟩ ⟨110,0⟩ ⟨1,-1⟩ 3)))) .skip) (.splitX2 (.leaf ⟨0,1⟩ ⟨136,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨1,-1⟩ 3)))
private theorem c_70 : checkTwoVarTree true (278528) (925696) (16384) (8192) (-950272) (245760) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitY3 t_69 t_70
private theorem c_71 : checkTwoVarTree true (278528) (925696) (16384) (8192) (-950272) (229376) (32768) (32768) t_71 = true := combine_splitY3 (by decide) c_69 c_70
private def t_72 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨134,-16⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,6⟩ ⟨136,-16⟩ ⟨1,-1⟩ 4)) (.leaf ⟨0,1⟩ ⟨164,16⟩ ⟨1,-1⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨-1,5⟩ ⟨112,0⟩ ⟨1,-1⟩ 5) (.leaf ⟨0,5⟩ ⟨110,0⟩ ⟨1,-1⟩ 4)) (.leaf ⟨0,1⟩ ⟨164,16⟩ ⟨1,-1⟩ 4)))
private theorem c_72 : checkTwoVarTree true (278528) (942080) (16384) (8192) (-950272) (229376) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (278528) (933888) (16384) (16384) (-950272) (229376) (32768) (32768) t_73 = true := combine_splitY2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨138,16⟩ ⟨1,0⟩ 4) (.leaf ⟨0,3⟩ ⟨152,4⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨132,0⟩ ⟨1,-1⟩ 4)) (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨-2,11⟩ ⟨144,38⟩ ⟨1,0⟩ 3) (.leaf ⟨2,1⟩ ⟨122,-28⟩ ⟨1,-1⟩ 3))) (.leaf ⟨0,1⟩ ⟨134,16⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨136,0⟩ ⟨1,-1⟩ 4)))
private theorem c_74 : checkTwoVarTree true (311296) (925696) (16384) (8192) (-950272) (229376) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨160,36⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨148,16⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨-1,5⟩ ⟨132,56⟩ ⟨1,0⟩ 3) (.leaf ⟨0,6⟩ ⟨144,-16⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,4⟩ ⟨180,16⟩ ⟨1,-1⟩ 3)))
private theorem c_75 : checkTwoVarTree true (311296) (942080) (16384) (8192) (-950272) (229376) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitY2 t_74 t_75
private theorem c_76 : checkTwoVarTree true (311296) (933888) (16384) (16384) (-950272) (229376) (32768) (32768) t_76 = true := combine_splitY2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .splitX2 t_73 t_76
private theorem c_77 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-950272) (229376) (32768) (32768) t_77 = true := combine_splitX2 (by decide) c_73 c_76
private def t_78 : TwoVarTree := .splitX3 t_68 t_77
private theorem c_78 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-983040) (229376) (65536) (32768) t_78 = true := combine_splitX3 (by decide) c_68 c_77
private def t_79 : TwoVarTree := .splitY3 t_67 t_78
private theorem c_79 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-983040) (196608) (65536) (65536) t_79 = true := combine_splitY3 (by decide) c_67 c_78
private def t_80 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨148,-2⟩ ⟨1,0⟩ 6)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨128,18⟩ ⟨1,0⟩ 3) (.splitY2 (.leaf ⟨0,1⟩ ⟨132,16⟩ ⟨1,0⟩ 3) (.leaf ⟨0,1⟩ ⟨108,-18⟩ ⟨1,-1⟩ 3))))) (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨134,10⟩ ⟨1,0⟩ 5) (.leaf ⟨0,1⟩ ⟨158,32⟩ ⟨1,0⟩ 3)) (.splitX3 .skip (.leaf ⟨-1,5⟩ ⟨150,-16⟩ ⟨1,-1⟩ 7))))
private theorem c_80 : checkTwoVarTree true (278528) (966656) (16384) (16384) (-1015808) (163840) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨156,20⟩ ⟨1,0⟩ 5)) (.splitX3 .skip (.leaf ⟨-1,4⟩ ⟨158,20⟩ ⟨1,0⟩ 5))) (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨142,24⟩ ⟨1,0⟩ 5) (.leaf ⟨-2,8⟩ ⟨186,48⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨160,16⟩ ⟨1,0⟩ 6)))
private theorem c_81 : checkTwoVarTree true (311296) (966656) (16384) (16384) (-1015808) (163840) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX2 t_80 t_81
private theorem c_82 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-1015808) (163840) (32768) (32768) t_82 = true := combine_splitX2 (by decide) c_80 c_81
private def t_83 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨108,0⟩ ⟨1,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨160,32⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 5)) (.leaf ⟨0,0⟩ ⟨168,16⟩ ⟨1,-1⟩ 5)) (.splitY2 (.leaf ⟨-3,42⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨150,16⟩ ⟨1,-1⟩ 4)))
private theorem c_83 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-950272) (163840) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitX3 t_82 t_83
private theorem c_84 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-983040) (163840) (65536) (32768) t_84 = true := combine_splitX3 (by decide) c_82 c_83
private def t_85 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,3⟩ ⟨134,-36⟩ ⟨1,-1⟩ 7) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,5⟩ ⟨152,-28⟩ ⟨1,-1⟩ 3)) .skip) (.leaf ⟨1,3⟩ ⟨144,-34⟩ ⟨1,-1⟩ 3)))) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨1,3⟩ ⟨134,-32⟩ ⟨1,-1⟩ 7)))) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,2⟩ ⟨126,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,2⟩ ⟨114,0⟩ ⟨1,-1⟩ 4))) (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨140,-16⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,2⟩ ⟨146,-8⟩ ⟨1,-1⟩ 4)))))
private theorem c_85 : checkTwoVarTree true (278528) (966656) (16384) (16384) (-1015808) (229376) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,11⟩ ⟨174,-10⟩ ⟨1,0⟩ 5)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,5⟩ ⟨140,-36⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,3⟩ ⟨138,-36⟩ ⟨1,-1⟩ 4)))) (.splitY3 (.splitX3 (.leaf ⟨0,3⟩ ⟨132,-24⟩ ⟨1,-1⟩ 5) (.leaf ⟨-1,3⟩ ⟨118,0⟩ ⟨1,-1⟩ 6)) (.splitX3 .skip (.leaf ⟨0,2⟩ ⟨152,-16⟩ ⟨1,-1⟩ 4))))
private theorem c_86 : checkTwoVarTree true (311296) (966656) (16384) (16384) (-1015808) (229376) (32768) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitX2 t_85 t_86
private theorem c_87 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-1015808) (229376) (32768) (32768) t_87 = true := combine_splitX2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨154,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨194,32⟩ ⟨1,-1⟩ 3)) (.splitX3 (.leaf ⟨0,1⟩ ⟨152,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨-2,4⟩ ⟨174,46⟩ ⟨1,-1⟩ 3))) (.leaf ⟨2,43⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitY2 (.splitY3 (.leaf ⟨0,4⟩ ⟨172,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨168,0⟩ ⟨1,-1⟩ 5)) (.leaf ⟨0,2⟩ ⟨186,26⟩ ⟨1,-1⟩ 4)))
private theorem c_88 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-950272) (229376) (32768) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitX3 t_87 t_88
private theorem c_89 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-983040) (229376) (65536) (32768) t_89 = true := combine_splitX3 (by decide) c_87 c_88
private def t_90 : TwoVarTree := .splitY3 t_84 t_89
private theorem c_90 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-983040) (196608) (65536) (65536) t_90 = true := combine_splitY3 (by decide) c_84 c_89
private def t_91 : TwoVarTree := .splitY2 t_79 t_90
private theorem c_91 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-983040) (196608) (65536) (65536) t_91 = true := combine_splitY2 (by decide) c_79 c_90
private def t_92 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨2,7⟩ ⟨136,-20⟩ ⟨1,0⟩ 3)) (.splitY2 (.leaf ⟨1,3⟩ ⟨122,-6⟩ ⟨1,0⟩ 4) (.leaf ⟨0,2⟩ ⟨128,0⟩ ⟨1,0⟩ 3)))) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨128,0⟩ ⟨1,0⟩ 3))))) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨138,0⟩ ⟨1,0⟩ 3) (.leaf ⟨0,1⟩ ⟨150,-4⟩ ⟨1,0⟩ 3))) (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨136,2⟩ ⟨1,0⟩ 3) (.leaf ⟨0,1⟩ ⟨144,2⟩ ⟨1,0⟩ 3)))))
private theorem c_92 : checkTwoVarTree true (344064) (933888) (16384) (16384) (-1015808) (163840) (32768) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨-7,43⟩ ⟨178,36⟩ ⟨0,1⟩ 7)) (.splitX3 .skip (.splitX2 (.leaf ⟨-12,33⟩ ⟨160,68⟩ ⟨0,1⟩ 3) (.leaf ⟨0,1⟩ ⟨138,0⟩ ⟨1,0⟩ 4)))) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨130,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨150,16⟩ ⟨1,0⟩ 6)) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨152,16⟩ ⟨1,0⟩ 6))))
private theorem c_93 : checkTwoVarTree true (376832) (933888) (16384) (16384) (-1015808) (163840) (32768) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX2 t_92 t_93
private theorem c_94 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-1015808) (163840) (32768) (32768) t_94 = true := combine_splitX2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 6)) (.leaf ⟨0,0⟩ ⟨190,32⟩ ⟨1,0⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨192,56⟩ ⟨1,0⟩ 3)))
private theorem c_95 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-950272) (163840) (32768) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitX3 t_94 t_95
private theorem c_96 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-983040) (163840) (65536) (32768) t_96 = true := combine_splitX3 (by decide) c_94 c_95
private def t_97 : TwoVarTree := (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨136,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,1⟩ ⟨144,0⟩ ⟨1,0⟩ 3))) (.splitX3 .skip (.splitX2 (.leaf ⟨1,3⟩ ⟨130,4⟩ ⟨1,0⟩ 4) (.leaf ⟨0,1⟩ ⟨126,18⟩ ⟨1,0⟩ 4)))))
private theorem c_97 : checkTwoVarTree true (344064) (933888) (16384) (16384) (-1015808) (229376) (32768) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨136,2⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨144,-4⟩ ⟨1,0⟩ 8))) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨144,-2⟩ ⟨1,0⟩ 3))))) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨138,22⟩ ⟨1,0⟩ 3) (.leaf ⟨0,1⟩ ⟨146,28⟩ ⟨1,0⟩ 3))) (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨144,8⟩ ⟨1,0⟩ 3) (.leaf ⟨0,1⟩ ⟨152,16⟩ ⟨1,0⟩ 3)))))
private theorem c_98 : checkTwoVarTree true (376832) (933888) (16384) (16384) (-1015808) (229376) (32768) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitX2 t_97 t_98
private theorem c_99 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-1015808) (229376) (32768) (32768) t_99 = true := combine_splitX2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨150,16⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨154,0⟩ ⟨1,-1⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨152,0⟩ ⟨1,0⟩ 3) (.leaf ⟨0,1⟩ ⟨142,24⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨212,36⟩ ⟨1,0⟩ 3)))
private theorem c_100 : checkTwoVarTree true (344064) (925696) (16384) (8192) (-950272) (229376) (32768) (32768) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,2⟩ ⟨150,-16⟩ ⟨1,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨176,16⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨126,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,2⟩ ⟨128,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨184,16⟩ ⟨1,-1⟩ 3)))
private theorem c_101 : checkTwoVarTree true (344064) (942080) (16384) (8192) (-950272) (229376) (32768) (32768) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitY2 t_100 t_101
private theorem c_102 : checkTwoVarTree true (344064) (933888) (16384) (16384) (-950272) (229376) (32768) (32768) t_102 = true := combine_splitY2 (by decide) c_100 c_101
private def t_103 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.splitX3 (.leaf ⟨0,1⟩ ⟨156,32⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨1,-1⟩ 3))) (.splitY3 (.leaf ⟨-3,42⟩ ⟨116,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨120,0⟩ ⟨1,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨194,32⟩ ⟨1,-1⟩ 3))))
private theorem c_103 : checkTwoVarTree true (376832) (933888) (16384) (16384) (-950272) (229376) (32768) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitX2 t_102 t_103
private theorem c_104 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-950272) (229376) (32768) (32768) t_104 = true := combine_splitX2 (by decide) c_102 c_103
private def t_105 : TwoVarTree := .splitX3 t_99 t_104
private theorem c_105 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-983040) (229376) (65536) (32768) t_105 = true := combine_splitX3 (by decide) c_99 c_104
private def t_106 : TwoVarTree := .splitY3 t_96 t_105
private theorem c_106 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-983040) (196608) (65536) (65536) t_106 = true := combine_splitY3 (by decide) c_96 c_105
private def t_107 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨132,0⟩ ⟨1,0⟩ 3) (.leaf ⟨0,1⟩ ⟨152,-18⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,8⟩ ⟨186,12⟩ ⟨1,0⟩ 3)) (.splitX3 (.leaf ⟨0,1⟩ ⟨144,0⟩ ⟨1,0⟩ 5) (.leaf ⟨0,1⟩ ⟨168,16⟩ ⟨1,0⟩ 3))) (.splitY3 (.leaf ⟨0,1⟩ ⟨170,16⟩ ⟨1,0⟩ 4) (.leaf ⟨0,1⟩ ⟨164,32⟩ ⟨1,0⟩ 4)))
private theorem c_107 : checkTwoVarTree true (344064) (966656) (16384) (16384) (-1015808) (163840) (32768) (32768) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 5) (.leaf ⟨0,1⟩ ⟨164,8⟩ ⟨1,0⟩ 6)) (.leaf ⟨0,0⟩ ⟨176,32⟩ ⟨1,0⟩ 4))
private theorem c_108 : checkTwoVarTree true (376832) (966656) (16384) (16384) (-1015808) (163840) (32768) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitX2 t_107 t_108
private theorem c_109 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-1015808) (163840) (32768) (32768) t_109 = true := combine_splitX2 (by decide) c_107 c_108
private def t_110 : TwoVarTree := (.splitX2 (.leaf ⟨2,45⟩ ⟨136,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨2,13⟩ ⟨50,-4⟩ ⟨0,0⟩ 3))
private theorem c_110 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-950272) (163840) (32768) (32768) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitX3 t_109 t_110
private theorem c_111 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-983040) (163840) (65536) (32768) t_111 = true := combine_splitX3 (by decide) c_109 c_110
private def t_112 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨2,7⟩ ⟨176,-8⟩ ⟨1,0⟩ 3) (.leaf ⟨0,2⟩ ⟨114,-6⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,1⟩ ⟨168,16⟩ ⟨1,0⟩ 3))) (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨0,2⟩ ⟨142,-48⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,5⟩ ⟨118,0⟩ ⟨1,-1⟩ 4)) (.leaf ⟨0,7⟩ ⟨144,-16⟩ ⟨1,-1⟩ 4))))
private theorem c_112 : checkTwoVarTree true (344064) (958464) (16384) (8192) (-1015808) (229376) (32768) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨100,0⟩ ⟨1,-1⟩ 5) (.leaf ⟨0,1⟩ ⟨126,-12⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,1⟩ ⟨130,0⟩ ⟨1,-1⟩ 5)) (.splitX3 (.leaf ⟨0,2⟩ ⟨134,-10⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨136,0⟩ ⟨1,-1⟩ 4)))
private theorem c_113 : checkTwoVarTree true (344064) (974848) (16384) (8192) (-1015808) (229376) (32768) (32768) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitY2 t_112 t_113
private theorem c_114 : checkTwoVarTree true (344064) (966656) (16384) (16384) (-1015808) (229376) (32768) (32768) t_114 = true := combine_splitY2 (by decide) c_112 c_113
private def t_115 : TwoVarTree := (.splitY2 (.leaf ⟨0,1⟩ ⟨166,16⟩ ⟨1,0⟩ 6) (.splitY3 (.leaf ⟨-2,6⟩ ⟨190,54⟩ ⟨1,0⟩ 3) (.leaf ⟨0,1⟩ ⟨152,0⟩ ⟨1,-1⟩ 5)))
private theorem c_115 : checkTwoVarTree true (376832) (966656) (16384) (16384) (-1015808) (229376) (32768) (32768) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := .splitX2 t_114 t_115
private theorem c_116 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-1015808) (229376) (32768) (32768) t_116 = true := combine_splitX2 (by decide) c_114 c_115
private def t_117 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨152,32⟩ ⟨1,-1⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4))
private theorem c_117 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-950272) (229376) (32768) (32768) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := .splitX3 t_116 t_117
private theorem c_118 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-983040) (229376) (65536) (32768) t_118 = true := combine_splitX3 (by decide) c_116 c_117
private def t_119 : TwoVarTree := .splitY3 t_111 t_118
private theorem c_119 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-983040) (196608) (65536) (65536) t_119 = true := combine_splitY3 (by decide) c_111 c_118
private def t_120 : TwoVarTree := .splitY2 t_106 t_119
private theorem c_120 : checkTwoVarTree true (360448) (950272) (32768) (32768) (-983040) (196608) (65536) (65536) t_120 = true := combine_splitY2 (by decide) c_106 c_119
private def t_121 : TwoVarTree := .splitX2 t_91 t_120
private theorem c_121 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-983040) (196608) (65536) (65536) t_121 = true := combine_splitX2 (by decide) c_91 c_120
private def t_122 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨5,58⟩ ⟨118,-10⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨216,36⟩ ⟨1,-1⟩ 8)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨3,27⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_122 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-851968) (196608) (65536) (65536) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,7⟩ ⟨174,-32⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,13⟩ ⟨144,0⟩ ⟨0,-1⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_123 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-851968) (196608) (65536) (65536) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := .splitY2 t_122 t_123
private theorem c_124 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-851968) (196608) (65536) (65536) t_124 = true := combine_splitY2 (by decide) c_122 c_123
private def t_125 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨1,-128⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨218,74⟩ ⟨1,-1⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.splitY3 (.leaf ⟨3,13⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨1,13⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))))
private theorem c_125 : checkTwoVarTree true (360448) (950272) (32768) (32768) (-851968) (196608) (65536) (65536) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := .splitX2 t_124 t_125
private theorem c_126 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-851968) (196608) (65536) (65536) t_126 = true := combine_splitX2 (by decide) c_124 c_125
private def t_127 : TwoVarTree := .splitX3 t_121 t_126
private theorem c_127 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-917504) (196608) (131072) (65536) t_127 = true := combine_splitX3 (by decide) c_121 c_126
private def t_128 : TwoVarTree := .splitY3 t_60 t_127
private theorem c_128 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-917504) (131072) (131072) (131072) t_128 = true := combine_splitY3 (by decide) c_60 c_127

def s3_tree_195 : TwoVarTree := t_128
theorem s3_cert_195 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-917504) (131072) (131072) (131072) s3_tree_195 = true := c_128

end DualSmale
