import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.leaf ⟨37,123⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY2 (.leaf ⟨25,91⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨13,46⟩ ⟨0,0⟩ ⟨64,0⟩ 4)))
private theorem c_0 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (278528) (933888) (16384) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨64,0⟩ 4) (.splitX3 (.leaf ⟨0,4⟩ ⟨1,0⟩ ⟨108,0⟩ 3) (.leaf ⟨-1,3⟩ ⟨1,0⟩ ⟨116,-8⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨-2,12⟩ ⟨1,0⟩ ⟨128,0⟩ 3) (.leaf ⟨-1,4⟩ ⟨1,0⟩ ⟨108,0⟩ 3)) (.splitX3 (.leaf ⟨0,10⟩ ⟨1,0⟩ ⟨160,-24⟩ 3) (.leaf ⟨-1,8⟩ ⟨1,0⟩ ⟨130,-4⟩ 3))))
private theorem c_1 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (311296) (925696) (16384) (8192) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,10⟩ ⟨1,0⟩ ⟨150,-32⟩ 6) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨118,0⟩ 3) (.leaf ⟨-1,10⟩ ⟨1,0⟩ ⟨130,0⟩ 3))) (.splitX2 (.leaf ⟨2,12⟩ ⟨1,0⟩ ⟨164,-26⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨132,-4⟩ 6)))
private theorem c_2 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (311296) (942080) (16384) (8192) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (311296) (933888) (16384) (16384) t_3 = true := combine_splitY3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitX3 t_0 t_3
private theorem c_4 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (294912) (933888) (32768) (16384) t_4 = true := combine_splitX3 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨20,61⟩ ⟨0,0⟩ ⟨64,0⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 7) .skip) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4))) (.splitY3 (.leaf ⟨0,95⟩ ⟨0,0⟩ ⟨124,-6⟩ 6) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨136,-4⟩ 3) .skip) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) .skip))))
private theorem c_5 : checkTwoVarTree true (-950272) (32768) (32768) (32768) (294912) (933888) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (294912) (933888) (32768) (16384) t_6 = true := combine_splitX2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitY3 (.leaf ⟨14,45⟩ ⟨0,0⟩ ⟨64,0⟩ 6) (.splitY2 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨136,0⟩ 6) (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨142,2⟩ 4)))
private theorem c_7 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (278528) (933888) (16384) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨-2,12⟩ ⟨1,0⟩ ⟨142,-6⟩ 5) (.leaf ⟨0,2⟩ ⟨1,0⟩ ⟨128,0⟩ 6)) (.splitX2 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨130,-2⟩ 5) (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨140,0⟩ 5))) (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨132,0⟩ 5) (.leaf ⟨0,4⟩ ⟨1,0⟩ ⟨156,-4⟩ 5)) (.splitX2 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨146,0⟩ 4) (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨140,16⟩ 4))))
private theorem c_8 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (311296) (933888) (16384) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX3 t_7 t_8
private theorem c_9 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (294912) (933888) (32768) (16384) t_9 = true := combine_splitX3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 6) (.leaf ⟨30,89⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5) (.leaf ⟨-2,8⟩ ⟨1,0⟩ ⟨164,30⟩ 8))) (.splitY3 (.leaf ⟨-1,45⟩ ⟨0,0⟩ ⟨66,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 7)))
private theorem c_10 : checkTwoVarTree true (-950272) (98304) (32768) (32768) (294912) (933888) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (294912) (933888) (32768) (16384) t_11 = true := combine_splitX2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitY2 t_6 t_11
private theorem c_12 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (294912) (933888) (32768) (16384) t_12 = true := combine_splitY2 (by decide) c_6 c_11
private def t_13 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨124,2⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨136,2⟩ 6)) (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨152,-16⟩ 5)) (.leaf ⟨-3,31⟩ ⟨0,1⟩ ⟨188,32⟩ 5))
private theorem c_13 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (278528) (966656) (16384) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨114,0⟩ 6) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨136,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3))) (.splitX2 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨134,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨144,0⟩ 5))) (.leaf ⟨-4,35⟩ ⟨0,1⟩ ⟨206,28⟩ 5))
private theorem c_14 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (311296) (966656) (16384) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (294912) (966656) (32768) (16384) t_15 = true := combine_splitX3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .skip
private theorem c_16 : checkTwoVarTree true (-950272) (32768) (32768) (32768) (294912) (966656) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (294912) (966656) (32768) (16384) t_17 = true := combine_splitX2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨152,2⟩ 7) (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨154,16⟩ 5)) (.splitY3 (.leaf ⟨-7,29⟩ ⟨0,1⟩ ⟨180,58⟩ 4) (.leaf ⟨-4,32⟩ ⟨0,1⟩ ⟨178,32⟩ 5))) (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,2⟩ ⟨1,0⟩ ⟨172,16⟩ 6) (.leaf ⟨0,4⟩ ⟨1,0⟩ ⟨172,32⟩ 5)) .skip) .skip))
private theorem c_18 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (294912) (966656) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (294912) (966656) (32768) (16384) t_19 = true := combine_splitY2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitY3 t_12 t_19
private theorem c_20 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (294912) (950272) (32768) (32768) t_20 = true := combine_splitY3 (by decide) c_12 c_19
private def t_21 : TwoVarTree := (.splitY3 (.leaf ⟨96,-4⟩ ⟨0,0⟩ ⟨-15,-144⟩ 6) (.splitY2 (.splitX2 (.leaf ⟨5,64⟩ ⟨0,0⟩ ⟨106,-16⟩ 4) (.leaf ⟨-5,40⟩ ⟨0,0⟩ ⟨68,6⟩ 6)) (.splitX2 (.leaf ⟨0,6⟩ ⟨1,0⟩ ⟨130,-8⟩ 7) (.leaf ⟨-9,40⟩ ⟨0,0⟩ ⟨72,12⟩ 6))))
private theorem c_21 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (344064) (933888) (16384) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.leaf ⟨-6,93⟩ ⟨0,0⟩ ⟨128,0⟩ 4)
private theorem c_22 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (376832) (925696) (16384) (8192) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,8⟩ ⟨1,0⟩ ⟨128,-4⟩ 4) (.leaf ⟨1,4⟩ ⟨1,0⟩ ⟨112,-8⟩ 4)) (.splitX3 (.leaf ⟨0,2⟩ ⟨1,0⟩ ⟨142,-16⟩ 4) (.leaf ⟨0,8⟩ ⟨1,0⟩ ⟨124,-4⟩ 4))) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨122,0⟩ 4) (.leaf ⟨1,10⟩ ⟨1,0⟩ ⟨158,-18⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨134,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨120,0⟩ 4))))
private theorem c_23 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (376832) (942080) (16384) (8192) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY3 t_22 t_23
private theorem c_24 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (376832) (933888) (16384) (16384) t_24 = true := combine_splitY3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitX3 t_21 t_24
private theorem c_25 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (360448) (933888) (32768) (16384) t_25 = true := combine_splitX3 (by decide) c_21 c_24
private def t_26 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨100,-4⟩ ⟨0,0⟩ ⟨-21,-144⟩ 6) .skip) .skip)
private theorem c_26 : checkTwoVarTree true (-950272) (32768) (32768) (32768) (360448) (933888) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX2 t_25 t_26
private theorem c_27 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (360448) (933888) (32768) (16384) t_27 = true := combine_splitX2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := (.splitY3 (.leaf ⟨-1,45⟩ ⟨0,1⟩ ⟨176,14⟩ 4) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨124,0⟩ 6) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨138,0⟩ 7)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5)))
private theorem c_28 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (344064) (933888) (16384) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨-6,35⟩ ⟨0,0⟩ ⟨60,4⟩ 4) (.leaf ⟨-6,79⟩ ⟨0,0⟩ ⟨130,-2⟩ 4)) (.splitX2 (.leaf ⟨-10,39⟩ ⟨0,0⟩ ⟨70,10⟩ 4) (.leaf ⟨-2,31⟩ ⟨0,0⟩ ⟨54,-2⟩ 4)))
private theorem c_29 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (376832) (925696) (16384) (8192) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨132,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨130,0⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨148,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨144,0⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3)))
private theorem c_30 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (376832) (942080) (16384) (8192) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitY3 t_29 t_30
private theorem c_31 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (376832) (933888) (16384) (16384) t_31 = true := combine_splitY3 (by decide) c_29 c_30
private def t_32 : TwoVarTree := .splitX3 t_28 t_31
private theorem c_32 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (360448) (933888) (32768) (16384) t_32 = true := combine_splitX3 (by decide) c_28 c_31
private def t_33 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨56,2⟩ ⟨0,0⟩ ⟨-3,-88⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 6)) (.splitY3 (.splitY2 (.leaf ⟨-2,47⟩ ⟨0,0⟩ ⟨64,0⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) .skip)) .skip))
private theorem c_33 : checkTwoVarTree true (-950272) (98304) (32768) (32768) (360448) (933888) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (360448) (933888) (32768) (16384) t_34 = true := combine_splitX2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitY2 t_27 t_34
private theorem c_35 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (360448) (933888) (32768) (16384) t_35 = true := combine_splitY2 (by decide) c_27 c_34
private def t_36 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨114,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨116,0⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨132,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨130,0⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨152,-34⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨138,0⟩ 8))) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨152,-32⟩ 4) .skip) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5)))
private theorem c_36 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (344064) (966656) (16384) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨120,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨140,-20⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨140,-4⟩ 4) .skip)) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨132,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨148,0⟩ 3) .skip))) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3)))
private theorem c_37 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (376832) (966656) (16384) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX3 t_36 t_37
private theorem c_38 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (360448) (966656) (32768) (16384) t_38 = true := combine_splitX3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .skip
private theorem c_39 : checkTwoVarTree true (-950272) (32768) (32768) (32768) (360448) (966656) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (360448) (966656) (32768) (16384) t_40 = true := combine_splitX2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5)) (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 8) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨168,16⟩ 6))) .skip)
private theorem c_41 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (360448) (966656) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (360448) (966656) (32768) (16384) t_42 = true := combine_splitY2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitY3 t_35 t_42
private theorem c_43 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (360448) (950272) (32768) (32768) t_43 = true := combine_splitY3 (by decide) c_35 c_42
private def t_44 : TwoVarTree := .splitX3 t_20 t_43
private theorem c_44 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (327680) (950272) (65536) (32768) t_44 = true := combine_splitX3 (by decide) c_20 c_43
private def t_45 : TwoVarTree := .skip
private theorem c_45 : checkTwoVarTree true (-851968) (65536) (65536) (65536) (327680) (950272) (65536) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (-917504) (65536) (131072) (65536) (327680) (950272) (65536) (32768) t_46 = true := combine_splitX2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨136,0⟩ 4) (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨136,8⟩ 4)) (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨152,0⟩ 4))
private theorem c_47 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (278528) (933888) (16384) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨138,2⟩ 4) (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨154,0⟩ 4)) (.splitX2 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨132,16⟩ 4) (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨148,16⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨144,10⟩ 4) (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨156,16⟩ 4)) (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨148,20⟩ 5)))
private theorem c_48 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (311296) (933888) (16384) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX3 t_47 t_48
private theorem c_49 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (294912) (933888) (32768) (16384) t_49 = true := combine_splitX3 (by decide) c_47 c_48
private def t_50 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨15,45⟩ ⟨0,0⟩ ⟨64,0⟩ 4) (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨160,18⟩ 5)) (.splitY2 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨158,32⟩ 5) (.splitX2 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨168,16⟩ 3) (.leaf ⟨-1,4⟩ ⟨1,-1⟩ ⟨162,-16⟩ 6)))) (.splitY3 (.leaf ⟨-3,96⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5) (.leaf ⟨-3,65⟩ ⟨0,0⟩ ⟨128,0⟩ 5))))
private theorem c_50 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (294912) (933888) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitX2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (294912) (933888) (32768) (16384) t_51 = true := combine_splitX2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,8⟩ ⟨1,-1⟩ ⟨122,-16⟩ 5) (.leaf ⟨0,8⟩ ⟨1,-1⟩ ⟨144,-28⟩ 4)) (.splitX2 (.leaf ⟨0,8⟩ ⟨1,-1⟩ ⟨128,-16⟩ 4) (.leaf ⟨0,8⟩ ⟨1,-1⟩ ⟨144,-18⟩ 4))) (.leaf ⟨3,14⟩ ⟨1,0⟩ ⟨184,-48⟩ 3))
private theorem c_52 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (278528) (933888) (16384) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨142,2⟩ 2) (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨134,24⟩ 3)) (.leaf ⟨1,80⟩ ⟨0,0⟩ ⟨144,-8⟩ 6)) (.splitX2 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨142,4⟩ 3) (.leaf ⟨-3,64⟩ ⟨0,0⟩ ⟨128,0⟩ 7))) (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨134,40⟩ 6))
private theorem c_53 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (311296) (933888) (16384) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitX3 t_52 t_53
private theorem c_54 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (294912) (933888) (32768) (16384) t_54 = true := combine_splitX3 (by decide) c_52 c_53
private def t_55 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨-2,10⟩ ⟨1,-1⟩ ⟨118,0⟩ 5) (.leaf ⟨-1,4⟩ ⟨1,-1⟩ ⟨126,0⟩ 6)) (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨122,0⟩ 5) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨150,0⟩ 5)))
private theorem c_55 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (278528) (925696) (16384) (8192) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨120,0⟩ 5) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨148,0⟩ 5)) (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨146,0⟩ 4) (.splitX3 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨148,16⟩ 3) (.leaf ⟨-6,29⟩ ⟨1,-1⟩ ⟨212,22⟩ 3))))
private theorem c_56 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (278528) (942080) (16384) (8192) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitY3 t_55 t_56
private theorem c_57 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (278528) (933888) (16384) (16384) t_57 = true := combine_splitY3 (by decide) c_55 c_56
private def t_58 : TwoVarTree := (.splitY3 (.leaf ⟨-1,32⟩ ⟨0,0⟩ ⟨60,0⟩ 5) (.leaf ⟨-3,66⟩ ⟨0,0⟩ ⟨128,0⟩ 5))
private theorem c_58 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (311296) (933888) (16384) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX3 t_57 t_58
private theorem c_59 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (294912) (933888) (32768) (16384) t_59 = true := combine_splitX3 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .splitX2 t_54 t_59
private theorem c_60 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (294912) (933888) (32768) (16384) t_60 = true := combine_splitX2 (by decide) c_54 c_59
private def t_61 : TwoVarTree := .splitY2 t_51 t_60
private theorem c_61 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (294912) (933888) (32768) (16384) t_61 = true := combine_splitY2 (by decide) c_51 c_60
private def t_62 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨156,16⟩ 4) (.splitY2 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨168,16⟩ 3) (.splitX2 (.leaf ⟨0,2⟩ ⟨1,-1⟩ ⟨138,-16⟩ 4) (.leaf ⟨0,2⟩ ⟨1,-1⟩ ⟨130,0⟩ 5)))) (.splitY3 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨160,18⟩ 6) (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨162,32⟩ 4)))
private theorem c_62 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (294912) (966656) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨3,28⟩ ⟨1,1⟩ ⟨218,22⟩ 2) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 7))) (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.splitX2 (.leaf ⟨-2,6⟩ ⟨1,0⟩ ⟨182,44⟩ 3) .skip)) .skip))
private theorem c_63 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (294912) (966656) (32768) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitX2 t_62 t_63
private theorem c_64 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (294912) (966656) (32768) (16384) t_64 = true := combine_splitX2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,3⟩ ⟨1,-1⟩ ⟨128,-4⟩ 5) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨132,0⟩ 5)) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨132,0⟩ 5)) (.splitY2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨136,0⟩ 6) (.leafQ3 4)))
private theorem c_65 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (278528) (966656) (16384) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨0,5⟩ ⟨1,-1⟩ ⟨136,-16⟩ 6) (.leaf ⟨-1,3⟩ ⟨1,-1⟩ ⟨118,0⟩ 7)) (.splitY2 (.splitX2 (.leaf ⟨0,3⟩ ⟨1,-1⟩ ⟨164,-28⟩ 4) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨122,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨134,0⟩ 4)))
private theorem c_66 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (311296) (966656) (16384) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitX3 t_65 t_66
private theorem c_67 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (294912) (966656) (32768) (16384) t_67 = true := combine_splitX3 (by decide) c_65 c_66
private def t_68 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨152,0⟩ 4) .skip) (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨140,16⟩ 4) (.splitX3 (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨140,0⟩ 4) .skip))) (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨152,12⟩ 4) .skip) (.leafQ3 5))) (.splitY3 (.splitY2 (.leaf ⟨-3,8⟩ ⟨1,0⟩ ⟨192,56⟩ 4) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨160,0⟩ 7)) (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨148,16⟩ 7))))
private theorem c_68 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (294912) (966656) (32768) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitX2 t_67 t_68
private theorem c_69 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (294912) (966656) (32768) (16384) t_69 = true := combine_splitX2 (by decide) c_67 c_68
private def t_70 : TwoVarTree := .splitY2 t_64 t_69
private theorem c_70 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (294912) (966656) (32768) (16384) t_70 = true := combine_splitY2 (by decide) c_64 c_69
private def t_71 : TwoVarTree := .splitY3 t_61 t_70
private theorem c_71 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (294912) (950272) (32768) (32768) t_71 = true := combine_splitY3 (by decide) c_61 c_70
private def t_72 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨7,64⟩ ⟨0,0⟩ ⟨112,-22⟩ 4) (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨144,0⟩ 6)) (.splitY2 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨152,0⟩ 6) (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨146,16⟩ 4)))
private theorem c_72 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (344064) (933888) (16384) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,2⟩ ⟨1,0⟩ ⟨140,0⟩ 7) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5)) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨0,4⟩ ⟨1,0⟩ ⟨156,16⟩ 7)))
private theorem c_73 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (376832) (933888) (16384) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitX3 t_72 t_73
private theorem c_74 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (360448) (933888) (32768) (16384) t_74 = true := combine_splitX3 (by decide) c_72 c_73
private def t_75 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨0,8⟩ ⟨1,0⟩ ⟨176,14⟩ 8)) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨0,2⟩ ⟨1,0⟩ ⟨178,24⟩ 6))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4)))
private theorem c_75 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (360448) (933888) (32768) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX2 t_74 t_75
private theorem c_76 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (360448) (933888) (32768) (16384) t_76 = true := combine_splitX2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨152,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨144,16⟩ 4)) (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨160,16⟩ 5)) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨140,12⟩ 3) (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨152,16⟩ 3)) (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨148,16⟩ 4)) (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨160,16⟩ 6)))
private theorem c_77 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (360448) (933888) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨0,8⟩ ⟨1,0⟩ ⟨168,32⟩ 5) (.leaf ⟨-9,66⟩ ⟨0,0⟩ ⟨136,2⟩ 7)) (.splitY2 (.leaf ⟨0,4⟩ ⟨1,0⟩ ⟨162,48⟩ 5) (.splitX2 (.splitX3 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨132,0⟩ 3) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨128,0⟩ 3)) .skip)))
private theorem c_78 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (344064) (933888) (16384) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨0,8⟩ ⟨1,0⟩ ⟨180,36⟩ 5)) (.splitY2 (.leaf ⟨0,4⟩ ⟨1,0⟩ ⟨188,32⟩ 5) (.splitX2 (.leaf ⟨0,8⟩ ⟨1,0⟩ ⟨176,48⟩ 3) .skip)))
private theorem c_79 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (376832) (933888) (16384) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitX3 t_78 t_79
private theorem c_80 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (360448) (933888) (32768) (16384) t_80 = true := combine_splitX3 (by decide) c_78 c_79
private def t_81 : TwoVarTree := .splitX2 t_77 t_80
private theorem c_81 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (360448) (933888) (32768) (16384) t_81 = true := combine_splitX2 (by decide) c_77 c_80
private def t_82 : TwoVarTree := .splitY2 t_76 t_81
private theorem c_82 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (360448) (933888) (32768) (16384) t_82 = true := combine_splitY2 (by decide) c_76 c_81
private def t_83 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨152,16⟩ 4) (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨166,16⟩ 4)) (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨160,32⟩ 6)) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 6) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨176,32⟩ 4))) .skip)
private theorem c_83 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (360448) (966656) (32768) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨158,32⟩ 3) (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨146,-32⟩ 3) (.leaf ⟨0,2⟩ ⟨1,-1⟩ ⟨126,0⟩ 6))) (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 4)) (.leafQ3 4)))
private theorem c_84 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (344064) (966656) (16384) (16384) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitY3 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨160,32⟩ 4) (.splitY2 (.leaf ⟨-2,6⟩ ⟨1,0⟩ ⟨190,54⟩ 3) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨152,0⟩ 5)))
private theorem c_85 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (376832) (966656) (16384) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX3 t_84 t_85
private theorem c_86 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (360448) (966656) (32768) (16384) t_86 = true := combine_splitX3 (by decide) c_84 c_85
private def t_87 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨132,0⟩ 4) .skip) .skip) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨176,-16⟩ 8)) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨168,-8⟩ 3) .skip) .skip)) .skip))
private theorem c_87 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (360448) (966656) (32768) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitX2 t_86 t_87
private theorem c_88 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (360448) (966656) (32768) (16384) t_88 = true := combine_splitX2 (by decide) c_86 c_87
private def t_89 : TwoVarTree := .splitY2 t_83 t_88
private theorem c_89 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (360448) (966656) (32768) (16384) t_89 = true := combine_splitY2 (by decide) c_83 c_88
private def t_90 : TwoVarTree := .splitY3 t_82 t_89
private theorem c_90 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (360448) (950272) (32768) (32768) t_90 = true := combine_splitY3 (by decide) c_82 c_89
private def t_91 : TwoVarTree := .splitX3 t_71 t_90
private theorem c_91 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (327680) (950272) (65536) (32768) t_91 = true := combine_splitX3 (by decide) c_71 c_90
private def t_92 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨10,31⟩ ⟨0,0⟩ ⟨64,0⟩ 3) .skip) .skip)) .skip) .skip) .skip)) .skip) .skip)
private theorem c_92 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (327680) (950272) (65536) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitX2 t_91 t_92
private theorem c_93 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (327680) (950272) (65536) (32768) t_93 = true := combine_splitX2 (by decide) c_91 c_92
private def t_94 : TwoVarTree := .splitY2 t_46 t_93
private theorem c_94 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (327680) (950272) (65536) (32768) t_94 = true := combine_splitY2 (by decide) c_46 c_93
private def t_95 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 6) (.leaf ⟨0,2⟩ ⟨1,0⟩ ⟨162,32⟩ 4)) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨178,32⟩ 3))) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨184,2⟩ 4) (.leaf ⟨-4,8⟩ ⟨1,0⟩ ⟨204,52⟩ 3)) (.splitY3 (.leaf ⟨0,4⟩ ⟨1,0⟩ ⟨176,32⟩ 6) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨180,56⟩ 3))) .skip)) .skip)
private theorem c_95 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (294912) (1015808) (32768) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3)) .skip) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨198,56⟩ 5)) .skip)) .skip)
private theorem c_96 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (360448) (1015808) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitX3 t_95 t_96
private theorem c_97 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (327680) (1015808) (65536) (32768) t_97 = true := combine_splitX3 (by decide) c_95 c_96
private def t_98 : TwoVarTree := .skip
private theorem c_98 : checkTwoVarTree true (-851968) (65536) (65536) (65536) (327680) (1015808) (65536) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitX2 t_97 t_98
private theorem c_99 : checkTwoVarTree true (-917504) (65536) (131072) (65536) (327680) (1015808) (65536) (32768) t_99 = true := combine_splitX2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨140,-16⟩ 5) (.leaf ⟨0,2⟩ ⟨1,-1⟩ ⟨172,-34⟩ 4)) (.leaf ⟨1,0⟩ ⟨1,-1⟩ ⟨156,-16⟩ 4)) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨158,0⟩ 5)) (.splitY3 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨184,32⟩ 3) (.leaf ⟨0,4⟩ ⟨1,-1⟩ ⟨196,0⟩ 4))) .skip)
private theorem c_100 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (294912) (999424) (32768) (16384) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨166,-8⟩ 4) (.leafQ3 3)) (.splitY3 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨162,0⟩ 7) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨168,32⟩ 4))) (.splitX3 (.splitY3 (.leaf ⟨1,2⟩ ⟨1,0⟩ ⟨210,38⟩ 3) .skip) .skip))
private theorem c_101 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (294912) (999424) (32768) (16384) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitY2 t_100 t_101
private theorem c_102 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (294912) (999424) (32768) (16384) t_102 = true := combine_splitY2 (by decide) c_100 c_101
private def t_103 : TwoVarTree := .skip
private theorem c_103 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (294912) (1032192) (32768) (16384) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitY3 t_102 t_103
private theorem c_104 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (294912) (1015808) (32768) (32768) t_104 = true := combine_splitY3 (by decide) c_102 c_103
private def t_105 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,4⟩ ⟨1,0⟩ ⟨190,68⟩ 3) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨168,-16⟩ 4) .skip)) .skip) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 6) (.leaf ⟨1,1⟩ ⟨1,0⟩ ⟨218,26⟩ 3)) .skip)) .skip)
private theorem c_105 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (360448) (1015808) (32768) (32768) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitX3 t_104 t_105
private theorem c_106 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (327680) (1015808) (65536) (32768) t_106 = true := combine_splitX3 (by decide) c_104 c_105
private def t_107 : TwoVarTree := .skip
private theorem c_107 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (327680) (1015808) (65536) (32768) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := .splitX2 t_106 t_107
private theorem c_108 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (327680) (1015808) (65536) (32768) t_108 = true := combine_splitX2 (by decide) c_106 c_107
private def t_109 : TwoVarTree := .splitY2 t_99 t_108
private theorem c_109 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (327680) (1015808) (65536) (32768) t_109 = true := combine_splitY2 (by decide) c_99 c_108
private def t_110 : TwoVarTree := .splitY3 t_94 t_109
private theorem c_110 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (327680) (983040) (65536) (65536) t_110 = true := combine_splitY3 (by decide) c_94 c_109
private def t_111 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨-1,78⟩ ⟨0,0⟩ ⟨126,-8⟩ 3) (.leaf ⟨8,63⟩ ⟨0,0⟩ ⟨114,-14⟩ 3)) (.splitX3 (.leaf ⟨2,22⟩ ⟨1,0⟩ ⟨130,-2⟩ 5) (.leaf ⟨9,63⟩ ⟨0,0⟩ ⟨114,-14⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨0,8⟩ ⟨1,0⟩ ⟨108,0⟩ 4) (.leaf ⟨2,16⟩ ⟨0,0⟩ ⟨31,-3⟩ 3)) (.splitX3 (.leaf ⟨1,2⟩ ⟨1,0⟩ ⟨126,-14⟩ 4) (.leaf ⟨0,12⟩ ⟨1,0⟩ ⟨128,0⟩ 5))))
private theorem c_111 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (409600) (925696) (16384) (8192) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,10⟩ ⟨1,0⟩ ⟨110,0⟩ 4) (.leaf ⟨1,4⟩ ⟨1,0⟩ ⟨112,-8⟩ 5)) (.splitX3 (.leaf ⟨1,12⟩ ⟨1,0⟩ ⟨144,-16⟩ 4) .skip)) (.splitX2 (.splitX3 (.leaf ⟨0,10⟩ ⟨1,0⟩ ⟨130,-2⟩ 3) (.leaf ⟨1,8⟩ ⟨1,0⟩ ⟨128,-4⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨118,0⟩ 4) .skip)))
private theorem c_112 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (409600) (942080) (16384) (8192) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitY3 t_111 t_112
private theorem c_113 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (409600) (933888) (16384) (16384) t_113 = true := combine_splitY3 (by decide) c_111 c_112
private def t_114 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨6,63⟩ ⟨0,0⟩ ⟨124,-10⟩ 4) (.leaf ⟨-7,64⟩ ⟨0,0⟩ ⟨126,0⟩ 4)) (.splitX3 (.leaf ⟨2,21⟩ ⟨0,0⟩ ⟨40,-4⟩ 4) .skip)) (.splitX2 (.splitX3 (.leaf ⟨3,12⟩ ⟨1,0⟩ ⟨144,-24⟩ 4) (.leaf ⟨3,10⟩ ⟨1,0⟩ ⟨142,-16⟩ 5)) (.splitX3 (.leaf ⟨-9,64⟩ ⟨0,0⟩ ⟨128,16⟩ 4) .skip))) (.leaf ⟨8,36⟩ ⟨0,1⟩ ⟨218,38⟩ 3))
private theorem c_114 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (442368) (933888) (16384) (16384) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := .splitX3 t_113 t_114
private theorem c_115 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (425984) (933888) (32768) (16384) t_115 = true := combine_splitX3 (by decide) c_113 c_114
private def t_116 : TwoVarTree := .skip
private theorem c_116 : checkTwoVarTree true (-950272) (32768) (32768) (32768) (425984) (933888) (32768) (16384) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := .splitX2 t_115 t_116
private theorem c_117 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (425984) (933888) (32768) (16384) t_117 = true := combine_splitX2 (by decide) c_115 c_116
private def t_118 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,8⟩ ⟨1,0⟩ ⟨128,-4⟩ 3) (.leaf ⟨1,8⟩ ⟨1,0⟩ ⟨124,0⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨122,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨124,0⟩ 4))) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨148,-24⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨122,0⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨136,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨140,-2⟩ 3))))
private theorem c_118 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (409600) (925696) (16384) (8192) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨144,-16⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨122,0⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨136,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨136,0⟩ 3))) (.leaf ⟨3,35⟩ ⟨0,1⟩ ⟨214,38⟩ 4))
private theorem c_119 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (409600) (942080) (16384) (8192) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := .splitY3 t_118 t_119
private theorem c_120 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (409600) (933888) (16384) (16384) t_120 = true := combine_splitY3 (by decide) c_118 c_119
private def t_121 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,2⟩ ⟨1,0⟩ ⟨118,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨110,0⟩ 5)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨130,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨144,-8⟩ 5))) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨134,-8⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨134,0⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨150,-8⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨150,0⟩ 4))))
private theorem c_121 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (442368) (925696) (16384) (8192) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨8,40⟩ ⟨0,1⟩ ⟨218,6⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5))
private theorem c_122 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (442368) (942080) (16384) (8192) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := .splitY3 t_121 t_122
private theorem c_123 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (442368) (933888) (16384) (16384) t_123 = true := combine_splitY3 (by decide) c_121 c_122
private def t_124 : TwoVarTree := .splitX3 t_120 t_123
private theorem c_124 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (425984) (933888) (32768) (16384) t_124 = true := combine_splitX3 (by decide) c_120 c_123
private def t_125 : TwoVarTree := .skip
private theorem c_125 : checkTwoVarTree true (-950272) (98304) (32768) (32768) (425984) (933888) (32768) (16384) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := .splitX2 t_124 t_125
private theorem c_126 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (425984) (933888) (32768) (16384) t_126 = true := combine_splitX2 (by decide) c_124 c_125
private def t_127 : TwoVarTree := .splitY2 t_117 t_126
private theorem c_127 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (425984) (933888) (32768) (16384) t_127 = true := combine_splitY2 (by decide) c_117 c_126
private def t_128 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,40⟩ ⟨0,1⟩ ⟨218,30⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3)) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5) .skip) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨156,0⟩ 4)) .skip)) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨186,32⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3)) .skip))
private theorem c_128 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (425984) (966656) (32768) (16384) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := .splitY3 t_127 t_128
private theorem c_129 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (425984) (950272) (32768) (32768) t_129 = true := combine_splitY3 (by decide) c_127 c_128
private def t_130 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨-11,64⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨3,33⟩ ⟨0,0⟩ ⟨72,-8⟩ 3)) .skip) (.splitX2 (.splitX3 (.leaf ⟨-31,65⟩ ⟨0,0⟩ ⟨144,48⟩ 4) (.leaf ⟨3,4⟩ ⟨1,0⟩ ⟨136,-24⟩ 3)) .skip)) (.splitY2 (.leaf ⟨1,42⟩ ⟨0,0⟩ ⟨108,-4⟩ 6) (.leaf ⟨1,42⟩ ⟨0,0⟩ ⟨112,-12⟩ 6))) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨5,8⟩ ⟨1,0⟩ ⟨164,-48⟩ 4) .skip) (.leaf ⟨4,21⟩ ⟨0,0⟩ ⟨56,-6⟩ 5)) .skip)) .skip)
private theorem c_130 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (491520) (933888) (32768) (16384) t_130 = true := by decide +kernel
private def t_131 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,4⟩ ⟨1,0⟩ ⟨128,-8⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨112,0⟩ 4)) .skip) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨126,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨146,-8⟩ 3)) .skip)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.splitY2 (.leaf ⟨4,21⟩ ⟨0,0⟩ ⟨62,0⟩ 7) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨162,0⟩ 4)) .skip)) .skip)
private theorem c_131 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (491520) (933888) (32768) (16384) t_131 = true := by decide +kernel
private def t_132 : TwoVarTree := .splitY2 t_130 t_131
private theorem c_132 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (491520) (933888) (32768) (16384) t_132 = true := combine_splitY2 (by decide) c_130 c_131
private def t_133 : TwoVarTree := .skip
private theorem c_133 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (491520) (966656) (32768) (16384) t_133 = true := by decide +kernel
private def t_134 : TwoVarTree := .splitY3 t_132 t_133
private theorem c_134 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (491520) (950272) (32768) (32768) t_134 = true := combine_splitY3 (by decide) c_132 c_133
private def t_135 : TwoVarTree := .splitX3 t_129 t_134
private theorem c_135 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (458752) (950272) (65536) (32768) t_135 = true := combine_splitX3 (by decide) c_129 c_134
private def t_136 : TwoVarTree := .skip
private theorem c_136 : checkTwoVarTree true (-851968) (65536) (65536) (65536) (458752) (950272) (65536) (32768) t_136 = true := by decide +kernel
private def t_137 : TwoVarTree := .splitX2 t_135 t_136
private theorem c_137 : checkTwoVarTree true (-917504) (65536) (131072) (65536) (458752) (950272) (65536) (32768) t_137 = true := combine_splitX2 (by decide) c_135 c_136
private def t_138 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨130,0⟩ 7) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨144,0⟩ 7)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4))
private theorem c_138 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (409600) (933888) (16384) (16384) t_138 = true := by decide +kernel
private def t_139 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨136,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨146,-4⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3))
private theorem c_139 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (442368) (933888) (16384) (16384) t_139 = true := by decide +kernel
private def t_140 : TwoVarTree := .splitX3 t_138 t_139
private theorem c_140 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (425984) (933888) (32768) (16384) t_140 = true := combine_splitX3 (by decide) c_138 c_139
private def t_141 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3)) .skip) .skip)
private theorem c_141 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (425984) (933888) (32768) (16384) t_141 = true := by decide +kernel
private def t_142 : TwoVarTree := .splitX2 t_140 t_141
private theorem c_142 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (425984) (933888) (32768) (16384) t_142 = true := combine_splitX2 (by decide) c_140 c_141
private def t_143 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨2,7⟩ ⟨1,0⟩ ⟨184,-4⟩ 5)) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨0,4⟩ ⟨1,0⟩ ⟨172,32⟩ 5))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨160,32⟩ 6)))
private theorem c_143 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (425984) (933888) (32768) (16384) t_143 = true := by decide +kernel
private def t_144 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3)) .skip))
private theorem c_144 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (425984) (933888) (32768) (16384) t_144 = true := by decide +kernel
private def t_145 : TwoVarTree := .splitX2 t_143 t_144
private theorem c_145 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (425984) (933888) (32768) (16384) t_145 = true := combine_splitX2 (by decide) c_143 c_144
private def t_146 : TwoVarTree := .splitY2 t_142 t_145
private theorem c_146 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (425984) (933888) (32768) (16384) t_146 = true := combine_splitY2 (by decide) c_142 c_145
private def t_147 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3)) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,4⟩ ⟨1,0⟩ ⟨180,48⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 8)) (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨180,56⟩ 3) (.leaf ⟨4,25⟩ ⟨0,0⟩ ⟨112,0⟩ 4)) .skip)) .skip))
private theorem c_147 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (425984) (966656) (32768) (16384) t_147 = true := by decide +kernel
private def t_148 : TwoVarTree := .splitY3 t_146 t_147
private theorem c_148 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (425984) (950272) (32768) (32768) t_148 = true := combine_splitY3 (by decide) c_146 c_147
private def t_149 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 8) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨174,32⟩ 5)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3)) .skip) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3)) .skip)) .skip)
private theorem c_149 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (491520) (950272) (32768) (32768) t_149 = true := by decide +kernel
private def t_150 : TwoVarTree := .splitX3 t_148 t_149
private theorem c_150 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (458752) (950272) (65536) (32768) t_150 = true := combine_splitX3 (by decide) c_148 c_149
private def t_151 : TwoVarTree := .skip
private theorem c_151 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (458752) (950272) (65536) (32768) t_151 = true := by decide +kernel
private def t_152 : TwoVarTree := .splitX2 t_150 t_151
private theorem c_152 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (458752) (950272) (65536) (32768) t_152 = true := combine_splitX2 (by decide) c_150 c_151
private def t_153 : TwoVarTree := .splitY2 t_137 t_152
private theorem c_153 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (458752) (950272) (65536) (32768) t_153 = true := combine_splitY2 (by decide) c_137 c_152
private def t_154 : TwoVarTree := .skip
private theorem c_154 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (458752) (1015808) (65536) (32768) t_154 = true := by decide +kernel
private def t_155 : TwoVarTree := .splitY3 t_153 t_154
private theorem c_155 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (458752) (983040) (65536) (65536) t_155 = true := combine_splitY3 (by decide) c_153 c_154
private def t_156 : TwoVarTree := .splitX3 t_110 t_155
private theorem c_156 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (393216) (983040) (131072) (65536) t_156 = true := combine_splitX3 (by decide) c_110 c_155
private def t_157 : TwoVarTree := .skip
private theorem c_157 : checkTwoVarTree true (-655360) (131072) (131072) (131072) (393216) (983040) (131072) (65536) t_157 = true := by decide +kernel
private def t_158 : TwoVarTree := .splitX2 t_156 t_157
private theorem c_158 : checkTwoVarTree true (-786432) (131072) (262144) (131072) (393216) (983040) (131072) (65536) t_158 = true := combine_splitX2 (by decide) c_156 c_157

def s3_tree_35 : TwoVarTree := t_158
theorem s3_cert_35 : checkTwoVarTree true (-786432) (131072) (262144) (131072) (393216) (983040) (131072) (65536) s3_tree_35 = true := c_158

end DualSmale
