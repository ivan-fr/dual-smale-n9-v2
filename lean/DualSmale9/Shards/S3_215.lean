import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨132,-12⟩ ⟨1,-2⟩ 3)) (.leaf ⟨1,1⟩ ⟨148,-8⟩ ⟨1,-1⟩ 3))) (.splitY2 (.splitX2 .skip (.leaf ⟨-1,4⟩ ⟨146,28⟩ ⟨1,0⟩ 3)) (.splitX2 (.leaf ⟨-1,4⟩ ⟨170,18⟩ ⟨1,0⟩ 2) (.leaf ⟨0,2⟩ ⟨144,-16⟩ ⟨1,-2⟩ 5)))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨152,-12⟩ ⟨1,-1⟩ 4)) (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨156,-16⟩ ⟨1,-2⟩ 5))))))
private theorem c_0 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-1015808) (294912) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨134,-16⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,5⟩ ⟨130,-8⟩ ⟨1,-1⟩ 4))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,28⟩ ⟨188,0⟩ ⟨1,1⟩ 3)))) (.splitY2 (.splitX2 (.leaf ⟨0,6⟩ ⟨134,-16⟩ ⟨1,-2⟩ 7) (.leaf ⟨0,6⟩ ⟨152,-24⟩ ⟨1,-2⟩ 5)) (.splitX2 (.leaf ⟨0,1⟩ ⟨152,16⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨140,0⟩ ⟨1,-2⟩ 4))))
private theorem c_1 : checkTwoVarTree true (278528) (933888) (16384) (16384) (-950272) (278528) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,5⟩ ⟨120,-16⟩ ⟨1,-1⟩ 4))) (.leaf ⟨0,1⟩ ⟨136,0⟩ ⟨1,-1⟩ 6)) (.splitX3 (.splitX2 (.leaf ⟨0,5⟩ ⟨128,-8⟩ ⟨1,-1⟩ 4) (.leaf ⟨2,1⟩ ⟨150,-32⟩ ⟨1,-1⟩ 3)) (.leaf ⟨-2,41⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_2 : checkTwoVarTree true (311296) (933888) (16384) (16384) (-950272) (278528) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-950272) (278528) (32768) (16384) t_3 = true := combine_splitX2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,30⟩ ⟨170,-8⟩ ⟨1,1⟩ 4))) .skip) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨136,-22⟩ ⟨1,-2⟩ 4)) (.leaf ⟨0,5⟩ ⟨120,0⟩ ⟨1,-1⟩ 4))))
private theorem c_4 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-966656) (311296) (16384) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨128,-20⟩ ⟨1,-2⟩ 4) (.splitY3 (.leaf ⟨-1,6⟩ ⟨118,0⟩ ⟨1,-2⟩ 3) (.leaf ⟨-1,5⟩ ⟨118,0⟩ ⟨1,-2⟩ 3))) (.splitY2 (.leaf ⟨0,5⟩ ⟨142,-24⟩ ⟨1,-2⟩ 4) (.leaf ⟨2,6⟩ ⟨132,4⟩ ⟨1,0⟩ 2))) (.leaf ⟨2,19⟩ ⟨182,-38⟩ ⟨1,0⟩ 3))
private theorem c_5 : checkTwoVarTree true (278528) (933888) (16384) (16384) (-933888) (311296) (16384) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨2,5⟩ ⟨152,-24⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨152,-16⟩ ⟨1,-2⟩ 3)) (.leaf ⟨0,1⟩ ⟨134,0⟩ ⟨1,-1⟩ 3)) (.splitX2 (.leaf ⟨0,1⟩ ⟨152,0⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨166,0⟩ ⟨1,-2⟩ 4)))
private theorem c_6 : checkTwoVarTree true (311296) (933888) (16384) (16384) (-933888) (311296) (16384) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-933888) (311296) (16384) (16384) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitX3 t_4 t_7
private theorem c_8 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-950272) (311296) (32768) (16384) t_8 = true := combine_splitX3 (by decide) c_4 c_7
private def t_9 : TwoVarTree := .splitY3 t_3 t_8
private theorem c_9 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-950272) (294912) (32768) (32768) t_9 = true := combine_splitY3 (by decide) c_3 c_8
private def t_10 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨146,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,3⟩ ⟨124,4⟩ ⟨1,0⟩ 2)) (.leaf ⟨0,1⟩ ⟨190,32⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨110,-4⟩ ⟨1,-2⟩ 6) (.splitY3 (.leaf ⟨0,1⟩ ⟨146,32⟩ ⟨2,-3⟩ 5) (.leaf ⟨0,2⟩ ⟨160,32⟩ ⟨2,-3⟩ 4))) (.leaf ⟨1,5⟩ ⟨172,-24⟩ ⟨1,-2⟩ 4)) (.leaf ⟨0,1⟩ ⟨176,32⟩ ⟨1,-1⟩ 3)))
private theorem c_10 : checkTwoVarTree true (278528) (958464) (16384) (8192) (-950272) (294912) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY3 (.leaf ⟨0,1⟩ ⟨158,32⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,3⟩ ⟨182,26⟩ ⟨1,0⟩ 3))
private theorem c_11 : checkTwoVarTree true (278528) (974848) (16384) (8192) (-950272) (294912) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (278528) (966656) (16384) (16384) (-950272) (294912) (32768) (32768) t_12 = true := combine_splitY2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,3⟩ ⟨140,-8⟩ ⟨1,-2⟩ 6) (.leaf ⟨0,1⟩ ⟨176,-12⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,2⟩ ⟨166,52⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨152,-16⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,3⟩ ⟨164,-16⟩ ⟨1,-2⟩ 4)) (.leaf ⟨0,1⟩ ⟨188,16⟩ ⟨1,-2⟩ 3)))
private theorem c_13 : checkTwoVarTree true (311296) (958464) (16384) (8192) (-950272) (294912) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY3 (.leaf ⟨0,1⟩ ⟨190,0⟩ ⟨1,-2⟩ 5) (.splitX3 (.leaf ⟨0,1⟩ ⟨184,-4⟩ ⟨1,-2⟩ 4) (.leaf ⟨-2,2⟩ ⟨166,82⟩ ⟨1,-1⟩ 3)))
private theorem c_14 : checkTwoVarTree true (311296) (974848) (16384) (8192) (-950272) (294912) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (311296) (966656) (16384) (16384) (-950272) (294912) (32768) (32768) t_15 = true := combine_splitY2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitX2 t_12 t_15
private theorem c_16 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-950272) (294912) (32768) (32768) t_16 = true := combine_splitX2 (by decide) c_12 c_15
private def t_17 : TwoVarTree := .splitY2 t_9 t_16
private theorem c_17 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-950272) (294912) (32768) (32768) t_17 = true := combine_splitY2 (by decide) c_9 c_16
private def t_18 : TwoVarTree := .splitX3 t_0 t_17
private theorem c_18 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-983040) (294912) (65536) (32768) t_18 = true := combine_splitX3 (by decide) c_0 c_17
private def t_19 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨132,2⟩ ⟨1,-2⟩ 7))))) .skip)
private theorem c_19 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-1015808) (360448) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨-1,3⟩ ⟨118,64⟩ ⟨1,0⟩ 4))) .skip)) (.splitX2 (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨1,1⟩ ⟨114,0⟩ ⟨1,-2⟩ 7) (.leaf ⟨1,1⟩ ⟨168,-26⟩ ⟨1,-2⟩ 4)) (.splitX3 .skip (.leaf ⟨0,2⟩ ⟨162,0⟩ ⟨1,-2⟩ 5))) (.leaf ⟨1,3⟩ ⟨150,-14⟩ ⟨1,0⟩ 3)) (.splitY2 (.leaf ⟨-1,10⟩ ⟨162,10⟩ ⟨1,0⟩ 4) (.leaf ⟨0,1⟩ ⟨152,8⟩ ⟨1,-2⟩ 5))))
private theorem c_20 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-966656) (344064) (16384) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX2 (.splitY2 .skip (.leaf ⟨-1,5⟩ ⟨118,0⟩ ⟨1,-2⟩ 3)) (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨124,0⟩ ⟨1,-2⟩ 4))) .skip) (.splitX2 (.leaf ⟨0,2⟩ ⟨146,0⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,2⟩ ⟨146,0⟩ ⟨1,-2⟩ 4))) (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨0,3⟩ ⟨140,-20⟩ ⟨1,-2⟩ 5) (.leaf ⟨0,2⟩ ⟨186,14⟩ ⟨2,-3⟩ 4)) (.leaf ⟨2,1⟩ ⟨168,-32⟩ ⟨1,-2⟩ 7)) (.leaf ⟨0,2⟩ ⟨132,2⟩ ⟨1,-1⟩ 3)))
private theorem c_21 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-933888) (344064) (16384) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitX2 (.leaf ⟨1,4⟩ ⟨188,18⟩ ⟨1,0⟩ 4) (.splitY2 (.leaf ⟨0,1⟩ ⟨186,16⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,1⟩ ⟨218,48⟩ ⟨1,-2⟩ 3)))
private theorem c_22 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-933888) (344064) (16384) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-933888) (344064) (16384) (16384) t_23 = true := combine_splitY2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitX3 t_20 t_23
private theorem c_24 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-950272) (344064) (32768) (16384) t_24 = true := combine_splitX3 (by decide) c_20 c_23
private def t_25 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨164,16⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,2⟩ ⟨156,16⟩ ⟨1,-2⟩ 4))) (.splitY2 (.splitX2 .skip (.leaf ⟨0,2⟩ ⟨106,4⟩ ⟨1,-1⟩ 3)) (.leaf ⟨-2,7⟩ ⟨176,48⟩ ⟨1,0⟩ 3))))
private theorem c_25 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-966656) (376832) (16384) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,2⟩ ⟨176,16⟩ ⟨1,-2⟩ 3) (.leaf ⟨-3,12⟩ ⟨182,34⟩ ⟨1,0⟩ 2)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨-3,7⟩ ⟨158,36⟩ ⟨1,0⟩ 2))))) (.splitY2 (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨150,-14⟩ ⟨1,-1⟩ 3)) .skip)) (.splitX2 (.leaf ⟨-3,18⟩ ⟨172,4⟩ ⟨1,0⟩ 3) (.leaf ⟨0,4⟩ ⟨192,-20⟩ ⟨1,-2⟩ 3))))
private theorem c_26 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-933888) (376832) (16384) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,2⟩ ⟨196,12⟩ ⟨1,-2⟩ 7) (.leaf ⟨1,0⟩ ⟨114,-72⟩ ⟨0,-1⟩ 3)) (.leaf ⟨1,2⟩ ⟨154,42⟩ ⟨1,0⟩ 3))
private theorem c_27 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-933888) (376832) (16384) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitY2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-933888) (376832) (16384) (16384) t_28 = true := combine_splitY2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitX3 t_25 t_28
private theorem c_29 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-950272) (376832) (32768) (16384) t_29 = true := combine_splitX3 (by decide) c_25 c_28
private def t_30 : TwoVarTree := .splitY3 t_24 t_29
private theorem c_30 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-950272) (360448) (32768) (32768) t_30 = true := combine_splitY3 (by decide) c_24 c_29
private def t_31 : TwoVarTree := .splitX3 t_19 t_30
private theorem c_31 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-983040) (360448) (65536) (32768) t_31 = true := combine_splitX3 (by decide) c_19 c_30
private def t_32 : TwoVarTree := .splitY3 t_18 t_31
private theorem c_32 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-983040) (327680) (65536) (65536) t_32 = true := combine_splitY3 (by decide) c_18 c_31
private def t_33 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨1,14⟩ ⟨218,90⟩ ⟨1,1⟩ 4)) (.splitX3 .skip (.leaf ⟨1,6⟩ ⟨148,24⟩ ⟨1,0⟩ 4)))))
private theorem c_33 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-1015808) (294912) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,3⟩ ⟨130,8⟩ ⟨1,0⟩ 3) (.leaf ⟨0,3⟩ ⟨126,-16⟩ ⟨1,-1⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨140,12⟩ ⟨1,0⟩ 3) (.leaf ⟨0,1⟩ ⟨76,0⟩ ⟨1,-1⟩ 6)) (.leaf ⟨0,3⟩ ⟨140,-22⟩ ⟨1,-1⟩ 3))) (.leaf ⟨0,1⟩ ⟨156,0⟩ ⟨1,-1⟩ 4))
private theorem c_34 : checkTwoVarTree true (344064) (925696) (16384) (8192) (-950272) (278528) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨2,5⟩ ⟨136,-32⟩ ⟨1,-1⟩ 3)) (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨134,-20⟩ ⟨1,-1⟩ 4))) (.leaf ⟨0,1⟩ ⟨152,0⟩ ⟨1,-1⟩ 5))
private theorem c_35 : checkTwoVarTree true (344064) (925696) (16384) (8192) (-950272) (311296) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitY3 t_34 t_35
private theorem c_36 : checkTwoVarTree true (344064) (925696) (16384) (8192) (-950272) (294912) (32768) (32768) t_36 = true := combine_splitY3 (by decide) c_34 c_35
private def t_37 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,5⟩ ⟨174,22⟩ ⟨1,0⟩ 3) (.leaf ⟨0,1⟩ ⟨136,0⟩ ⟨1,-1⟩ 4)) (.leaf ⟨0,4⟩ ⟨196,16⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨138,-16⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨134,0⟩ ⟨1,-1⟩ 4)) (.leaf ⟨0,1⟩ ⟨192,0⟩ ⟨1,-2⟩ 5)))
private theorem c_37 : checkTwoVarTree true (344064) (942080) (16384) (8192) (-950272) (294912) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (344064) (933888) (16384) (16384) (-950272) (294912) (32768) (32768) t_38 = true := combine_splitY2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨-5,60⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨0,1⟩ ⟨110,-8⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,1⟩ ⟨168,12⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨184,0⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨84,0⟩ ⟨1,-1⟩ 5) .skip) (.leaf ⟨0,3⟩ ⟨104,-2⟩ ⟨1,-1⟩ 4)) (.leaf ⟨1,10⟩ ⟨142,-18⟩ ⟨1,-1⟩ 4)) (.leaf ⟨0,1⟩ ⟨186,0⟩ ⟨1,-1⟩ 4)))
private theorem c_39 : checkTwoVarTree true (376832) (925696) (16384) (8192) (-950272) (294912) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨132,0⟩ ⟨1,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨194,32⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨132,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨136,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨184,34⟩ ⟨1,-1⟩ 3)))
private theorem c_40 : checkTwoVarTree true (376832) (942080) (16384) (8192) (-950272) (294912) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY2 t_39 t_40
private theorem c_41 : checkTwoVarTree true (376832) (933888) (16384) (16384) (-950272) (294912) (32768) (32768) t_41 = true := combine_splitY2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .splitX2 t_38 t_41
private theorem c_42 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-950272) (294912) (32768) (32768) t_42 = true := combine_splitX2 (by decide) c_38 c_41
private def t_43 : TwoVarTree := .splitX3 t_33 t_42
private theorem c_43 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-983040) (294912) (65536) (32768) t_43 = true := combine_splitX3 (by decide) c_33 c_42
private def t_44 : TwoVarTree := .skip
private theorem c_44 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-1015808) (360448) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY2 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨144,44⟩ ⟨1,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨0,3⟩ ⟨138,-20⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨1,-1⟩ 7)) (.splitX2 (.leaf ⟨0,1⟩ ⟨180,0⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨186,0⟩ ⟨1,-2⟩ 3))))
private theorem c_45 : checkTwoVarTree true (344064) (933888) (16384) (16384) (-950272) (344064) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,3⟩ ⟨150,-12⟩ ⟨1,-2⟩ 3)))) .skip) (.splitY2 (.splitX2 (.leaf ⟨-3,15⟩ ⟨132,0⟩ ⟨1,-1⟩ 3) (.splitY2 (.leaf ⟨0,5⟩ ⟨122,-8⟩ ⟨1,-2⟩ 5) (.leaf ⟨0,3⟩ ⟨124,-2⟩ ⟨1,-2⟩ 4))) (.leaf ⟨0,1⟩ ⟨150,16⟩ ⟨1,-1⟩ 4)))
private theorem c_46 : checkTwoVarTree true (344064) (933888) (16384) (16384) (-950272) (376832) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY3 t_45 t_46
private theorem c_47 : checkTwoVarTree true (344064) (933888) (16384) (16384) (-950272) (360448) (32768) (32768) t_47 = true := combine_splitY3 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,6⟩ ⟨144,-24⟩ ⟨1,-1⟩ 3)) (.leaf ⟨2,4⟩ ⟨126,-18⟩ ⟨1,-1⟩ 5)) (.splitX2 (.leaf ⟨-3,39⟩ ⟨218,0⟩ ⟨1,1⟩ 2) (.leaf ⟨0,28⟩ ⟨218,38⟩ ⟨1,1⟩ 2))) (.splitX3 .skip (.leaf ⟨0,21⟩ ⟨214,52⟩ ⟨1,1⟩ 4)))
private theorem c_48 : checkTwoVarTree true (376832) (925696) (16384) (8192) (-950272) (360448) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY3 (.leaf ⟨-3,23⟩ ⟨218,48⟩ ⟨1,1⟩ 4) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨178,20⟩ ⟨2,-3⟩ 4)) (.splitY2 (.leaf ⟨1,4⟩ ⟨142,-16⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,4⟩ ⟨128,0⟩ ⟨1,-2⟩ 4))) (.leaf ⟨0,1⟩ ⟨178,0⟩ ⟨1,-2⟩ 4)))
private theorem c_49 : checkTwoVarTree true (376832) (942080) (16384) (8192) (-950272) (360448) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY2 t_48 t_49
private theorem c_50 : checkTwoVarTree true (376832) (933888) (16384) (16384) (-950272) (360448) (32768) (32768) t_50 = true := combine_splitY2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitX2 t_47 t_50
private theorem c_51 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-950272) (360448) (32768) (32768) t_51 = true := combine_splitX2 (by decide) c_47 c_50
private def t_52 : TwoVarTree := .splitX3 t_44 t_51
private theorem c_52 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-983040) (360448) (65536) (32768) t_52 = true := combine_splitX3 (by decide) c_44 c_51
private def t_53 : TwoVarTree := .splitY3 t_43 t_52
private theorem c_53 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-983040) (327680) (65536) (65536) t_53 = true := combine_splitY3 (by decide) c_43 c_52
private def t_54 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,3⟩ ⟨150,-34⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,2⟩ ⟨150,-26⟩ ⟨1,-1⟩ 3))) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨130,0⟩ ⟨1,-1⟩ 3)))) (.leaf ⟨0,1⟩ ⟨148,0⟩ ⟨1,-1⟩ 7)) (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,4⟩ ⟨130,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,4⟩ ⟨130,0⟩ ⟨1,-1⟩ 3))) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨150,0⟩ ⟨1,-1⟩ 5))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4)))
private theorem c_54 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-1015808) (294912) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨154,16⟩ ⟨1,-1⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨0,6⟩ ⟨182,-16⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨144,16⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,2⟩ ⟨160,56⟩ ⟨1,-1⟩ 3))) (.leaf ⟨1,2⟩ ⟨210,58⟩ ⟨1,0⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨176,44⟩ ⟨1,-1⟩ 4)))
private theorem c_55 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-950272) (294912) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitX3 t_54 t_55
private theorem c_56 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-983040) (294912) (65536) (32768) t_56 = true := combine_splitX3 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.splitX2 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨146,-4⟩ ⟨1,-1⟩ 4)) (.splitY2 (.leaf ⟨-1,7⟩ ⟨176,46⟩ ⟨1,0⟩ 3) (.leaf ⟨1,2⟩ ⟨182,-12⟩ ⟨1,-1⟩ 3)))
private theorem c_57 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-1015808) (360448) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨152,-8⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,7⟩ ⟨174,18⟩ ⟨1,0⟩ 4)) (.splitY3 (.leaf ⟨1,4⟩ ⟨212,24⟩ ⟨1,0⟩ 3) (.leaf ⟨0,1⟩ ⟨204,14⟩ ⟨1,-2⟩ 4))) (.splitY2 (.leaf ⟨-2,5⟩ ⟨190,64⟩ ⟨1,0⟩ 4) (.leaf ⟨0,1⟩ ⟨182,48⟩ ⟨1,-1⟩ 4)))
private theorem c_58 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-950272) (360448) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX3 t_57 t_58
private theorem c_59 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-983040) (360448) (65536) (32768) t_59 = true := combine_splitX3 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .splitY3 t_56 t_59
private theorem c_60 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-983040) (327680) (65536) (65536) t_60 = true := combine_splitY3 (by decide) c_56 c_59
private def t_61 : TwoVarTree := .splitY2 t_53 t_60
private theorem c_61 : checkTwoVarTree true (360448) (950272) (32768) (32768) (-983040) (327680) (65536) (65536) t_61 = true := combine_splitY2 (by decide) c_53 c_60
private def t_62 : TwoVarTree := .splitX2 t_32 t_61
private theorem c_62 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-983040) (327680) (65536) (65536) t_62 = true := combine_splitX2 (by decide) c_32 c_61
private def t_63 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨-2,8⟩ ⟨182,48⟩ ⟨1,-1⟩ 4) (.leaf ⟨23,62⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨-2,4⟩ ⟨168,72⟩ ⟨1,-1⟩ 4)) (.leaf ⟨-1,58⟩ ⟨144,-6⟩ ⟨0,0⟩ 6)) (.leaf ⟨3,26⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_63 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-851968) (294912) (65536) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨136,16⟩ ⟨1,-2⟩ 4) (.leaf ⟨-5,15⟩ ⟨184,52⟩ ⟨1,0⟩ 2)) (.leaf ⟨0,2⟩ ⟨202,66⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨164,8⟩ ⟨1,-2⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨-1,3⟩ ⟨202,90⟩ ⟨2,0⟩ 2) (.leaf ⟨0,1⟩ ⟨122,8⟩ ⟨1,-3⟩ 4)) (.leaf ⟨0,1⟩ ⟨144,16⟩ ⟨1,-3⟩ 5))) (.leaf ⟨0,1⟩ ⟨218,44⟩ ⟨1,-2⟩ 3)))
private theorem c_64 : checkTwoVarTree true (278528) (925696) (16384) (8192) (-884736) (360448) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitY3 (.leaf ⟨0,1⟩ ⟨218,48⟩ ⟨1,-2⟩ 6) (.leaf ⟨0,1⟩ ⟨154,74⟩ ⟨1,0⟩ 3))
private theorem c_65 : checkTwoVarTree true (278528) (942080) (16384) (8192) (-884736) (360448) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitY2 t_64 t_65
private theorem c_66 : checkTwoVarTree true (278528) (933888) (16384) (16384) (-884736) (360448) (32768) (32768) t_66 = true := combine_splitY2 (by decide) c_64 c_65
private def t_67 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨-1,67⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨-1,65⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,2⟩ ⟨202,74⟩ ⟨1,-1⟩ 3))) (.splitY3 (.leaf ⟨0,2⟩ ⟨178,78⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨204,44⟩ ⟨1,-1⟩ 3)))
private theorem c_67 : checkTwoVarTree true (311296) (933888) (16384) (16384) (-884736) (360448) (32768) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitX2 t_66 t_67
private theorem c_68 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-884736) (360448) (32768) (32768) t_68 = true := combine_splitX2 (by decide) c_66 c_67
private def t_69 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨170,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 4))
private theorem c_69 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-819200) (360448) (32768) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitX3 t_68 t_69
private theorem c_70 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-851968) (360448) (65536) (32768) t_70 = true := combine_splitX3 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .splitY3 t_63 t_70
private theorem c_71 : checkTwoVarTree true (294912) (933888) (32768) (16384) (-851968) (327680) (65536) (65536) t_71 = true := combine_splitY3 (by decide) c_63 c_70
private def t_72 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,26⟩ ⟨112,0⟩ ⟨0,0⟩ 3) (.leaf ⟨2,13⟩ ⟨72,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,4⟩ ⟨136,-46⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨112,0⟩ ⟨0,-1⟩ 4)) (.splitY2 (.leaf ⟨-1,3⟩ ⟨218,90⟩ ⟨1,0⟩ 2) (.leaf ⟨0,1⟩ ⟨216,-84⟩ ⟨0,-1⟩ 2))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 3)))
private theorem c_72 : checkTwoVarTree true (294912) (966656) (32768) (16384) (-851968) (327680) (65536) (65536) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-851968) (327680) (65536) (65536) t_73 = true := combine_splitY2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 5))
private theorem c_74 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-851968) (294912) (65536) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨-2,8⟩ ⟨178,56⟩ ⟨1,-1⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨162,32⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨208,80⟩ ⟨1,-1⟩ 2))) (.leaf ⟨0,2⟩ ⟨174,70⟩ ⟨1,-1⟩ 4)) (.leaf ⟨-1,2⟩ ⟨218,90⟩ ⟨1,0⟩ 4)) (.leaf ⟨4,27⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_75 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-851968) (360448) (65536) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitY3 t_74 t_75
private theorem c_76 : checkTwoVarTree true (360448) (933888) (32768) (16384) (-851968) (327680) (65536) (65536) t_76 = true := combine_splitY3 (by decide) c_74 c_75
private def t_77 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨148,-16⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨1,13⟩ ⟨72,0⟩ ⟨0,0⟩ 4) (.leaf ⟨2,13⟩ ⟨88,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 2)))
private theorem c_77 : checkTwoVarTree true (360448) (966656) (32768) (16384) (-851968) (327680) (65536) (65536) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (360448) (950272) (32768) (32768) (-851968) (327680) (65536) (65536) t_78 = true := combine_splitY2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitX2 t_73 t_78
private theorem c_79 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-851968) (327680) (65536) (65536) t_79 = true := combine_splitX2 (by decide) c_73 c_78
private def t_80 : TwoVarTree := .splitX3 t_62 t_79
private theorem c_80 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-917504) (327680) (131072) (65536) t_80 = true := combine_splitX3 (by decide) c_62 c_79

def s3_tree_215 : TwoVarTree := t_80
theorem s3_cert_215 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-917504) (327680) (131072) (65536) s3_tree_215 = true := c_80

end DualSmale
