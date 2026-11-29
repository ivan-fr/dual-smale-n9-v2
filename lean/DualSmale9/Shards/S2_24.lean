import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree false (-1015808) (278528) (32768) (16384) (294912) (-1032192) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree false (-1032192) (278528) (16384) (16384) (294912) (-999424) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨168,-48⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨184,-48⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,16⟩ ⟨0,0⟩ 5) (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨188,-32⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨176,-48⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨180,-32⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨182,-40⟩ 3)))))
private theorem c_2 : checkTwoVarTree false (-999424) (278528) (16384) (16384) (278528) (-1007616) (16384) (8192) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨108,42⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨-1,1⟩ ⟨112,-24⟩ ⟨-1,-1⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨170,-32⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨188,-24⟩ 5)))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,-10⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨104,10⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨194,-12⟩ 4)) (.leaf ⟨-1,0⟩ ⟨104,16⟩ ⟨0,0⟩ 4))))
private theorem c_3 : checkTwoVarTree false (-999424) (278528) (16384) (16384) (278528) (-991232) (16384) (8192) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY3 t_2 t_3
private theorem c_4 : checkTwoVarTree false (-999424) (278528) (16384) (16384) (278528) (-999424) (16384) (16384) t_4 = true := combine_splitY3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨96,52⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨104,38⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨-1,1⟩ ⟨112,-14⟩ ⟨-1,-1⟩ 5) (.leaf ⟨-1,1⟩ ⟨110,-14⟩ ⟨-1,-1⟩ 5))) (.leaf ⟨-1,1⟩ ⟨108,-32⟩ ⟨-1,-1⟩ 7)))
private theorem c_5 : checkTwoVarTree false (-999424) (270336) (16384) (8192) (311296) (-999424) (16384) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨196,-32⟩ 5) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,16⟩ ⟨0,0⟩ 4) (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨184,-6⟩ 4) (.leaf ⟨-1,1⟩ ⟨110,-22⟩ ⟨-1,-1⟩ 3)) (.leaf ⟨-1,0⟩ ⟨96,32⟩ ⟨0,0⟩ 5))))
private theorem c_6 : checkTwoVarTree false (-999424) (286720) (16384) (8192) (311296) (-999424) (16384) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY2 t_5 t_6
private theorem c_7 : checkTwoVarTree false (-999424) (278528) (16384) (16384) (311296) (-999424) (16384) (16384) t_7 = true := combine_splitY2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitX3 t_4 t_7
private theorem c_8 : checkTwoVarTree false (-999424) (278528) (16384) (16384) (294912) (-999424) (32768) (16384) t_8 = true := combine_splitX3 (by decide) c_4 c_7
private def t_9 : TwoVarTree := .splitX2 t_1 t_8
private theorem c_9 : checkTwoVarTree false (-1015808) (278528) (32768) (16384) (294912) (-999424) (32768) (16384) t_9 = true := combine_splitX2 (by decide) c_1 c_8
private def t_10 : TwoVarTree := .splitY3 t_0 t_9
private theorem c_10 : checkTwoVarTree false (-1015808) (278528) (32768) (16384) (294912) (-1015808) (32768) (32768) t_10 = true := combine_splitY3 (by decide) c_0 c_9
private def t_11 : TwoVarTree := (.splitX2 .skip (.splitY3 .skip (.splitY2 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨96,52⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨104,34⟩ ⟨0,0⟩ 3)) (.splitY2 .skip (.leaf ⟨-1,1⟩ ⟨106,-24⟩ ⟨-1,-1⟩ 4))) (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨96,48⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨104,28⟩ ⟨0,0⟩ 3)) .skip)) (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨108,8⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨108,-24⟩ ⟨-1,-1⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨108,16⟩ ⟨0,0⟩ 4) .skip)))))
private theorem c_11 : checkTwoVarTree false (-1015808) (278528) (32768) (16384) (360448) (-1015808) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX3 t_10 t_11
private theorem c_12 : checkTwoVarTree false (-1015808) (278528) (32768) (16384) (327680) (-1015808) (65536) (32768) t_12 = true := combine_splitX3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .skip
private theorem c_13 : checkTwoVarTree false (-1032192) (311296) (16384) (16384) (294912) (-1015808) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .skip
private theorem c_14 : checkTwoVarTree false (-999424) (311296) (16384) (16384) (294912) (-1032192) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,-8⟩ ⟨0,0⟩ 4) (.splitY3 (.splitY2 (.leaf ⟨-1,0⟩ ⟨96,38⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨102,26⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,0⟩ ⟨104,32⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨168,-32⟩ 5) (.leaf ⟨-1,0⟩ ⟨100,28⟩ ⟨0,0⟩ 6))))
private theorem c_15 : checkTwoVarTree false (-999424) (303104) (16384) (8192) (294912) (-999424) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,24⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨104,40⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,42⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨104,38⟩ ⟨0,0⟩ 3)))
private theorem c_16 : checkTwoVarTree false (-999424) (319488) (16384) (8192) (294912) (-999424) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY2 t_15 t_16
private theorem c_17 : checkTwoVarTree false (-999424) (311296) (16384) (16384) (294912) (-999424) (32768) (16384) t_17 = true := combine_splitY2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitY3 t_14 t_17
private theorem c_18 : checkTwoVarTree false (-999424) (311296) (16384) (16384) (294912) (-1015808) (32768) (32768) t_18 = true := combine_splitY3 (by decide) c_14 c_17
private def t_19 : TwoVarTree := .splitX2 t_13 t_18
private theorem c_19 : checkTwoVarTree false (-1015808) (311296) (32768) (16384) (294912) (-1015808) (32768) (32768) t_19 = true := combine_splitX2 (by decide) c_13 c_18
private def t_20 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,6⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨96,36⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,30⟩ ⟨0,0⟩ 3) .skip))) (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,40⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨104,36⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,40⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨104,34⟩ ⟨0,0⟩ 3))))))
private theorem c_20 : checkTwoVarTree false (-1015808) (311296) (32768) (16384) (360448) (-1015808) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX3 t_19 t_20
private theorem c_21 : checkTwoVarTree false (-1015808) (311296) (32768) (16384) (327680) (-1015808) (65536) (32768) t_21 = true := combine_splitX3 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitY2 t_12 t_21
private theorem c_22 : checkTwoVarTree false (-1015808) (294912) (32768) (32768) (327680) (-1015808) (65536) (32768) t_22 = true := combine_splitY2 (by decide) c_12 c_21
private def t_23 : TwoVarTree := .skip
private theorem c_23 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (294912) (-1032192) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨168,-32⟩ 5)) .skip) .skip))
private theorem c_24 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (278528) (-1007616) (16384) (8192) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨13,-96⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY3 .skip (.leaf ⟨24,-93⟩ ⟨0,0⟩ ⟨128,0⟩ 3))) .skip) (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨13,-95⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨11,-46⟩ ⟨0,0⟩ ⟨64,0⟩ 5)) (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨96,46⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨96,34⟩ ⟨0,0⟩ 6)) (.splitY2 (.splitX3 (.leaf ⟨-1,1⟩ ⟨108,8⟩ ⟨-1,-1⟩ 6) .skip) (.splitX3 (.leaf ⟨-1,1⟩ ⟨124,-20⟩ ⟨-1,0⟩ 5) .skip)))) .skip))
private theorem c_25 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (278528) (-991232) (16384) (8192) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY3 t_24 t_25
private theorem c_26 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (278528) (-999424) (16384) (16384) t_26 = true := combine_splitY3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.splitY3 .skip (.splitY2 (.splitX2 (.splitX3 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨194,-8⟩ 4)) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨182,-2⟩ 4) (.leaf ⟨32,-89⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitY2 (.splitY3 .skip (.splitX2 (.leaf ⟨-1,1⟩ ⟨112,-16⟩ ⟨-1,-1⟩ 5) .skip)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨116,-4⟩ ⟨-1,-1⟩ 4) .skip))) .skip)))
private theorem c_27 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (311296) (-999424) (16384) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX3 t_26 t_27
private theorem c_28 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (294912) (-999424) (32768) (16384) t_28 = true := combine_splitX3 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitY3 t_23 t_28
private theorem c_29 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (294912) (-1015808) (32768) (32768) t_29 = true := combine_splitY3 (by decide) c_23 c_28
private def t_30 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitY3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,-82⟩ ⟨0,0⟩ ⟨132,8⟩ 5) .skip))) .skip))
private theorem c_30 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (360448) (-1015808) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX3 t_29 t_30
private theorem c_31 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (327680) (-1015808) (65536) (32768) t_31 = true := combine_splitX3 (by decide) c_29 c_30
private def t_32 : TwoVarTree := .splitX2 t_22 t_31
private theorem c_32 : checkTwoVarTree false (-983040) (294912) (65536) (32768) (327680) (-1015808) (65536) (32768) t_32 = true := combine_splitX2 (by decide) c_22 c_31
private def t_33 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨112,-8⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨114,2⟩ ⟨0,0⟩ 3)))) (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨128,30⟩ ⟨0,-1⟩ 5)))) (.splitX2 .skip (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨-1,0⟩ ⟨126,36⟩ ⟨0,0⟩ 7) (.leaf ⟨-1,0⟩ ⟨126,36⟩ ⟨0,0⟩ 5))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 7)))) (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,-6⟩ ⟨0,-1⟩ 4) .skip)) (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip))))
private theorem c_33 : checkTwoVarTree false (-1015808) (360448) (32768) (32768) (327680) (-1015808) (65536) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .skip
private theorem c_34 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (294912) (-1032192) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨96,42⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨104,36⟩ ⟨0,0⟩ 4)) (.splitY3 .skip (.splitY2 (.splitX3 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨-1,-1⟩ 4) (.leaf ⟨-1,1⟩ ⟨118,8⟩ ⟨-1,-1⟩ 5)) (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨-1,-1⟩ 5)))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,6⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨100,46⟩ ⟨0,0⟩ 5)) (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨112,18⟩ ⟨0,0⟩ 4))))) .skip)
private theorem c_35 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (278528) (-999424) (16384) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY3 (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,42⟩ ⟨0,0⟩ 4) .skip)) .skip) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨102,32⟩ ⟨0,0⟩ 5) .skip) (.splitX2 (.leaf ⟨-1,0⟩ ⟨114,6⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨-1,1⟩ ⟨124,0⟩ ⟨-1,-1⟩ 4) (.leaf ⟨-1,0⟩ ⟨104,30⟩ ⟨0,0⟩ 5)))) .skip))
private theorem c_36 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (311296) (-999424) (16384) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX3 t_35 t_36
private theorem c_37 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (294912) (-999424) (32768) (16384) t_37 = true := combine_splitX3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .splitY3 t_34 t_37
private theorem c_38 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (294912) (-1015808) (32768) (32768) t_38 = true := combine_splitY3 (by decide) c_34 c_37
private def t_39 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,52⟩ ⟨0,0⟩ 7) .skip) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,0⟩ ⟨0,0⟩ 4) .skip)) .skip) (.splitY3 .skip (.leaf ⟨-11,-82⟩ ⟨0,0⟩ ⟨136,-8⟩ 3))))
private theorem c_39 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (360448) (-1015808) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX3 t_38 t_39
private theorem c_40 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (327680) (-1015808) (65536) (32768) t_40 = true := combine_splitX3 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,-10⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,0⟩ ⟨110,2⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,0⟩ ⟨112,4⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,0⟩ ⟨108,-2⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨110,8⟩ ⟨0,0⟩ 3)))))
private theorem c_41 : checkTwoVarTree false (-966656) (368640) (16384) (8192) (294912) (-1015808) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨112,-14⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-14⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨112,-12⟩ ⟨0,0⟩ 4))))
private theorem c_42 : checkTwoVarTree false (-966656) (385024) (16384) (8192) (294912) (-1015808) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitY2 t_41 t_42
private theorem c_43 : checkTwoVarTree false (-966656) (376832) (16384) (16384) (294912) (-1015808) (32768) (32768) t_43 = true := combine_splitY2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitY3 .skip (.splitY2 (.splitX3 (.splitY3 .skip (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨12,-93⟩ ⟨0,0⟩ ⟨128,0⟩ 4) .skip) (.leaf ⟨-1,0⟩ ⟨102,4⟩ ⟨0,0⟩ 7)) .skip)) .skip) (.splitX3 (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨104,10⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,0⟩ ⟨104,8⟩ ⟨0,0⟩ 5)) .skip) (.splitX2 (.splitY2 .skip (.leaf ⟨-1,0⟩ ⟨102,12⟩ ⟨0,0⟩ 4)) .skip))))
private theorem c_44 : checkTwoVarTree false (-933888) (376832) (16384) (16384) (294912) (-1015808) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitX2 t_43 t_44
private theorem c_45 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (294912) (-1015808) (32768) (32768) t_45 = true := combine_splitX2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,-14⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨108,4⟩ ⟨0,0⟩ 7)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,-8⟩ ⟨0,0⟩ 3) .skip))) (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-10⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨112,-8⟩ ⟨0,0⟩ 4)) (.leaf ⟨2,-69⟩ ⟨0,0⟩ ⟨120,14⟩ 7)))) .skip)
private theorem c_46 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (360448) (-1015808) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX3 t_45 t_46
private theorem c_47 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (327680) (-1015808) (65536) (32768) t_47 = true := combine_splitX3 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitY2 t_40 t_47
private theorem c_48 : checkTwoVarTree false (-950272) (360448) (32768) (32768) (327680) (-1015808) (65536) (32768) t_48 = true := combine_splitY2 (by decide) c_40 c_47
private def t_49 : TwoVarTree := .splitX2 t_33 t_48
private theorem c_49 : checkTwoVarTree false (-983040) (360448) (65536) (32768) (327680) (-1015808) (65536) (32768) t_49 = true := combine_splitX2 (by decide) c_33 c_48
private def t_50 : TwoVarTree := .splitY2 t_32 t_49
private theorem c_50 : checkTwoVarTree false (-983040) (327680) (65536) (65536) (327680) (-1015808) (65536) (32768) t_50 = true := combine_splitY2 (by decide) c_32 c_49
private def t_51 : TwoVarTree := .skip
private theorem c_51 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (327680) (-1015808) (65536) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX2 t_50 t_51
private theorem c_52 : checkTwoVarTree false (-917504) (327680) (131072) (65536) (327680) (-1015808) (65536) (32768) t_52 = true := combine_splitX2 (by decide) c_50 c_51

def s2_tree_24 : TwoVarTree := t_52
theorem s2_cert_24 : checkTwoVarTree false (-917504) (327680) (131072) (65536) (327680) (-1015808) (65536) (32768) s2_tree_24 = true := c_52

end DualSmale
