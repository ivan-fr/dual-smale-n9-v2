import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree false (-1032192) (278528) (16384) (16384) (294912) (-950272) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,8⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨108,26⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,0⟩ ⟨96,42⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨104,12⟩ ⟨0,0⟩ 5)))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_1 : checkTwoVarTree false (-999424) (270336) (16384) (8192) (294912) (-950272) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,6⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨112,8⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,24⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨104,28⟩ ⟨0,0⟩ 4))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_2 : checkTwoVarTree false (-999424) (286720) (16384) (8192) (294912) (-950272) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY2 t_1 t_2
private theorem c_3 : checkTwoVarTree false (-999424) (278528) (16384) (16384) (294912) (-950272) (32768) (32768) t_3 = true := combine_splitY2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitX2 t_0 t_3
private theorem c_4 : checkTwoVarTree false (-1015808) (278528) (32768) (16384) (294912) (-950272) (32768) (32768) t_4 = true := combine_splitX2 (by decide) c_0 c_3
private def t_5 : TwoVarTree := .skip
private theorem c_5 : checkTwoVarTree false (-1032192) (278528) (16384) (16384) (360448) (-950272) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,40⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨-1,1⟩ ⟨112,-14⟩ ⟨-1,-1⟩ 5) (.leaf ⟨-1,1⟩ ⟨112,-14⟩ ⟨-1,-1⟩ 4))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,32⟩ ⟨0,0⟩ 5) (.splitY2 (.splitY3 (.leaf ⟨-1,1⟩ ⟨118,6⟩ ⟨-2,-1⟩ 7) (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨-2,-1⟩ 4)) (.leaf ⟨-1,1⟩ ⟨122,4⟩ ⟨-2,-1⟩ 4))))
private theorem c_6 : checkTwoVarTree false (-999424) (270336) (16384) (8192) (360448) (-966656) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,26⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨104,28⟩ ⟨0,0⟩ 3)))
private theorem c_7 : checkTwoVarTree false (-999424) (270336) (16384) (8192) (360448) (-933888) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY3 t_6 t_7
private theorem c_8 : checkTwoVarTree false (-999424) (270336) (16384) (8192) (360448) (-950272) (32768) (32768) t_8 = true := combine_splitY3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,12⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,0⟩ ⟨96,28⟩ ⟨0,0⟩ 7) (.leaf ⟨-1,0⟩ ⟨96,34⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨110,16⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨-2,-1⟩ 6))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨112,-14⟩ ⟨0,0⟩ 7)))
private theorem c_9 : checkTwoVarTree false (-999424) (286720) (16384) (8192) (360448) (-950272) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY2 t_8 t_9
private theorem c_10 : checkTwoVarTree false (-999424) (278528) (16384) (16384) (360448) (-950272) (32768) (32768) t_10 = true := combine_splitY2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitX2 t_5 t_10
private theorem c_11 : checkTwoVarTree false (-1015808) (278528) (32768) (16384) (360448) (-950272) (32768) (32768) t_11 = true := combine_splitX2 (by decide) c_5 c_10
private def t_12 : TwoVarTree := .splitX3 t_4 t_11
private theorem c_12 : checkTwoVarTree false (-1015808) (278528) (32768) (16384) (327680) (-950272) (65536) (32768) t_12 = true := combine_splitX3 (by decide) c_4 c_11
private def t_13 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,16⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,16⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨110,10⟩ ⟨0,0⟩ 3))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.leaf ⟨-1,0⟩ ⟨128,32⟩ ⟨0,0⟩ 7) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))
private theorem c_13 : checkTwoVarTree false (-1015808) (311296) (32768) (16384) (294912) (-950272) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .skip
private theorem c_14 : checkTwoVarTree false (-1032192) (311296) (16384) (16384) (360448) (-950272) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,-12⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨102,26⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨96,40⟩ ⟨0,0⟩ 4))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_15 : checkTwoVarTree false (-999424) (303104) (16384) (8192) (360448) (-950272) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,24⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨110,24⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,36⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨108,28⟩ ⟨0,0⟩ 3))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_16 : checkTwoVarTree false (-999424) (319488) (16384) (8192) (360448) (-950272) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY2 t_15 t_16
private theorem c_17 : checkTwoVarTree false (-999424) (311296) (16384) (16384) (360448) (-950272) (32768) (32768) t_17 = true := combine_splitY2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitX2 t_14 t_17
private theorem c_18 : checkTwoVarTree false (-1015808) (311296) (32768) (16384) (360448) (-950272) (32768) (32768) t_18 = true := combine_splitX2 (by decide) c_14 c_17
private def t_19 : TwoVarTree := .splitX3 t_13 t_18
private theorem c_19 : checkTwoVarTree false (-1015808) (311296) (32768) (16384) (327680) (-950272) (65536) (32768) t_19 = true := combine_splitX3 (by decide) c_13 c_18
private def t_20 : TwoVarTree := .splitY2 t_12 t_19
private theorem c_20 : checkTwoVarTree false (-1015808) (294912) (32768) (32768) (327680) (-950272) (65536) (32768) t_20 = true := combine_splitY2 (by decide) c_12 c_19
private def t_21 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨112,-32⟩ ⟨-1,-1⟩ 5) (.leaf ⟨-1,1⟩ ⟨112,-32⟩ ⟨-1,-1⟩ 3)) (.splitX3 (.leaf ⟨10,-63⟩ ⟨0,0⟩ ⟨64,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨198,-8⟩ 6))) (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨96,26⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨96,32⟩ ⟨0,0⟩ 4)) (.leaf ⟨26,-125⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) .skip)
private theorem c_21 : checkTwoVarTree false (-950272) (278528) (32768) (16384) (278528) (-974848) (16384) (8192) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitX2 (.leaf ⟨26,-125⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨27,-125⟩ ⟨0,0⟩ ⟨128,0⟩ 5))
private theorem c_22 : checkTwoVarTree false (-950272) (311296) (32768) (16384) (278528) (-974848) (16384) (8192) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY2 t_21 t_22
private theorem c_23 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (278528) (-974848) (16384) (8192) t_23 = true := combine_splitY2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨29,-125⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨15,-62⟩ ⟨0,0⟩ ⟨64,0⟩ 7)) (.splitX2 (.leaf ⟨28,-125⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitX3 (.leaf ⟨23,-126⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨37,-123⟩ ⟨0,0⟩ ⟨128,0⟩ 3))))
private theorem c_24 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (278528) (-958464) (16384) (8192) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY3 t_23 t_24
private theorem c_25 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (278528) (-966656) (16384) (16384) t_25 = true := combine_splitY3 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨184,-6⟩ 4) (.leaf ⟨33,-86⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨-1,1⟩ ⟨108,-20⟩ ⟨-1,-1⟩ 5) .skip)) (.splitY2 (.splitX2 (.leaf ⟨-1,1⟩ ⟨110,-24⟩ ⟨-1,-1⟩ 6) .skip) (.splitX2 (.leaf ⟨-1,1⟩ ⟨112,-20⟩ ⟨-1,-1⟩ 3) .skip)))) .skip)
private theorem c_26 : checkTwoVarTree false (-950272) (278528) (32768) (16384) (311296) (-974848) (16384) (8192) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,1⟩ ⟨114,-10⟩ ⟨-1,-1⟩ 3) (.splitX3 (.splitY3 .skip (.leaf ⟨-1,1⟩ ⟨110,-6⟩ ⟨-1,-1⟩ 4)) (.splitY3 .skip (.leaf ⟨-1,1⟩ ⟨112,-16⟩ ⟨-1,-1⟩ 7)))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,24⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨-1,1⟩ ⟨108,4⟩ ⟨-1,-1⟩ 4) (.leaf ⟨-1,1⟩ ⟨112,8⟩ ⟨-1,-1⟩ 4)))) .skip)
private theorem c_27 : checkTwoVarTree false (-950272) (311296) (32768) (16384) (311296) (-974848) (16384) (8192) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitY2 t_26 t_27
private theorem c_28 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (311296) (-974848) (16384) (8192) t_28 = true := combine_splitY2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨112,-12⟩ ⟨-1,-1⟩ 3) (.leaf ⟨-1,0⟩ ⟨96,28⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨47,119⟩ 3) (.leaf ⟨-5,-128⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitX3 (.leaf ⟨-1,1⟩ ⟨120,-34⟩ ⟨-2,0⟩ 5) (.leaf ⟨-5,-128⟩ ⟨0,0⟩ ⟨128,0⟩ 3))))
private theorem c_29 : checkTwoVarTree false (-966656) (270336) (16384) (8192) (311296) (-958464) (16384) (8192) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,38⟩ ⟨0,0⟩ 4) (.splitY2 (.splitX3 (.leaf ⟨-1,1⟩ ⟨110,-20⟩ ⟨-1,-1⟩ 3) (.leaf ⟨-5,-128⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.leaf ⟨-1,1⟩ ⟨110,-18⟩ ⟨-1,-1⟩ 3)))
private theorem c_30 : checkTwoVarTree false (-966656) (286720) (16384) (8192) (311296) (-958464) (16384) (8192) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitY2 t_29 t_30
private theorem c_31 : checkTwoVarTree false (-966656) (278528) (16384) (16384) (311296) (-958464) (16384) (8192) t_31 = true := combine_splitY2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨47,119⟩ 4) .skip)
private theorem c_32 : checkTwoVarTree false (-933888) (278528) (16384) (16384) (311296) (-958464) (16384) (8192) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX2 t_31 t_32
private theorem c_33 : checkTwoVarTree false (-950272) (278528) (32768) (16384) (311296) (-958464) (16384) (8192) t_33 = true := combine_splitX2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨108,16⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨112,-6⟩ ⟨-1,-1⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,-6⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨96,44⟩ ⟨0,0⟩ 4))) (.splitX3 (.leaf ⟨120,-16⟩ ⟨0,-1⟩ ⟨47,159⟩ 2) (.leaf ⟨-1,-32⟩ ⟨0,0⟩ ⟨32,0⟩ 3)))
private theorem c_34 : checkTwoVarTree false (-950272) (311296) (32768) (16384) (311296) (-958464) (16384) (8192) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY2 t_33 t_34
private theorem c_35 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (311296) (-958464) (16384) (8192) t_35 = true := combine_splitY2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitY3 t_28 t_35
private theorem c_36 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (311296) (-966656) (16384) (16384) t_36 = true := combine_splitY3 (by decide) c_28 c_35
private def t_37 : TwoVarTree := .splitX3 t_25 t_36
private theorem c_37 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (294912) (-966656) (32768) (16384) t_37 = true := combine_splitX3 (by decide) c_25 c_36
private def t_38 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨96,36⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨108,8⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨104,4⟩ ⟨-1,-1⟩ 4))) (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨104,26⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,6⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨96,28⟩ ⟨0,0⟩ 4))))
private theorem c_38 : checkTwoVarTree false (-966656) (278528) (16384) (16384) (294912) (-933888) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 (.leaf ⟨26,-125⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨40,105⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨41,102⟩ 3) (.leaf ⟨-1,-128⟩ ⟨0,0⟩ ⟨128,0⟩ 2)) (.leaf ⟨-3,-128⟩ ⟨0,0⟩ ⟨128,0⟩ 3)))
private theorem c_39 : checkTwoVarTree false (-933888) (278528) (16384) (16384) (294912) (-933888) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX2 t_38 t_39
private theorem c_40 : checkTwoVarTree false (-950272) (278528) (32768) (16384) (294912) (-933888) (32768) (16384) t_40 = true := combine_splitX2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,34⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨104,26⟩ ⟨0,0⟩ 3))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_41 : checkTwoVarTree false (-966656) (311296) (16384) (16384) (294912) (-933888) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,30⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,1⟩ ⟨120,-22⟩ ⟨-2,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨116,-20⟩ ⟨-2,0⟩ 5)) (.leaf ⟨-1,1⟩ ⟨120,-12⟩ ⟨-1,-1⟩ 2)) (.leaf ⟨-1,1⟩ ⟨122,-18⟩ ⟨-2,0⟩ 5))) (.splitY3 (.splitX3 (.leaf ⟨140,-8⟩ ⟨0,-1⟩ ⟨35,146⟩ 2) (.leaf ⟨56,4⟩ ⟨0,0⟩ ⟨-6,53⟩ 2)) (.leaf ⟨-3,-128⟩ ⟨0,0⟩ ⟨128,0⟩ 3)))
private theorem c_42 : checkTwoVarTree false (-933888) (303104) (16384) (8192) (294912) (-933888) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨108,30⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨26,71⟩ 6)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,42⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,1⟩ ⟨114,0⟩ ⟨-1,-1⟩ 4) (.leaf ⟨-7,-138⟩ ⟨0,0⟩ ⟨128,2⟩ 3)) (.leaf ⟨-1,1⟩ ⟨118,-4⟩ ⟨-1,-1⟩ 3)) (.splitY3 (.leaf ⟨-1,1⟩ ⟨128,-36⟩ ⟨-2,0⟩ 6) (.leaf ⟨-1,0⟩ ⟨100,34⟩ ⟨0,0⟩ 3)))))
private theorem c_43 : checkTwoVarTree false (-933888) (319488) (16384) (8192) (294912) (-933888) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY2 t_42 t_43
private theorem c_44 : checkTwoVarTree false (-933888) (311296) (16384) (16384) (294912) (-933888) (32768) (16384) t_44 = true := combine_splitY2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitX2 t_41 t_44
private theorem c_45 : checkTwoVarTree false (-950272) (311296) (32768) (16384) (294912) (-933888) (32768) (16384) t_45 = true := combine_splitX2 (by decide) c_41 c_44
private def t_46 : TwoVarTree := .splitY2 t_40 t_45
private theorem c_46 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (294912) (-933888) (32768) (16384) t_46 = true := combine_splitY2 (by decide) c_40 c_45
private def t_47 : TwoVarTree := .splitY3 t_37 t_46
private theorem c_47 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (294912) (-950272) (32768) (32768) t_47 = true := combine_splitY3 (by decide) c_37 c_46
private def t_48 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨96,-16⟩ ⟨0,0⟩ ⟨17,136⟩ 3) (.leaf ⟨1,-121⟩ ⟨-1,0⟩ ⟨158,-16⟩ 2)) .skip) (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-3,-94⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨-3,-124⟩ ⟨-1,0⟩ ⟨170,-10⟩ 2)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨114,-2⟩ ⟨-1,-1⟩ 4) (.splitX3 (.leaf ⟨5,-49⟩ ⟨0,0⟩ ⟨66,8⟩ 3) .skip))) .skip))
private theorem c_48 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (344064) (-974848) (16384) (8192) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY2 (.leaf ⟨5,-142⟩ ⟨-1,0⟩ ⟨154,-8⟩ 3) (.splitX2 (.leaf ⟨21,-126⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨-5,-71⟩ ⟨0,0⟩ ⟨80,0⟩ 5)))
private theorem c_49 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (344064) (-958464) (16384) (8192) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY3 t_48 t_49
private theorem c_50 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (344064) (-966656) (16384) (16384) t_50 = true := combine_splitY3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitY3 (.leaf ⟨136,10⟩ ⟨0,-1⟩ ⟨2,186⟩ 5) (.splitY2 (.leaf ⟨144,-2⟩ ⟨0,-1⟩ ⟨8,184⟩ 4) (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨126,-2⟩ ⟨-2,-1⟩ 4) (.leaf ⟨-1,1⟩ ⟨108,-8⟩ ⟨-1,-1⟩ 3)) .skip) (.splitX2 (.leaf ⟨-1,1⟩ ⟨114,-6⟩ ⟨-1,-1⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,128⟩ 5))) .skip)))
private theorem c_51 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (376832) (-966656) (16384) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX3 t_50 t_51
private theorem c_52 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (360448) (-966656) (32768) (16384) t_52 = true := combine_splitX3 (by decide) c_50 c_51
private def t_53 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-9,128⟩ 3) (.leaf ⟨130,0⟩ ⟨0,0⟩ ⟨-11,113⟩ 3)) (.splitX2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-4,51⟩ 5) (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-5,64⟩ 3) (.leaf ⟨68,0⟩ ⟨0,0⟩ ⟨-4,55⟩ 2)))) (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-1,64⟩ 5) (.leaf ⟨-1,-16⟩ ⟨0,0⟩ ⟨16,0⟩ 6)))
private theorem c_53 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (360448) (-933888) (32768) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitY3 t_52 t_53
private theorem c_54 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (360448) (-950272) (32768) (32768) t_54 = true := combine_splitY3 (by decide) c_52 c_53
private def t_55 : TwoVarTree := .splitX3 t_47 t_54
private theorem c_55 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (327680) (-950272) (65536) (32768) t_55 = true := combine_splitX3 (by decide) c_47 c_54
private def t_56 : TwoVarTree := .splitX2 t_20 t_55
private theorem c_56 : checkTwoVarTree false (-983040) (294912) (65536) (32768) (327680) (-950272) (65536) (32768) t_56 = true := combine_splitX2 (by decide) c_20 c_55
private def t_57 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,4⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨128,44⟩ ⟨0,0⟩ 5)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))) (.splitX3 (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5))))
private theorem c_57 : checkTwoVarTree false (-1015808) (360448) (32768) (32768) (327680) (-950272) (65536) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,36⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨108,32⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,4⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,1⟩ ⟨126,0⟩ ⟨-1,-1⟩ 4) (.leaf ⟨-1,0⟩ ⟨102,36⟩ ⟨0,0⟩ 4)))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_58 : checkTwoVarTree false (-966656) (335872) (16384) (8192) (294912) (-950272) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨136,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨120,-4⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨130,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨114,10⟩ ⟨0,0⟩ 4))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_59 : checkTwoVarTree false (-966656) (352256) (16384) (8192) (294912) (-950272) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY2 t_58 t_59
private theorem c_60 : checkTwoVarTree false (-966656) (344064) (16384) (16384) (294912) (-950272) (32768) (32768) t_60 = true := combine_splitY2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨26,-125⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨102,34⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,1⟩ ⟨124,-40⟩ ⟨-1,0⟩ 4)) (.splitY3 .skip (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨17,50⟩ 4))) (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨-1,1⟩ ⟨120,0⟩ ⟨-1,-1⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨-1,1⟩ ⟨120,0⟩ ⟨-1,-1⟩ 5) .skip) (.leaf ⟨-1,0⟩ ⟨102,30⟩ ⟨0,0⟩ 3))) (.splitY3 .skip (.splitX3 (.leaf ⟨120,-10⟩ ⟨0,-1⟩ ⟨44,165⟩ 2) .skip))))
private theorem c_61 : checkTwoVarTree false (-933888) (335872) (16384) (8192) (294912) (-966656) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,-10⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨108,8⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,1⟩ ⟨116,0⟩ ⟨-1,-1⟩ 4) (.leaf ⟨-1,0⟩ ⟨102,4⟩ ⟨0,0⟩ 4))))
private theorem c_62 : checkTwoVarTree false (-933888) (335872) (16384) (8192) (294912) (-933888) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY3 t_61 t_62
private theorem c_63 : checkTwoVarTree false (-933888) (335872) (16384) (8192) (294912) (-950272) (32768) (32768) t_63 = true := combine_splitY3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨104,24⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨108,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨100,-4⟩ ⟨0,0⟩ 5)) (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨102,-4⟩ ⟨0,0⟩ 3))))
private theorem c_64 : checkTwoVarTree false (-933888) (352256) (16384) (8192) (278528) (-966656) (16384) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨-1,1⟩ ⟨118,0⟩ ⟨-1,-1⟩ 7) (.leaf ⟨-1,0⟩ ⟨108,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨104,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,0⟩ ⟨0,0⟩ 3) .skip)) (.leaf ⟨-1,0⟩ ⟨108,-12⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨-1,1⟩ ⟨116,0⟩ ⟨-1,-1⟩ 4) .skip)) (.splitY3 .skip (.leaf ⟨-1,1⟩ ⟨116,0⟩ ⟨-1,-1⟩ 4))))
private theorem c_65 : checkTwoVarTree false (-933888) (352256) (16384) (8192) (311296) (-966656) (16384) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitX3 t_64 t_65
private theorem c_66 : checkTwoVarTree false (-933888) (352256) (16384) (8192) (294912) (-966656) (32768) (16384) t_66 = true := combine_splitX3 (by decide) c_64 c_65
private def t_67 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨112,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨104,-6⟩ ⟨0,0⟩ 4)))
private theorem c_67 : checkTwoVarTree false (-933888) (352256) (16384) (8192) (294912) (-933888) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY3 t_66 t_67
private theorem c_68 : checkTwoVarTree false (-933888) (352256) (16384) (8192) (294912) (-950272) (32768) (32768) t_68 = true := combine_splitY3 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitY2 t_63 t_68
private theorem c_69 : checkTwoVarTree false (-933888) (344064) (16384) (16384) (294912) (-950272) (32768) (32768) t_69 = true := combine_splitY2 (by decide) c_63 c_68
private def t_70 : TwoVarTree := .splitX2 t_60 t_69
private theorem c_70 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (294912) (-950272) (32768) (32768) t_70 = true := combine_splitX2 (by decide) c_60 c_69
private def t_71 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,36⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨-1,1⟩ ⟨108,8⟩ ⟨-1,-1⟩ 5) (.leaf ⟨-1,0⟩ ⟨96,48⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,1⟩ ⟨120,0⟩ ⟨-1,-1⟩ 5))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,32⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,1⟩ ⟨112,0⟩ ⟨-1,-1⟩ 3)) (.leaf ⟨-1,1⟩ ⟨112,0⟩ ⟨-1,-1⟩ 4))))
private theorem c_71 : checkTwoVarTree false (-966656) (335872) (16384) (8192) (360448) (-966656) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨108,36⟩ ⟨0,0⟩ 3)))
private theorem c_72 : checkTwoVarTree false (-966656) (335872) (16384) (8192) (360448) (-933888) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY3 t_71 t_72
private theorem c_73 : checkTwoVarTree false (-966656) (335872) (16384) (8192) (360448) (-950272) (32768) (32768) t_73 = true := combine_splitY3 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,10⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,0⟩ ⟨100,36⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨108,8⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨118,8⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,0⟩ ⟨100,32⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,0⟩ ⟨106,2⟩ ⟨0,0⟩ 4)))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6)))
private theorem c_74 : checkTwoVarTree false (-966656) (352256) (16384) (8192) (360448) (-950272) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitY2 t_73 t_74
private theorem c_75 : checkTwoVarTree false (-966656) (344064) (16384) (16384) (360448) (-950272) (32768) (32768) t_75 = true := combine_splitY2 (by decide) c_73 c_74
private def t_76 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 .skip (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-5,64⟩ 5)) .skip) (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,28⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,103⟩ 7)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨100,4⟩ ⟨-1,-1⟩ 4) (.splitY3 .skip (.leaf ⟨60,0⟩ ⟨0,0⟩ ⟨-1,52⟩ 3)))))
private theorem c_76 : checkTwoVarTree false (-933888) (335872) (16384) (8192) (360448) (-950272) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 .skip (.splitX2 (.leaf ⟨21,-126⟩ ⟨0,0⟩ ⟨128,0⟩ 5) .skip)) (.splitY3 .skip (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-1,64⟩ 4))) (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨112,0⟩ ⟨-1,-1⟩ 5)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,0⟩ ⟨0,0⟩ 6) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,1⟩ ⟨128,-48⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨64,-8⟩ ⟨0,0⟩ ⟨1,64⟩ 3) (.leaf ⟨-1,0⟩ ⟨96,-16⟩ ⟨0,0⟩ 3))))))
private theorem c_77 : checkTwoVarTree false (-933888) (352256) (16384) (8192) (360448) (-950272) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY2 t_76 t_77
private theorem c_78 : checkTwoVarTree false (-933888) (344064) (16384) (16384) (360448) (-950272) (32768) (32768) t_78 = true := combine_splitY2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitX2 t_75 t_78
private theorem c_79 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (360448) (-950272) (32768) (32768) t_79 = true := combine_splitX2 (by decide) c_75 c_78
private def t_80 : TwoVarTree := .splitX3 t_70 t_79
private theorem c_80 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (327680) (-950272) (65536) (32768) t_80 = true := combine_splitX3 (by decide) c_70 c_79
private def t_81 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨136,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨-1,0⟩ ⟨136,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨118,-4⟩ ⟨0,0⟩ 3))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6))
private theorem c_81 : checkTwoVarTree false (-966656) (376832) (16384) (16384) (294912) (-950272) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨110,-6⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨-1,1⟩ ⟨112,-48⟩ ⟨-1,0⟩ 4) (.splitY3 (.leaf ⟨-1,1⟩ ⟨120,-38⟩ ⟨-1,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨108,0⟩ ⟨0,0⟩ 3)))) (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨104,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨106,6⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,1⟩ ⟨102,16⟩ ⟨-1,-1⟩ 3)) (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨96,-18⟩ ⟨0,0⟩ 3)))))
private theorem c_82 : checkTwoVarTree false (-933888) (368640) (16384) (8192) (294912) (-966656) (32768) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,-1⟩ ⟨130,16⟩ ⟨0,0⟩ 4)))
private theorem c_83 : checkTwoVarTree false (-933888) (368640) (16384) (8192) (294912) (-933888) (32768) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitY3 t_82 t_83
private theorem c_84 : checkTwoVarTree false (-933888) (368640) (16384) (8192) (294912) (-950272) (32768) (32768) t_84 = true := combine_splitY3 (by decide) c_82 c_83
private def t_85 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨118,8⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨104,8⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨110,10⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨-1,1⟩ ⟨120,-32⟩ ⟨-1,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨124,-36⟩ ⟨-1,0⟩ 3)))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_85 : checkTwoVarTree false (-933888) (385024) (16384) (8192) (294912) (-950272) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitY2 t_84 t_85
private theorem c_86 : checkTwoVarTree false (-933888) (376832) (16384) (16384) (294912) (-950272) (32768) (32768) t_86 = true := combine_splitY2 (by decide) c_84 c_85
private def t_87 : TwoVarTree := .splitX2 t_81 t_86
private theorem c_87 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (294912) (-950272) (32768) (32768) t_87 = true := combine_splitX2 (by decide) c_81 c_86
private def t_88 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨126,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨110,8⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨108,-2⟩ ⟨0,0⟩ 4))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_88 : checkTwoVarTree false (-966656) (368640) (16384) (8192) (360448) (-950272) (32768) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨134,10⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨112,-18⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨112,-12⟩ ⟨0,0⟩ 3))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_89 : checkTwoVarTree false (-966656) (385024) (16384) (8192) (360448) (-950272) (32768) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitY2 t_88 t_89
private theorem c_90 : checkTwoVarTree false (-966656) (376832) (16384) (16384) (360448) (-950272) (32768) (32768) t_90 = true := combine_splitY2 (by decide) c_88 c_89
private def t_91 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨114,0⟩ ⟨-1,-1⟩ 6) (.leaf ⟨-1,1⟩ ⟨118,0⟩ ⟨-1,-1⟩ 4)) (.splitY3 .skip (.splitY2 .skip (.leaf ⟨-1,1⟩ ⟨112,2⟩ ⟨-1,-1⟩ 4)))) (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨-1,1⟩ ⟨110,0⟩ ⟨-1,-1⟩ 3)) (.leaf ⟨-1,1⟩ ⟨128,2⟩ ⟨-2,-1⟩ 5)) .skip))
private theorem c_91 : checkTwoVarTree false (-933888) (368640) (16384) (8192) (360448) (-966656) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨118,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨102,8⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨108,-2⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,1⟩ ⟨126,-42⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨110,0⟩ ⟨-1,-1⟩ 3))))
private theorem c_92 : checkTwoVarTree false (-933888) (368640) (16384) (8192) (360448) (-933888) (32768) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitY3 t_91 t_92
private theorem c_93 : checkTwoVarTree false (-933888) (368640) (16384) (8192) (360448) (-950272) (32768) (32768) t_93 = true := combine_splitY3 (by decide) c_91 c_92
private def t_94 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨102,10⟩ ⟨0,0⟩ 7) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,1⟩ ⟨104,14⟩ ⟨-1,-1⟩ 3)) (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨96,38⟩ ⟨0,0⟩ 3)))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,38⟩ ⟨0,0⟩ 6) .skip)) (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨112,8⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,-18⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨102,8⟩ ⟨0,0⟩ 4))))
private theorem c_94 : checkTwoVarTree false (-933888) (385024) (16384) (8192) (360448) (-950272) (32768) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitY2 t_93 t_94
private theorem c_95 : checkTwoVarTree false (-933888) (376832) (16384) (16384) (360448) (-950272) (32768) (32768) t_95 = true := combine_splitY2 (by decide) c_93 c_94
private def t_96 : TwoVarTree := .splitX2 t_90 t_95
private theorem c_96 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (360448) (-950272) (32768) (32768) t_96 = true := combine_splitX2 (by decide) c_90 c_95
private def t_97 : TwoVarTree := .splitX3 t_87 t_96
private theorem c_97 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (327680) (-950272) (65536) (32768) t_97 = true := combine_splitX3 (by decide) c_87 c_96
private def t_98 : TwoVarTree := .splitY2 t_80 t_97
private theorem c_98 : checkTwoVarTree false (-950272) (360448) (32768) (32768) (327680) (-950272) (65536) (32768) t_98 = true := combine_splitY2 (by decide) c_80 c_97
private def t_99 : TwoVarTree := .splitX2 t_57 t_98
private theorem c_99 : checkTwoVarTree false (-983040) (360448) (65536) (32768) (327680) (-950272) (65536) (32768) t_99 = true := combine_splitX2 (by decide) c_57 c_98
private def t_100 : TwoVarTree := .splitY2 t_56 t_99
private theorem c_100 : checkTwoVarTree false (-983040) (327680) (65536) (65536) (327680) (-950272) (65536) (32768) t_100 = true := combine_splitY2 (by decide) c_56 c_99
private def t_101 : TwoVarTree := (.splitX2 (.splitY3 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY3 .skip (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨-2,19⟩ 4)))) .skip)
private theorem c_101 : checkTwoVarTree false (-851968) (294912) (65536) (32768) (294912) (-950272) (32768) (32768) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨34,103⟩ 3) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨17,52⟩ 3) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨9,25⟩ 3)) .skip))) (.splitY3 .skip (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨37,97⟩ 3) .skip) .skip))))
private theorem c_102 : checkTwoVarTree false (-884736) (360448) (32768) (32768) (294912) (-966656) (32768) (16384) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := (.leaf ⟨138,-34⟩ ⟨0,1⟩ ⟨1,12⟩ 4)
private theorem c_103 : checkTwoVarTree false (-884736) (360448) (32768) (32768) (278528) (-933888) (16384) (16384) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 .skip (.splitY2 (.leaf ⟨96,6⟩ ⟨0,0⟩ ⟨-10,75⟩ 4) (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,-12⟩ ⟨0,0⟩ 4) .skip))) (.leaf ⟨31,1⟩ ⟨0,0⟩ ⟨-3,27⟩ 4)) .skip) (.splitX2 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,-14⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨116,8⟩ ⟨0,0⟩ ⟨-11,89⟩ 6)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-8,71⟩ 3)) .skip)) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 4)))
private theorem c_104 : checkTwoVarTree false (-884736) (360448) (32768) (32768) (311296) (-933888) (16384) (16384) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitX3 t_103 t_104
private theorem c_105 : checkTwoVarTree false (-884736) (360448) (32768) (32768) (294912) (-933888) (32768) (16384) t_105 = true := combine_splitX3 (by decide) c_103 c_104
private def t_106 : TwoVarTree := .splitY3 t_102 t_105
private theorem c_106 : checkTwoVarTree false (-884736) (360448) (32768) (32768) (294912) (-950272) (32768) (32768) t_106 = true := combine_splitY3 (by decide) c_102 c_105
private def t_107 : TwoVarTree := .skip
private theorem c_107 : checkTwoVarTree false (-819200) (360448) (32768) (32768) (294912) (-950272) (32768) (32768) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := .splitX2 t_106 t_107
private theorem c_108 : checkTwoVarTree false (-851968) (360448) (65536) (32768) (294912) (-950272) (32768) (32768) t_108 = true := combine_splitX2 (by decide) c_106 c_107
private def t_109 : TwoVarTree := .splitY2 t_101 t_108
private theorem c_109 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (294912) (-950272) (32768) (32768) t_109 = true := combine_splitY2 (by decide) c_101 c_108
private def t_110 : TwoVarTree := (.splitY3 .skip (.splitY2 (.splitX2 (.splitX3 (.splitY3 .skip (.leaf ⟨68,-2⟩ ⟨0,0⟩ ⟨-3,55⟩ 3)) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,103⟩ 3) (.leaf ⟨6,-153⟩ ⟨0,0⟩ ⟨112,16⟩ 3)) (.splitY3 .skip (.leaf ⟨128,-8⟩ ⟨0,0⟩ ⟨3,106⟩ 3))) .skip)))
private theorem c_110 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (360448) (-950272) (32768) (32768) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitX3 t_109 t_110
private theorem c_111 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (327680) (-950272) (65536) (32768) t_111 = true := combine_splitX3 (by decide) c_109 c_110
private def t_112 : TwoVarTree := .splitX2 t_100 t_111
private theorem c_112 : checkTwoVarTree false (-917504) (327680) (131072) (65536) (327680) (-950272) (65536) (32768) t_112 = true := combine_splitX2 (by decide) c_100 c_111

def s2_tree_25 : TwoVarTree := t_112
theorem s2_cert_25 : checkTwoVarTree false (-917504) (327680) (131072) (65536) (327680) (-950272) (65536) (32768) s2_tree_25 = true := c_112

end DualSmale
