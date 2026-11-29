import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree false (-1032192) (278528) (16384) (16384) (557056) (-884736) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨102,16⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨126,-32⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,36⟩ ⟨0,0⟩ 3) .skip)) (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,28⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨96,-16⟩ ⟨-1,-1⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨102,16⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨124,-36⟩ ⟨0,0⟩ 4))))
private theorem c_1 : checkTwoVarTree false (-999424) (270336) (16384) (8192) (557056) (-884736) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨108,16⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨96,-24⟩ ⟨-1,-1⟩ 3)) (.leaf ⟨-1,1⟩ ⟨110,-18⟩ ⟨-1,-1⟩ 5)) (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,16⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨100,-18⟩ ⟨-1,-1⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨108,16⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨104,-12⟩ ⟨-1,-1⟩ 3))))
private theorem c_2 : checkTwoVarTree false (-999424) (286720) (16384) (8192) (557056) (-884736) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY2 t_1 t_2
private theorem c_3 : checkTwoVarTree false (-999424) (278528) (16384) (16384) (557056) (-884736) (32768) (32768) t_3 = true := combine_splitY2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitX2 t_0 t_3
private theorem c_4 : checkTwoVarTree false (-1015808) (278528) (32768) (16384) (557056) (-884736) (32768) (32768) t_4 = true := combine_splitX2 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,36⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨124,-28⟩ ⟨0,0⟩ 4)) .skip)) (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,32⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨104,-24⟩ ⟨-1,-1⟩ 3)) .skip))))
private theorem c_5 : checkTwoVarTree false (-1015808) (278528) (32768) (16384) (622592) (-884736) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX3 t_4 t_5
private theorem c_6 : checkTwoVarTree false (-1015808) (278528) (32768) (16384) (589824) (-884736) (65536) (32768) t_6 = true := combine_splitX3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨104,38⟩ ⟨0,0⟩ 7) (.leaf ⟨-1,0⟩ ⟨104,34⟩ ⟨0,0⟩ 6)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨112,26⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨108,28⟩ ⟨0,0⟩ 5))) (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5))))
private theorem c_7 : checkTwoVarTree false (-1015808) (311296) (32768) (16384) (557056) (-884736) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨104,38⟩ ⟨0,0⟩ 7)) (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_8 : checkTwoVarTree false (-1015808) (311296) (32768) (16384) (622592) (-884736) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX3 t_7 t_8
private theorem c_9 : checkTwoVarTree false (-1015808) (311296) (32768) (16384) (589824) (-884736) (65536) (32768) t_9 = true := combine_splitX3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitY2 t_6 t_9
private theorem c_10 : checkTwoVarTree false (-1015808) (294912) (32768) (32768) (589824) (-884736) (65536) (32768) t_10 = true := combine_splitY2 (by decide) c_6 c_9
private def t_11 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,1⟩ ⟨128,-16⟩ ⟨0,0⟩ 5) .skip) (.leaf ⟨6,-53⟩ ⟨0,0⟩ ⟨64,8⟩ 6)) .skip))) .skip)
private theorem c_11 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (557056) (-901120) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨19,-127⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨19,-127⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) .skip) (.splitX2 (.splitY2 (.leaf ⟨19,-127⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.splitX2 (.leaf ⟨-1,1⟩ ⟨106,-18⟩ ⟨-1,-1⟩ 2) (.leaf ⟨19,-127⟩ ⟨0,0⟩ ⟨128,0⟩ 7))) .skip))
private theorem c_12 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (540672) (-876544) (16384) (8192) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨26,-125⟩ ⟨0,0⟩ ⟨128,0⟩ 8) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-13,127⟩ 6)) .skip) (.splitX2 (.leaf ⟨32,-133⟩ ⟨0,0⟩ ⟨128,16⟩ 4) (.splitY2 .skip (.leaf ⟨40,-133⟩ ⟨0,0⟩ ⟨128,16⟩ 5))))
private theorem c_13 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (540672) (-860160) (16384) (8192) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY3 t_12 t_13
private theorem c_14 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (540672) (-868352) (16384) (16384) t_14 = true := combine_splitY3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := (.splitY3 (.splitY2 .skip (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-5,64⟩ 5)) (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,128⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,128⟩ 5)) .skip) (.splitX2 (.splitY2 (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨-1,16⟩ 7) (.splitX2 (.leaf ⟨-1,1⟩ ⟨112,-8⟩ ⟨-1,-1⟩ 3) (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨-1,16⟩ 6))) .skip)))
private theorem c_15 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (573440) (-868352) (16384) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX3 t_14 t_15
private theorem c_16 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (557056) (-868352) (32768) (16384) t_16 = true := combine_splitX3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitY3 t_11 t_16
private theorem c_17 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (557056) (-884736) (32768) (32768) t_17 = true := combine_splitY3 (by decide) c_11 c_16
private def t_18 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitY3 .skip (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨1,64⟩ 5)) .skip))
private theorem c_18 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (622592) (-884736) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX3 t_17 t_18
private theorem c_19 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (589824) (-884736) (65536) (32768) t_19 = true := combine_splitX3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitX2 t_10 t_19
private theorem c_20 : checkTwoVarTree false (-983040) (294912) (65536) (32768) (589824) (-884736) (65536) (32768) t_20 = true := combine_splitX2 (by decide) c_10 c_19
private def t_21 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))) (.splitX3 (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_21 : checkTwoVarTree false (-1015808) (360448) (32768) (32768) (589824) (-884736) (65536) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨108,12⟩ ⟨0,0⟩ 3) .skip) .skip) (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨114,6⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨100,14⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨110,8⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨126,-48⟩ ⟨0,0⟩ 5))))
private theorem c_22 : checkTwoVarTree false (-966656) (335872) (16384) (8192) (557056) (-884736) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,-14⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨96,32⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,14⟩ ⟨0,0⟩ 3) .skip)) (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨104,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨96,30⟩ ⟨0,0⟩ 3))))
private theorem c_23 : checkTwoVarTree false (-966656) (352256) (16384) (8192) (557056) (-884736) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY2 t_22 t_23
private theorem c_24 : checkTwoVarTree false (-966656) (344064) (16384) (16384) (557056) (-884736) (32768) (32768) t_24 = true := combine_splitY2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitY2 (.splitY3 .skip (.leaf ⟨36,-139⟩ ⟨0,0⟩ ⟨128,16⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨120,-40⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨120,-48⟩ ⟨0,0⟩ 3)) (.splitY3 .skip (.leaf ⟨28,-141⟩ ⟨0,0⟩ ⟨128,0⟩ 4)))) .skip))
private theorem c_25 : checkTwoVarTree false (-933888) (344064) (16384) (16384) (557056) (-884736) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX2 t_24 t_25
private theorem c_26 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (557056) (-884736) (32768) (32768) t_26 = true := combine_splitX2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,128⟩ 3) .skip)) (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,14⟩ ⟨0,0⟩ 3) .skip) .skip))) .skip)
private theorem c_27 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (622592) (-884736) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX3 t_26 t_27
private theorem c_28 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (589824) (-884736) (65536) (32768) t_28 = true := combine_splitX3 (by decide) c_26 c_27
private def t_29 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨112,14⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,0⟩ ⟨112,8⟩ ⟨0,0⟩ 6)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨114,10⟩ ⟨0,0⟩ 5))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6))
private theorem c_29 : checkTwoVarTree false (-966656) (376832) (16384) (16384) (557056) (-884736) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨98,-16⟩ ⟨-1,-1⟩ 3) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,1⟩ ⟨120,-42⟩ ⟨0,0⟩ 3)) (.splitY3 .skip (.leaf ⟨-1,1⟩ ⟨128,-36⟩ ⟨0,0⟩ 3)))) (.splitX2 (.leaf ⟨-1,1⟩ ⟨124,-42⟩ ⟨0,0⟩ 4) .skip))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨104,-16⟩ ⟨-1,-1⟩ 3) .skip) .skip) (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,12⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨126,-34⟩ ⟨0,0⟩ 7)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,36⟩ ⟨0,0⟩ 3) .skip))))
private theorem c_30 : checkTwoVarTree false (-933888) (376832) (16384) (16384) (557056) (-884736) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX2 t_29 t_30
private theorem c_31 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (557056) (-884736) (32768) (32768) t_31 = true := combine_splitX2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨112,12⟩ ⟨0,0⟩ 6)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) .skip)
private theorem c_32 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (622592) (-884736) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX3 t_31 t_32
private theorem c_33 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (589824) (-884736) (65536) (32768) t_33 = true := combine_splitX3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitY2 t_28 t_33
private theorem c_34 : checkTwoVarTree false (-950272) (360448) (32768) (32768) (589824) (-884736) (65536) (32768) t_34 = true := combine_splitY2 (by decide) c_28 c_33
private def t_35 : TwoVarTree := .splitX2 t_21 t_34
private theorem c_35 : checkTwoVarTree false (-983040) (360448) (65536) (32768) (589824) (-884736) (65536) (32768) t_35 = true := combine_splitX2 (by decide) c_21 c_34
private def t_36 : TwoVarTree := .splitY2 t_20 t_35
private theorem c_36 : checkTwoVarTree false (-983040) (327680) (65536) (65536) (589824) (-884736) (65536) (32768) t_36 = true := combine_splitY2 (by decide) c_20 c_35
private def t_37 : TwoVarTree := .skip
private theorem c_37 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (589824) (-884736) (65536) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX2 t_36 t_37
private theorem c_38 : checkTwoVarTree false (-917504) (327680) (131072) (65536) (589824) (-884736) (65536) (32768) t_38 = true := combine_splitX2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨104,24⟩ ⟨0,0⟩ 5)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))
private theorem c_39 : checkTwoVarTree false (-1015808) (278528) (32768) (16384) (557056) (-819200) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .skip
private theorem c_40 : checkTwoVarTree false (-1032192) (278528) (16384) (16384) (622592) (-819200) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨-1,1⟩ ⟨94,-8⟩ ⟨0,-1⟩ 7) (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,36⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨120,-40⟩ ⟨0,0⟩ 3))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨-1,0⟩ ⟨102,8⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨124,-32⟩ ⟨0,0⟩ 3))))
private theorem c_41 : checkTwoVarTree false (-999424) (270336) (16384) (8192) (622592) (-819200) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨108,26⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨102,-2⟩ ⟨0,-1⟩ 3)) (.leaf ⟨-1,0⟩ ⟨96,34⟩ ⟨0,0⟩ 7)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨100,28⟩ ⟨0,0⟩ 5)))
private theorem c_42 : checkTwoVarTree false (-999424) (286720) (16384) (8192) (622592) (-819200) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitY2 t_41 t_42
private theorem c_43 : checkTwoVarTree false (-999424) (278528) (16384) (16384) (622592) (-819200) (32768) (32768) t_43 = true := combine_splitY2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitX2 t_40 t_43
private theorem c_44 : checkTwoVarTree false (-1015808) (278528) (32768) (16384) (622592) (-819200) (32768) (32768) t_44 = true := combine_splitX2 (by decide) c_40 c_43
private def t_45 : TwoVarTree := .splitX3 t_39 t_44
private theorem c_45 : checkTwoVarTree false (-1015808) (278528) (32768) (16384) (589824) (-819200) (65536) (32768) t_45 = true := combine_splitX3 (by decide) c_39 c_44
private def t_46 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨-1,0⟩ ⟨108,32⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_46 : checkTwoVarTree false (-1015808) (311296) (32768) (16384) (589824) (-819200) (65536) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY2 t_45 t_46
private theorem c_47 : checkTwoVarTree false (-1015808) (294912) (32768) (32768) (589824) (-819200) (65536) (32768) t_47 = true := combine_splitY2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨102,-20⟩ ⟨-1,-1⟩ 2) (.leaf ⟨-1,1⟩ ⟨112,-44⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨120,-28⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨124,4⟩ ⟨0,0⟩ ⟨1,128⟩ 5) (.leaf ⟨-1,1⟩ ⟨112,-30⟩ ⟨0,0⟩ 5)))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨52,-4⟩ ⟨0,0⟩ ⟨13,34⟩ 4)))
private theorem c_48 : checkTwoVarTree false (-966656) (270336) (16384) (8192) (557056) (-819200) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨-1,1⟩ ⟨104,-16⟩ ⟨-1,-1⟩ 5) (.splitX2 (.leaf ⟨-1,1⟩ ⟨128,-24⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,1⟩ ⟨108,-28⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,1⟩ ⟨112,-30⟩ ⟨0,0⟩ 4)))) (.leaf ⟨-1,0⟩ ⟨104,24⟩ ⟨0,0⟩ 7))
private theorem c_49 : checkTwoVarTree false (-966656) (286720) (16384) (8192) (557056) (-819200) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY2 t_48 t_49
private theorem c_50 : checkTwoVarTree false (-966656) (278528) (16384) (16384) (557056) (-819200) (32768) (32768) t_50 = true := combine_splitY2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨17,-131⟩ ⟨0,0⟩ ⟨112,-8⟩ 3) (.leaf ⟨50,-6⟩ ⟨0,0⟩ ⟨11,35⟩ 2)) (.splitY3 .skip (.leaf ⟨12,-65⟩ ⟨0,0⟩ ⟨56,1⟩ 3))) (.splitY2 (.splitX3 (.leaf ⟨140,0⟩ ⟨0,0⟩ ⟨24,75⟩ 3) (.leaf ⟨104,-16⟩ ⟨0,0⟩ ⟨27,69⟩ 4)) (.splitX3 (.leaf ⟨142,0⟩ ⟨0,0⟩ ⟨24,75⟩ 3) (.leaf ⟨110,-6⟩ ⟨0,0⟩ ⟨27,69⟩ 4))))
private theorem c_51 : checkTwoVarTree false (-933888) (278528) (16384) (16384) (557056) (-819200) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX2 t_50 t_51
private theorem c_52 : checkTwoVarTree false (-950272) (278528) (32768) (16384) (557056) (-819200) (32768) (32768) t_52 = true := combine_splitX2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨5,128⟩ 4) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨7,128⟩ 6) .skip)) .skip) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨9,100⟩ 7) (.splitX2 (.leaf ⟨-1,1⟩ ⟨112,-16⟩ ⟨0,-1⟩ 3) (.leaf ⟨-1,1⟩ ⟨114,12⟩ ⟨0,0⟩ 5))) (.splitY3 .skip (.leaf ⟨136,20⟩ ⟨0,0⟩ ⟨13,107⟩ 3))) (.splitY3 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨18,127⟩ 4) .skip) (.leaf ⟨44,-127⟩ ⟨0,0⟩ ⟨128,16⟩ 5))))
private theorem c_53 : checkTwoVarTree false (-950272) (278528) (32768) (16384) (622592) (-819200) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitX3 t_52 t_53
private theorem c_54 : checkTwoVarTree false (-950272) (278528) (32768) (16384) (589824) (-819200) (65536) (32768) t_54 = true := combine_splitX3 (by decide) c_52 c_53
private def t_55 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨104,34⟩ ⟨0,0⟩ 6) (.splitX2 (.leaf ⟨-1,1⟩ ⟨112,-8⟩ ⟨-1,-1⟩ 2) (.leaf ⟨-1,1⟩ ⟨120,-32⟩ ⟨0,0⟩ 5))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨-1,0⟩ ⟨110,34⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨108,-22⟩ ⟨-1,-1⟩ 3))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_55 : checkTwoVarTree false (-966656) (311296) (16384) (16384) (557056) (-819200) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨21,67⟩ 2) (.splitY3 .skip (.leaf ⟨124,26⟩ ⟨0,0⟩ ⟨-2,103⟩ 3))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨14,45⟩ 1) (.leaf ⟨112,-4⟩ ⟨0,0⟩ ⟨26,69⟩ 4)))
private theorem c_56 : checkTwoVarTree false (-933888) (303104) (16384) (8192) (557056) (-819200) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨21,67⟩ 2) (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨-1,1⟩ ⟨120,-52⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,1⟩ ⟨116,-48⟩ ⟨0,0⟩ 5)) .skip)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.leaf ⟨112,-12⟩ ⟨0,0⟩ ⟨26,69⟩ 4)))
private theorem c_57 : checkTwoVarTree false (-933888) (319488) (16384) (8192) (557056) (-819200) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY2 t_56 t_57
private theorem c_58 : checkTwoVarTree false (-933888) (311296) (16384) (16384) (557056) (-819200) (32768) (32768) t_58 = true := combine_splitY2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitX2 t_55 t_58
private theorem c_59 : checkTwoVarTree false (-950272) (311296) (32768) (16384) (557056) (-819200) (32768) (32768) t_59 = true := combine_splitX2 (by decide) c_55 c_58
private def t_60 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨86,28⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,1⟩ ⟨112,14⟩ ⟨0,0⟩ 5)) (.splitY3 .skip (.leaf ⟨-1,1⟩ ⟨120,-8⟩ ⟨0,0⟩ 4)))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨14,127⟩ 3))
private theorem c_60 : checkTwoVarTree false (-966656) (303104) (16384) (8192) (622592) (-835584) (32768) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,32⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨88,30⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨88,20⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,1⟩ ⟨108,-22⟩ ⟨0,0⟩ 7) (.leaf ⟨-1,1⟩ ⟨112,-32⟩ ⟨0,0⟩ 4))))
private theorem c_61 : checkTwoVarTree false (-966656) (303104) (16384) (8192) (622592) (-802816) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitY3 t_60 t_61
private theorem c_62 : checkTwoVarTree false (-966656) (303104) (16384) (8192) (622592) (-819200) (32768) (32768) t_62 = true := combine_splitY3 (by decide) c_60 c_61
private def t_63 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨140,-44⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,1⟩ ⟨122,-10⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,1⟩ ⟨120,-48⟩ ⟨0,0⟩ 3))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,127⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨104,16⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨100,28⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨122,-40⟩ ⟨0,0⟩ 7))))
private theorem c_63 : checkTwoVarTree false (-966656) (319488) (16384) (8192) (622592) (-819200) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitY2 t_62 t_63
private theorem c_64 : checkTwoVarTree false (-966656) (311296) (16384) (16384) (622592) (-819200) (32768) (32768) t_64 = true := combine_splitY2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨110,-12⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨78,28⟩ ⟨0,0⟩ 4)) (.splitY3 .skip (.leaf ⟨144,24⟩ ⟨0,0⟩ ⟨13,108⟩ 2))) (.splitX2 (.leaf ⟨-1,1⟩ ⟨116,-54⟩ ⟨0,0⟩ 5) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,1⟩ ⟨108,-52⟩ ⟨0,0⟩ 3)) (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨86,-6⟩ ⟨0,0⟩ 3))))) (.splitY3 .skip (.leaf ⟨25,-139⟩ ⟨0,0⟩ ⟨128,4⟩ 4))))
private theorem c_65 : checkTwoVarTree false (-933888) (311296) (16384) (16384) (622592) (-819200) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitX2 t_64 t_65
private theorem c_66 : checkTwoVarTree false (-950272) (311296) (32768) (16384) (622592) (-819200) (32768) (32768) t_66 = true := combine_splitX2 (by decide) c_64 c_65
private def t_67 : TwoVarTree := .splitX3 t_59 t_66
private theorem c_67 : checkTwoVarTree false (-950272) (311296) (32768) (16384) (589824) (-819200) (65536) (32768) t_67 = true := combine_splitX3 (by decide) c_59 c_66
private def t_68 : TwoVarTree := .splitY2 t_54 t_67
private theorem c_68 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (589824) (-819200) (65536) (32768) t_68 = true := combine_splitY2 (by decide) c_54 c_67
private def t_69 : TwoVarTree := .splitX2 t_47 t_68
private theorem c_69 : checkTwoVarTree false (-983040) (294912) (65536) (32768) (589824) (-819200) (65536) (32768) t_69 = true := combine_splitX2 (by decide) c_47 c_68
private def t_70 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))) (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip)) (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_70 : checkTwoVarTree false (-1015808) (360448) (32768) (32768) (589824) (-819200) (65536) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨104,8⟩ ⟨0,0⟩ 3))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_71 : checkTwoVarTree false (-966656) (344064) (16384) (16384) (557056) (-819200) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨21,67⟩ 3) (.splitX2 (.leaf ⟨-1,1⟩ ⟨118,-48⟩ ⟨0,0⟩ 5) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,1⟩ ⟨108,-52⟩ ⟨0,0⟩ 4)) (.splitY3 .skip (.leaf ⟨-1,1⟩ ⟨112,-48⟩ ⟨0,0⟩ 3))))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨118,0⟩ ⟨0,0⟩ ⟨26,69⟩ 4)))
private theorem c_72 : checkTwoVarTree false (-933888) (335872) (16384) (8192) (557056) (-819200) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨21,67⟩ 3) (.splitX2 (.leaf ⟨-1,1⟩ ⟨124,-50⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,1⟩ ⟨108,-40⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,1⟩ ⟨112,-40⟩ ⟨0,0⟩ 4)))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 7)))
private theorem c_73 : checkTwoVarTree false (-933888) (352256) (16384) (8192) (557056) (-819200) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitY2 t_72 t_73
private theorem c_74 : checkTwoVarTree false (-933888) (344064) (16384) (16384) (557056) (-819200) (32768) (32768) t_74 = true := combine_splitY2 (by decide) c_72 c_73
private def t_75 : TwoVarTree := .splitX2 t_71 t_74
private theorem c_75 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (557056) (-819200) (32768) (32768) t_75 = true := combine_splitX2 (by decide) c_71 c_74
private def t_76 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨110,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨124,-52⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,127⟩ 3)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨-1,0⟩ ⟨110,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨124,-48⟩ ⟨0,0⟩ 3))))
private theorem c_76 : checkTwoVarTree false (-966656) (335872) (16384) (8192) (622592) (-819200) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨112,-32⟩ ⟨-1,-1⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨132,-12⟩ ⟨0,0⟩ 3))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨134,-42⟩ ⟨0,0⟩ 3))))
private theorem c_77 : checkTwoVarTree false (-966656) (352256) (16384) (8192) (622592) (-819200) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY2 t_76 t_77
private theorem c_78 : checkTwoVarTree false (-966656) (344064) (16384) (16384) (622592) (-819200) (32768) (32768) t_78 = true := combine_splitY2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨-1,1⟩ ⟨112,-54⟩ ⟨0,0⟩ 3)) .skip)) .skip) (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨120,-56⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,1⟩ ⟨104,-48⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨104,-56⟩ ⟨0,0⟩ 4))) (.splitY3 .skip (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨17,96⟩ 3))))
private theorem c_79 : checkTwoVarTree false (-933888) (335872) (16384) (8192) (622592) (-819200) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨112,-54⟩ ⟨0,0⟩ 8) .skip) .skip) (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨128,-60⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨112,-50⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨116,-8⟩ ⟨0,0⟩ 5) .skip)))
private theorem c_80 : checkTwoVarTree false (-933888) (352256) (16384) (8192) (622592) (-819200) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitY2 t_79 t_80
private theorem c_81 : checkTwoVarTree false (-933888) (344064) (16384) (16384) (622592) (-819200) (32768) (32768) t_81 = true := combine_splitY2 (by decide) c_79 c_80
private def t_82 : TwoVarTree := .splitX2 t_78 t_81
private theorem c_82 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (622592) (-819200) (32768) (32768) t_82 = true := combine_splitX2 (by decide) c_78 c_81
private def t_83 : TwoVarTree := .splitX3 t_75 t_82
private theorem c_83 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (589824) (-819200) (65536) (32768) t_83 = true := combine_splitX3 (by decide) c_75 c_82
private def t_84 : TwoVarTree := (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_84 : checkTwoVarTree false (-966656) (376832) (16384) (16384) (557056) (-819200) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨110,10⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨-1,0⟩ ⟨102,8⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨120,-38⟩ ⟨0,0⟩ 4))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,30⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨112,-28⟩ ⟨-1,-1⟩ 3))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_85 : checkTwoVarTree false (-933888) (376832) (16384) (16384) (557056) (-819200) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX2 t_84 t_85
private theorem c_86 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (557056) (-819200) (32768) (32768) t_86 = true := combine_splitX2 (by decide) c_84 c_85
private def t_87 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_87 : checkTwoVarTree false (-966656) (376832) (16384) (16384) (622592) (-819200) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨124,-42⟩ ⟨0,0⟩ 3) .skip) .skip) (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨108,12⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨126,-42⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨124,-42⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,1⟩ ⟨116,-36⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,1⟩ ⟨104,-20⟩ ⟨-1,-1⟩ 3)))))
private theorem c_88 : checkTwoVarTree false (-933888) (368640) (16384) (8192) (622592) (-819200) (32768) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,40⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨104,-24⟩ ⟨-1,-1⟩ 4)) .skip) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.splitX2 (.leaf ⟨-1,0⟩ ⟨102,14⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,0⟩ ⟨78,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨78,-16⟩ ⟨0,0⟩ 3)))))
private theorem c_89 : checkTwoVarTree false (-933888) (385024) (16384) (8192) (622592) (-819200) (32768) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitY2 t_88 t_89
private theorem c_90 : checkTwoVarTree false (-933888) (376832) (16384) (16384) (622592) (-819200) (32768) (32768) t_90 = true := combine_splitY2 (by decide) c_88 c_89
private def t_91 : TwoVarTree := .splitX2 t_87 t_90
private theorem c_91 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (622592) (-819200) (32768) (32768) t_91 = true := combine_splitX2 (by decide) c_87 c_90
private def t_92 : TwoVarTree := .splitX3 t_86 t_91
private theorem c_92 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (589824) (-819200) (65536) (32768) t_92 = true := combine_splitX3 (by decide) c_86 c_91
private def t_93 : TwoVarTree := .splitY2 t_83 t_92
private theorem c_93 : checkTwoVarTree false (-950272) (360448) (32768) (32768) (589824) (-819200) (65536) (32768) t_93 = true := combine_splitY2 (by decide) c_83 c_92
private def t_94 : TwoVarTree := .splitX2 t_70 t_93
private theorem c_94 : checkTwoVarTree false (-983040) (360448) (65536) (32768) (589824) (-819200) (65536) (32768) t_94 = true := combine_splitX2 (by decide) c_70 c_93
private def t_95 : TwoVarTree := .splitY2 t_69 t_94
private theorem c_95 : checkTwoVarTree false (-983040) (327680) (65536) (65536) (589824) (-819200) (65536) (32768) t_95 = true := combine_splitY2 (by decide) c_69 c_94
private def t_96 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.splitY3 .skip (.leaf ⟨110,-6⟩ ⟨0,0⟩ ⟨22,71⟩ 3)) .skip) (.splitX3 (.leaf ⟨44,9⟩ ⟨0,0⟩ ⟨2,24⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨27,69⟩ 4))) .skip) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨21,68⟩ 4) (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨72,16⟩ ⟨0,0⟩ ⟨1,53⟩ 2)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨100,-8⟩ ⟨-1,-1⟩ 6) .skip)) .skip))) (.splitX3 (.leaf ⟨100,0⟩ ⟨0,0⟩ ⟨15,46⟩ 3) (.leaf ⟨124,-12⟩ ⟨0,0⟩ ⟨27,70⟩ 6))) .skip))
private theorem c_96 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (557056) (-819200) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitY3 .skip (.splitY2 .skip (.splitX2 (.splitX3 (.splitY2 (.splitX2 (.splitY3 .skip (.leaf ⟨104,20⟩ ⟨0,0⟩ ⟨9,71⟩ 2)) .skip) (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨-1,1⟩ ⟨118,-38⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,1⟩ ⟨104,-20⟩ ⟨-1,-1⟩ 3)) .skip) (.splitX2 (.leaf ⟨-1,0⟩ ⟨80,-12⟩ ⟨0,0⟩ 3) (.splitY3 .skip (.leaf ⟨136,-8⟩ ⟨0,0⟩ ⟨30,83⟩ 2)))) .skip)) .skip) .skip)))
private theorem c_97 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (622592) (-819200) (32768) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitX3 t_96 t_97
private theorem c_98 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (589824) (-819200) (65536) (32768) t_98 = true := combine_splitX3 (by decide) c_96 c_97
private def t_99 : TwoVarTree := .splitX2 t_95 t_98
private theorem c_99 : checkTwoVarTree false (-917504) (327680) (131072) (65536) (589824) (-819200) (65536) (32768) t_99 = true := combine_splitX2 (by decide) c_95 c_98
private def t_100 : TwoVarTree := .splitY3 t_38 t_99
private theorem c_100 : checkTwoVarTree false (-917504) (327680) (131072) (65536) (589824) (-851968) (65536) (65536) t_100 = true := combine_splitY3 (by decide) c_38 c_99

def s2_tree_35 : TwoVarTree := t_100
theorem s2_cert_35 : checkTwoVarTree false (-917504) (327680) (131072) (65536) (589824) (-851968) (65536) (65536) s2_tree_35 = true := c_100

end DualSmale
