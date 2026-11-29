import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (65536) (819200) (65536) (32768) (-589824) (589824) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨128,0⟩ ⟨-6,-13⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨-5,-13⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_1 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-589824) (589824) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_2 : checkTwoVarTree true (98304) (868352) (32768) (16384) (-589824) (589824) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_3 : checkTwoVarTree true (98304) (901120) (32768) (16384) (-589824) (557056) (65536) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.leaf ⟨128,0⟩ ⟨-4,-13⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨0,1⟩ ⟨200,-50⟩ ⟨-1,-2⟩ 4) (.splitX3 (.leaf ⟨-1,7⟩ ⟨210,50⟩ ⟨3,-4⟩ 5) (.leaf ⟨0,0⟩ ⟨144,16⟩ ⟨1,-3⟩ 3))))
private theorem c_4 : checkTwoVarTree true (81920) (901120) (16384) (16384) (-622592) (622592) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨218,16⟩ ⟨1,-4⟩ 7) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨32,0⟩ ⟨-2,-7⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.leaf ⟨0,4⟩ ⟨142,0⟩ ⟨1,-3⟩ 4)) (.leaf ⟨0,3⟩ ⟨156,30⟩ ⟨1,-4⟩ 3)) (.leaf ⟨0,1⟩ ⟨218,4⟩ ⟨1,-5⟩ 4))) (.splitY3 (.leaf ⟨0,1⟩ ⟨80,-16⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,3⟩ ⟨218,-24⟩ ⟨1,-5⟩ 3)))
private theorem c_5 : checkTwoVarTree true (114688) (901120) (16384) (16384) (-622592) (622592) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (98304) (901120) (32768) (16384) (-622592) (622592) (32768) (32768) t_6 = true := combine_splitX2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨-9,-31⟩ ⟨0,0⟩ 3)
private theorem c_7 : checkTwoVarTree true (98304) (901120) (32768) (16384) (-557056) (622592) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (98304) (901120) (32768) (16384) (-589824) (622592) (65536) (32768) t_8 = true := combine_splitX3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitY3 t_3 t_8
private theorem c_9 : checkTwoVarTree true (98304) (901120) (32768) (16384) (-589824) (589824) (65536) (65536) t_9 = true := combine_splitY3 (by decide) c_3 c_8
private def t_10 : TwoVarTree := .splitY2 t_2 t_9
private theorem c_10 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-589824) (589824) (65536) (65536) t_10 = true := combine_splitY2 (by decide) c_2 c_9
private def t_11 : TwoVarTree := .splitX2 t_1 t_10
private theorem c_11 : checkTwoVarTree true (65536) (884736) (65536) (32768) (-589824) (589824) (65536) (65536) t_11 = true := combine_splitX2 (by decide) c_1 c_10
private def t_12 : TwoVarTree := .splitY2 t_0 t_11
private theorem c_12 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-589824) (589824) (65536) (65536) t_12 = true := combine_splitY2 (by decide) c_0 c_11
private def t_13 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))))
private theorem c_13 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-589824) (589824) (65536) (65536) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨-6,-29⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨128,0⟩ ⟨-9,-54⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨17,62⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨64,0⟩ ⟨-4,-25⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,9⟩ ⟨140,0⟩ ⟨1,-2⟩ 2))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_14 : checkTwoVarTree true (163840) (868352) (32768) (16384) (-589824) (589824) (65536) (65536) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨-6,-27⟩ ⟨0,0⟩ 7) (.splitY2 (.leaf ⟨128,0⟩ ⟨-9,-49⟩ ⟨0,0⟩ 6) (.leaf ⟨1,4⟩ ⟨218,-16⟩ ⟨1,-3⟩ 3))) (.leaf ⟨128,0⟩ ⟨-10,-55⟩ ⟨0,0⟩ 3)))
private theorem c_15 : checkTwoVarTree true (163840) (901120) (32768) (16384) (-589824) (589824) (65536) (65536) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-589824) (589824) (65536) (65536) t_16 = true := combine_splitY2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_17 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-589824) (557056) (65536) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨3,15⟩ ⟨218,-32⟩ ⟨1,-4⟩ 2) (.leaf ⟨-2,69⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨-2,43⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨2,6⟩ ⟨208,4⟩ ⟨2,-3⟩ 3) (.leaf ⟨3,9⟩ ⟨214,-56⟩ ⟨0,-3⟩ 2)))) (.splitY2 (.leaf ⟨16,0⟩ ⟨-1,-16⟩ ⟨0,0⟩ 7) (.leaf ⟨4,51⟩ ⟨136,-8⟩ ⟨0,0⟩ 4)))
private theorem c_18 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-622592) (622592) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.leaf ⟨64,0⟩ ⟨-5,-64⟩ ⟨0,0⟩ 3)
private theorem c_19 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-557056) (622592) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX3 t_18 t_19
private theorem c_20 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-589824) (622592) (65536) (32768) t_20 = true := combine_splitX3 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitY3 t_17 t_20
private theorem c_21 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-589824) (589824) (65536) (65536) t_21 = true := combine_splitY3 (by decide) c_17 c_20
private def t_22 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨-13,-127⟩ ⟨0,0⟩ 6) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,4⟩ ⟨162,0⟩ ⟨1,-2⟩ 6) (.leaf ⟨-1,4⟩ ⟨126,-8⟩ ⟨0,-1⟩ 4)) (.leaf ⟨64,0⟩ ⟨-5,-64⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨-12,-127⟩ ⟨0,0⟩ 2)))
private theorem c_22 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-589824) (589824) (65536) (65536) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-589824) (589824) (65536) (65536) t_23 = true := combine_splitY2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitX2 t_16 t_23
private theorem c_24 : checkTwoVarTree true (196608) (884736) (65536) (32768) (-589824) (589824) (65536) (65536) t_24 = true := combine_splitX2 (by decide) c_16 c_23
private def t_25 : TwoVarTree := .splitY2 t_13 t_24
private theorem c_25 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-589824) (589824) (65536) (65536) t_25 = true := combine_splitY2 (by decide) c_13 c_24
private def t_26 : TwoVarTree := .splitX2 t_12 t_25
private theorem c_26 : checkTwoVarTree true (131072) (851968) (131072) (65536) (-589824) (589824) (65536) (65536) t_26 = true := combine_splitX2 (by decide) c_12 c_25
private def t_27 : TwoVarTree := (.splitY3 (.leaf ⟨128,4⟩ ⟨-3,-15⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨144,0⟩ ⟨0,-3⟩ 6) (.leaf ⟨0,0⟩ ⟨62,-4⟩ ⟨0,-1⟩ 3)) (.splitY2 (.leaf ⟨5,11⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨208,-16⟩ ⟨0,-3⟩ 3))) (.leaf ⟨64,0⟩ ⟨-3,-7⟩ ⟨0,0⟩ 1)))
private theorem c_27 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-589824) (589824) (65536) (65536) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY3 (.leaf ⟨1,8⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨-1,2⟩ ⟨200,-20⟩ ⟨0,0⟩ 7) (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨1,-3⟩ 2)) (.leaf ⟨1,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_28 : checkTwoVarTree true (32768) (966656) (32768) (16384) (-589824) (589824) (65536) (65536) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitY2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-589824) (589824) (65536) (65536) t_29 = true := combine_splitY2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,13⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,9⟩ ⟨176,-44⟩ ⟨0,0⟩ 3)) .skip) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨5,11⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨100,0⟩ ⟨0,-1⟩ 3)) (.splitY2 (.leaf ⟨0,1⟩ ⟨94,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨96,-16⟩ ⟨0,-1⟩ 3))) (.leaf ⟨128,0⟩ ⟨-9,-29⟩ ⟨0,0⟩ 1)))
private theorem c_30 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-589824) (589824) (65536) (65536) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨-9,-28⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨212,-12⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨216,-16⟩ ⟨1,-3⟩ 2)) (.leaf ⟨128,0⟩ ⟨-9,-28⟩ ⟨0,0⟩ 1)))
private theorem c_31 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-589824) (589824) (65536) (65536) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-589824) (589824) (65536) (65536) t_32 = true := combine_splitY2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitX2 t_29 t_32
private theorem c_33 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-589824) (589824) (65536) (65536) t_33 = true := combine_splitX2 (by decide) c_29 c_32
private def t_34 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨-1,9⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_34 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (-589824) (589824) (65536) (65536) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨-3,12⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨1,14⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-3,12⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,14⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_35 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (-589824) (589824) (65536) (65536) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX2 t_34 t_35
private theorem c_36 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-589824) (589824) (65536) (65536) t_36 = true := combine_splitX2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .splitY2 t_33 t_36
private theorem c_37 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-589824) (589824) (65536) (65536) t_37 = true := combine_splitY2 (by decide) c_33 c_36
private def t_38 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,3⟩ ⟨76,-12⟩ ⟨0,0⟩ 5) .skip) (.splitX3 (.splitX2 (.leaf ⟨0,3⟩ ⟨32,0⟩ ⟨0,0⟩ 6) (.leaf ⟨0,0⟩ ⟨112,-32⟩ ⟨0,-1⟩ 5)) (.leaf ⟨1,5⟩ ⟨184,-62⟩ ⟨0,0⟩ 5))) (.splitY3 (.leaf ⟨1,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨120,-72⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨136,-76⟩ ⟨0,-1⟩ 2)) (.leaf ⟨1,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))
private theorem c_38 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-589824) (589824) (65536) (65536) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,13⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨208,-84⟩ ⟨-1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨208,-84⟩ ⟨-1,-1⟩ 3)) (.leaf ⟨-2,15⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨-2,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,1⟩ ⟨200,-84⟩ ⟨0,0⟩ 4) (.leaf ⟨-3,7⟩ ⟨64,0⟩ ⟨0,0⟩ 3))))
private theorem c_39 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-589824) (589824) (65536) (65536) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-589824) (589824) (65536) (65536) t_40 = true := combine_splitX2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,15⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_41 : checkTwoVarTree true (163840) (1015808) (32768) (32768) (-589824) (589824) (65536) (65536) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨-18,-127⟩ ⟨0,0⟩ 4)))
private theorem c_42 : checkTwoVarTree true (229376) (1015808) (32768) (32768) (-589824) (589824) (65536) (65536) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX2 t_41 t_42
private theorem c_43 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-589824) (589824) (65536) (65536) t_43 = true := combine_splitX2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitY2 t_40 t_43
private theorem c_44 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-589824) (589824) (65536) (65536) t_44 = true := combine_splitY2 (by decide) c_40 c_43
private def t_45 : TwoVarTree := .splitX2 t_37 t_44
private theorem c_45 : checkTwoVarTree true (131072) (983040) (131072) (65536) (-589824) (589824) (65536) (65536) t_45 = true := combine_splitX2 (by decide) c_37 c_44
private def t_46 : TwoVarTree := .splitY2 t_26 t_45
private theorem c_46 : checkTwoVarTree true (131072) (917504) (131072) (131072) (-589824) (589824) (65536) (65536) t_46 = true := combine_splitY2 (by decide) c_26 c_45

def s3_tree_245 : TwoVarTree := t_46
theorem s3_cert_245 : checkTwoVarTree true (131072) (917504) (131072) (131072) (-589824) (589824) (65536) (65536) s3_tree_245 = true := c_46

end DualSmale
