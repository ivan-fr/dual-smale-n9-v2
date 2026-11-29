import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨129,152⟩ ⟨80,-8⟩ 7) (.leaf ⟨0,0⟩ ⟨70,-6⟩ ⟨13,-18⟩ 4))) (.splitX3 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨123,165⟩ ⟨80,0⟩ 4) (.leaf ⟨0,0⟩ ⟨144,-12⟩ ⟨28,-35⟩ 3)))) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨5,8⟩ ⟨4,0⟩ 4) (.splitY3 (.leaf ⟨0,0⟩ ⟨84,0⟩ ⟨22,-33⟩ 5) .skip)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨79,93⟩ ⟨48,0⟩ 3) .skip)))))
private theorem c_0 : checkTwoVarTree true (-622592) (802816) (32768) (16384) (-1015808) (294912) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨104,0⟩ ⟨18,-19⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨33,-32⟩ 8)) (.splitY3 (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨124,10⟩ ⟨29,-33⟩ 3) (.leaf ⟨0,0⟩ ⟨93,163⟩ ⟨80,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨140,0⟩ ⟨27,-35⟩ 4))) (.splitX3 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨112,10⟩ ⟨29,-31⟩ 4) (.leaf ⟨1,0⟩ ⟨210,0⟩ ⟨36,-33⟩ 4)))))
private theorem c_1 : checkTwoVarTree true (-622592) (835584) (32768) (16384) (-1015808) (294912) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (-622592) (819200) (32768) (32768) (-1015808) (294912) (32768) (32768) t_2 = true := combine_splitY2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨60,0⟩ ⟨10,-9⟩ 3) (.leaf ⟨0,0⟩ ⟨56,-4⟩ ⟨5,-5⟩ 2)) (.splitX3 (.leaf ⟨0,0⟩ ⟨110,-14⟩ ⟨17,-19⟩ 3) (.leaf ⟨0,0⟩ ⟨152,-4⟩ ⟨13,-9⟩ 2))) (.splitY3 (.leaf ⟨0,0⟩ ⟨80,4⟩ ⟨10,-9⟩ 3) (.leaf ⟨0,0⟩ ⟨76,8⟩ ⟨10,-9⟩ 3)))
private theorem c_3 : checkTwoVarTree true (-638976) (802816) (16384) (16384) (-950272) (294912) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨144,18⟩ ⟨32,-31⟩ 3) (.leaf ⟨0,0⟩ ⟨24,-3⟩ ⟨4,-8⟩ 4)) (.leaf ⟨0,0⟩ ⟨92,0⟩ ⟨17,-19⟩ 5)) (.leaf ⟨0,0⟩ ⟨76,0⟩ ⟨9,-10⟩ 3))
private theorem c_4 : checkTwoVarTree true (-606208) (802816) (16384) (16384) (-950272) (278528) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨140,-14⟩ ⟨26,-35⟩ 3) (.leaf ⟨0,0⟩ ⟨112,-12⟩ ⟨23,-34⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨16,0⟩ ⟨3,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨138,4⟩ ⟨31,-31⟩ 3))) (.leaf ⟨0,0⟩ ⟨140,8⟩ ⟨19,-19⟩ 3))
private theorem c_5 : checkTwoVarTree true (-606208) (802816) (16384) (16384) (-950272) (311296) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-606208) (802816) (16384) (16384) (-950272) (294912) (32768) (32768) t_6 = true := combine_splitY3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitX2 t_3 t_6
private theorem c_7 : checkTwoVarTree true (-622592) (802816) (32768) (16384) (-950272) (294912) (32768) (32768) t_7 = true := combine_splitX2 (by decide) c_3 c_6
private def t_8 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨5,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨5,-5⟩ 3)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨218,-6⟩ ⟨24,-24⟩ 4) (.leaf ⟨0,0⟩ ⟨56,0⟩ ⟨5,-5⟩ 2)) (.splitX3 (.leaf ⟨0,0⟩ ⟨98,10⟩ ⟨17,-19⟩ 3) (.leaf ⟨0,0⟩ ⟨116,0⟩ ⟨11,-9⟩ 2))) (.splitY3 (.leaf ⟨0,0⟩ ⟨94,-16⟩ ⟨8,-11⟩ 3) (.leaf ⟨0,0⟩ ⟨86,0⟩ ⟨9,-10⟩ 4))))
private theorem c_8 : checkTwoVarTree true (-622592) (835584) (32768) (16384) (-950272) (294912) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (-622592) (819200) (32768) (32768) (-950272) (294912) (32768) (32768) t_9 = true := combine_splitY2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitX3 t_2 t_9
private theorem c_10 : checkTwoVarTree true (-622592) (819200) (32768) (32768) (-983040) (294912) (65536) (32768) t_10 = true := combine_splitX3 (by decide) c_2 c_9
private def t_11 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨63,73⟩ ⟨32,0⟩ 5)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨146,0⟩ ⟨33,-30⟩ 3))) .skip) (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨160,4⟩ ⟨35,-31⟩ 4) (.leaf ⟨0,0⟩ ⟨23,-2⟩ ⟨5,-4⟩ 4)) (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,2⟩ ⟨31,-31⟩ 7)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨149,150⟩ ⟨72,0⟩ 4)))))
private theorem c_11 : checkTwoVarTree true (-622592) (819200) (32768) (32768) (-1015808) (360448) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨52,2⟩ ⟨9,-9⟩ 3) (.leaf ⟨0,0⟩ ⟨176,-16⟩ ⟨11,-8⟩ 2)) (.leaf ⟨0,0⟩ ⟨40,-4⟩ ⟨5,-4⟩ 7)) (.splitY3 (.leaf ⟨0,0⟩ ⟨40,0⟩ ⟨5,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨92,0⟩ ⟨11,-8⟩ 3)))
private theorem c_12 : checkTwoVarTree true (-638976) (802816) (16384) (16384) (-950272) (360448) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨62,-19⟩ ⟨8,-20⟩ 3) (.leaf ⟨0,0⟩ ⟨49,65⟩ ⟨32,0⟩ 6)) (.splitX2 (.leaf ⟨0,0⟩ ⟨92,10⟩ ⟨19,-19⟩ 2) (.leaf ⟨0,0⟩ ⟨148,2⟩ ⟨32,-37⟩ 3))) (.leaf ⟨0,0⟩ ⟨70,6⟩ ⟨10,-9⟩ 4)) (.splitX3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨60,-1⟩ ⟨12,-12⟩ 4)) (.leaf ⟨0,0⟩ ⟨144,8⟩ ⟨21,-16⟩ 5)))
private theorem c_13 : checkTwoVarTree true (-606208) (802816) (16384) (16384) (-950272) (360448) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (-622592) (802816) (32768) (16384) (-950272) (360448) (32768) (32768) t_14 = true := combine_splitX2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨100,-4⟩ ⟨10,-9⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-32⟩ ⟨10,-9⟩ 2)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨54,0⟩ ⟨9,-11⟩ 3) (.leaf ⟨0,0⟩ ⟨108,0⟩ ⟨10,-9⟩ 2)) (.splitX3 (.leaf ⟨0,0⟩ ⟨104,2⟩ ⟨19,-17⟩ 3) (.leaf ⟨0,0⟩ ⟨104,-8⟩ ⟨10,-9⟩ 2))) (.splitY3 (.leaf ⟨0,0⟩ ⟨76,4⟩ ⟨9,-9⟩ 4) (.leaf ⟨0,0⟩ ⟨26,0⟩ ⟨3,-3⟩ 4))))
private theorem c_15 : checkTwoVarTree true (-622592) (835584) (32768) (16384) (-950272) (360448) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (-622592) (819200) (32768) (32768) (-950272) (360448) (32768) (32768) t_16 = true := combine_splitY2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitX3 t_11 t_16
private theorem c_17 : checkTwoVarTree true (-622592) (819200) (32768) (32768) (-983040) (360448) (65536) (32768) t_17 = true := combine_splitX3 (by decide) c_11 c_16
private def t_18 : TwoVarTree := .splitY3 t_10 t_17
private theorem c_18 : checkTwoVarTree true (-622592) (819200) (32768) (32768) (-983040) (327680) (65536) (65536) t_18 = true := combine_splitY3 (by decide) c_10 c_17
private def t_19 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨20,37⟩ ⟨20,1⟩ 5) (.leaf ⟨0,0⟩ ⟨85,143⟩ ⟨80,0⟩ 4)) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨100,10⟩ ⟨23,-34⟩ 3) (.splitY3 (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨32,-57⟩ 4) (.leaf ⟨0,0⟩ ⟨81,153⟩ ⟨80,-2⟩ 4))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨108,167⟩ ⟨80,0⟩ 3) (.leaf ⟨0,0⟩ ⟨144,10⟩ ⟨37,-55⟩ 4))))) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨28,-59⟩ 3)) .skip) .skip))) .skip)))
private theorem c_19 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (-1015808) (294912) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨126,-6⟩ ⟨26,-47⟩ 4) (.leaf ⟨0,0⟩ ⟨23,31⟩ ⟨16,0⟩ 7)) (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,-16⟩ ⟨25,-48⟩ 3)) .skip)) (.splitX2 (.leaf ⟨0,0⟩ ⟨12,-1⟩ ⟨2,-4⟩ 4) (.splitY3 (.leaf ⟨0,0⟩ ⟨96,8⟩ ⟨23,-33⟩ 4) (.leaf ⟨0,0⟩ ⟨16,-2⟩ ⟨3,-6⟩ 6)))) (.splitY2 (.leaf ⟨62,-1⟩ ⟨-1,0⟩ ⟨0,1⟩ 2) (.leaf ⟨0,0⟩ ⟨112,4⟩ ⟨15,-21⟩ 3)))
private theorem c_20 : checkTwoVarTree true (-573440) (802816) (16384) (16384) (-950272) (278528) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨47,-10⟩ ⟨8,-16⟩ 2)) .skip) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨112,4⟩ ⟨28,-31⟩ 6) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨178,34⟩ ⟨33,-24⟩ 3)) (.leaf ⟨0,0⟩ ⟨81,162⟩ ⟨80,8⟩ 6)))) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨90,6⟩ ⟨17,-18⟩ 3) (.leaf ⟨0,0⟩ ⟨32,3⟩ ⟨7,-8⟩ 3)) (.leaf ⟨0,0⟩ ⟨51,2⟩ ⟨8,-10⟩ 4)))
private theorem c_21 : checkTwoVarTree true (-573440) (802816) (16384) (16384) (-950272) (311296) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-573440) (802816) (16384) (16384) (-950272) (294912) (32768) (32768) t_22 = true := combine_splitY3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨96,6⟩ ⟨21,-34⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,-16⟩ ⟨22,-49⟩ 3))) .skip)) (.leaf ⟨62,-2⟩ ⟨-1,0⟩ ⟨0,1⟩ 2)) (.splitX3 .skip (.leaf ⟨62,-2⟩ ⟨-1,0⟩ ⟨0,1⟩ 3)))
private theorem c_23 : checkTwoVarTree true (-540672) (802816) (16384) (16384) (-950272) (294912) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (-557056) (802816) (32768) (16384) (-950272) (294912) (32768) (32768) t_24 = true := combine_splitX2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨72,6⟩ ⟨13,-18⟩ 3) (.leaf ⟨0,0⟩ ⟨120,4⟩ ⟨23,-35⟩ 4)) (.leaf ⟨0,0⟩ ⟨76,0⟩ ⟨9,-10⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨27,-34⟩ 3) (.leaf ⟨0,0⟩ ⟨110,4⟩ ⟨24,-33⟩ 5)) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨16,-21⟩ 3)))
private theorem c_25 : checkTwoVarTree true (-573440) (827392) (16384) (8192) (-950272) (294912) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨96,-2⟩ ⟨13,-21⟩ 4) (.leaf ⟨0,0⟩ ⟨90,0⟩ ⟨9,-10⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-10⟩ ⟨24,-24⟩ 3) (.leaf ⟨1,0⟩ ⟨184,0⟩ ⟨23,-26⟩ 4)) (.leaf ⟨0,0⟩ ⟨88,-2⟩ ⟨9,-10⟩ 2)))
private theorem c_26 : checkTwoVarTree true (-573440) (843776) (16384) (8192) (-950272) (294912) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY2 t_25 t_26
private theorem c_27 : checkTwoVarTree true (-573440) (835584) (16384) (16384) (-950272) (294912) (32768) (32768) t_27 = true := combine_splitY2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨102,6⟩ ⟨19,-36⟩ 5) (.leaf ⟨0,0⟩ ⟨96,14⟩ ⟨20,-35⟩ 5)) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨134,16⟩ ⟨19,-17⟩ 4)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨124,8⟩ ⟨18,-21⟩ 5)))) (.splitX2 (.leaf ⟨1,0⟩ ⟨144,-16⟩ ⟨13,-14⟩ 3) (.leaf ⟨1,0⟩ ⟨176,16⟩ ⟨18,-19⟩ 3)))
private theorem c_28 : checkTwoVarTree true (-540672) (827392) (16384) (8192) (-950272) (278528) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,-12⟩ ⟨21,-49⟩ 7) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨192,24⟩ ⟨30,-25⟩ 3))) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨144,16⟩ ⟨22,-24⟩ 4)) .skip)) (.splitX2 (.leaf ⟨1,0⟩ ⟨160,-12⟩ ⟨15,-16⟩ 3) (.leaf ⟨1,0⟩ ⟨148,0⟩ ⟨16,-16⟩ 6)))
private theorem c_29 : checkTwoVarTree true (-540672) (827392) (16384) (8192) (-950272) (311296) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY3 t_28 t_29
private theorem c_30 : checkTwoVarTree true (-540672) (827392) (16384) (8192) (-950272) (294912) (32768) (32768) t_30 = true := combine_splitY3 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨19,-38⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨128,16⟩ ⟨18,-17⟩ 5) (.leaf ⟨0,0⟩ ⟨108,-16⟩ ⟨16,-37⟩ 4)) (.leaf ⟨1,0⟩ ⟨126,8⟩ ⟨16,-18⟩ 6))) (.leaf ⟨1,0⟩ ⟨192,-16⟩ ⟨13,-14⟩ 3))
private theorem c_31 : checkTwoVarTree true (-540672) (843776) (16384) (8192) (-950272) (278528) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨40,2⟩ ⟨7,-12⟩ 6) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨102,-6⟩ ⟨17,-36⟩ 4) (.leaf ⟨0,0⟩ ⟨52,0⟩ ⟨10,-19⟩ 4)) (.splitY3 (.leaf ⟨1,0⟩ ⟨146,16⟩ ⟨21,-21⟩ 3) (.leaf ⟨1,0⟩ ⟨136,8⟩ ⟨21,-21⟩ 5)))) (.leaf ⟨1,0⟩ ⟨190,-16⟩ ⟨15,-16⟩ 4))
private theorem c_32 : checkTwoVarTree true (-540672) (843776) (16384) (8192) (-950272) (311296) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY3 t_31 t_32
private theorem c_33 : checkTwoVarTree true (-540672) (843776) (16384) (8192) (-950272) (294912) (32768) (32768) t_33 = true := combine_splitY3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitY2 t_30 t_33
private theorem c_34 : checkTwoVarTree true (-540672) (835584) (16384) (16384) (-950272) (294912) (32768) (32768) t_34 = true := combine_splitY2 (by decide) c_30 c_33
private def t_35 : TwoVarTree := .splitX2 t_27 t_34
private theorem c_35 : checkTwoVarTree true (-557056) (835584) (32768) (16384) (-950272) (294912) (32768) (32768) t_35 = true := combine_splitX2 (by decide) c_27 c_34
private def t_36 : TwoVarTree := .splitY2 t_24 t_35
private theorem c_36 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (-950272) (294912) (32768) (32768) t_36 = true := combine_splitY2 (by decide) c_24 c_35
private def t_37 : TwoVarTree := .splitX3 t_19 t_36
private theorem c_37 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (-983040) (294912) (65536) (32768) t_37 = true := combine_splitX3 (by decide) c_19 c_36
private def t_38 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨69,87⟩ ⟨48,-2⟩ 5))) .skip) .skip))
private theorem c_38 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (-1015808) (360448) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨115,161⟩ ⟨80,0⟩ 6) .skip)) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨100,-2⟩ ⟨18,-21⟩ 3) (.leaf ⟨0,0⟩ ⟨62,8⟩ ⟨15,-15⟩ 4)) (.leaf ⟨0,0⟩ ⟨94,12⟩ ⟨17,-18⟩ 4))) (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,-20⟩ ⟨19,-32⟩ 3) (.leaf ⟨0,0⟩ ⟨129,163⟩ ⟨72,0⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨110,0⟩ ⟨19,-17⟩ 2) (.leaf ⟨1,0⟩ ⟨198,0⟩ ⟨31,-27⟩ 4)))))
private theorem c_39 : checkTwoVarTree true (-573440) (802816) (16384) (16384) (-950272) (360448) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨107,167⟩ ⟨80,2⟩ 4) .skip) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨122,16⟩ ⟨27,-32⟩ 4) (.splitY3 (.leaf ⟨0,0⟩ ⟨104,6⟩ ⟨23,-33⟩ 4) (.leaf ⟨0,0⟩ ⟨51,3⟩ ⟨12,-16⟩ 5))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨144,0⟩ ⟨25,-26⟩ 4)) .skip))))
private theorem c_40 : checkTwoVarTree true (-540672) (802816) (16384) (16384) (-950272) (360448) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitX2 t_39 t_40
private theorem c_41 : checkTwoVarTree true (-557056) (802816) (32768) (16384) (-950272) (360448) (32768) (32768) t_41 = true := combine_splitX2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨122,16⟩ ⟨29,-31⟩ 3) (.leaf ⟨0,0⟩ ⟨100,10⟩ ⟨26,-31⟩ 7)) (.leaf ⟨0,0⟩ ⟨128,8⟩ ⟨17,-20⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨214,4⟩ ⟨41,-34⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨20,0⟩ ⟨3,-3⟩ 3)))
private theorem c_42 : checkTwoVarTree true (-573440) (827392) (16384) (8192) (-950272) (360448) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨27,-34⟩ 7) (.leaf ⟨0,0⟩ ⟨88,0⟩ ⟨10,-9⟩ 2)) (.splitX3 (.leaf ⟨0,0⟩ ⟨136,20⟩ ⟨29,-32⟩ 4) (.leaf ⟨0,0⟩ ⟨38,4⟩ ⟨5,-4⟩ 3)))
private theorem c_43 : checkTwoVarTree true (-573440) (843776) (16384) (8192) (-950272) (360448) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY2 t_42 t_43
private theorem c_44 : checkTwoVarTree true (-573440) (835584) (16384) (16384) (-950272) (360448) (32768) (32768) t_44 = true := combine_splitY2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨100,4⟩ ⟨23,-33⟩ 4) (.leaf ⟨1,0⟩ ⟨196,24⟩ ⟨30,-27⟩ 3)) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨176,16⟩ ⟨27,-24⟩ 3)) .skip))) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨198,-8⟩ ⟨22,-23⟩ 3) (.leaf ⟨0,0⟩ ⟨136,2⟩ ⟨23,-35⟩ 4)) (.leaf ⟨0,0⟩ ⟨58,2⟩ ⟨9,-9⟩ 5)))
private theorem c_45 : checkTwoVarTree true (-540672) (835584) (16384) (16384) (-950272) (344064) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨104,10⟩ ⟨25,-32⟩ 4) .skip)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨212,-12⟩ ⟨26,-30⟩ 5) (.splitY2 (.leaf ⟨0,0⟩ ⟨112,12⟩ ⟨25,-32⟩ 4) (.leaf ⟨1,0⟩ ⟨180,0⟩ ⟨25,-24⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨28,0⟩ ⟨4,-5⟩ 3) (.leaf ⟨1,0⟩ ⟨202,-8⟩ ⟨24,-27⟩ 3))))
private theorem c_46 : checkTwoVarTree true (-540672) (835584) (16384) (16384) (-950272) (376832) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY3 t_45 t_46
private theorem c_47 : checkTwoVarTree true (-540672) (835584) (16384) (16384) (-950272) (360448) (32768) (32768) t_47 = true := combine_splitY3 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitX2 t_44 t_47
private theorem c_48 : checkTwoVarTree true (-557056) (835584) (32768) (16384) (-950272) (360448) (32768) (32768) t_48 = true := combine_splitX2 (by decide) c_44 c_47
private def t_49 : TwoVarTree := .splitY2 t_41 t_48
private theorem c_49 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (-950272) (360448) (32768) (32768) t_49 = true := combine_splitY2 (by decide) c_41 c_48
private def t_50 : TwoVarTree := .splitX3 t_38 t_49
private theorem c_50 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (-983040) (360448) (65536) (32768) t_50 = true := combine_splitX3 (by decide) c_38 c_49
private def t_51 : TwoVarTree := .splitY3 t_37 t_50
private theorem c_51 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (-983040) (327680) (65536) (65536) t_51 = true := combine_splitY3 (by decide) c_37 c_50
private def t_52 : TwoVarTree := .splitX2 t_18 t_51
private theorem c_52 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (-983040) (327680) (65536) (65536) t_52 = true := combine_splitX2 (by decide) c_18 c_51
private def t_53 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨9,-6⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))))
private theorem c_53 : checkTwoVarTree true (-622592) (819200) (32768) (32768) (-851968) (327680) (65536) (65536) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_54 : checkTwoVarTree true (-557056) (802816) (32768) (16384) (-851968) (294912) (65536) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨104,4⟩ ⟨9,-9⟩ 4) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨10,-9⟩ 5)) (.leaf ⟨0,0⟩ ⟨140,16⟩ ⟨11,-8⟩ 6))
private theorem c_55 : checkTwoVarTree true (-573440) (802816) (16384) (16384) (-884736) (360448) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨64,-2⟩ ⟨-1,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-26⟩ ⟨23,-26⟩ 4) (.leaf ⟨0,0⟩ ⟨144,12⟩ ⟨29,-31⟩ 4)) (.leaf ⟨0,0⟩ ⟨58,0⟩ ⟨5,-4⟩ 3)))
private theorem c_56 : checkTwoVarTree true (-540672) (794624) (16384) (8192) (-884736) (360448) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨76,0⟩ ⟨10,-9⟩ 4) (.leaf ⟨0,0⟩ ⟨184,-16⟩ ⟨10,-9⟩ 2)) (.splitX3 (.leaf ⟨0,0⟩ ⟨126,0⟩ ⟨17,-19⟩ 4) (.leaf ⟨0,0⟩ ⟨160,-32⟩ ⟨10,-9⟩ 2)))
private theorem c_57 : checkTwoVarTree true (-540672) (811008) (16384) (8192) (-884736) (360448) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY2 t_56 t_57
private theorem c_58 : checkTwoVarTree true (-540672) (802816) (16384) (16384) (-884736) (360448) (32768) (32768) t_58 = true := combine_splitY2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitX2 t_55 t_58
private theorem c_59 : checkTwoVarTree true (-557056) (802816) (32768) (16384) (-884736) (360448) (32768) (32768) t_59 = true := combine_splitX2 (by decide) c_55 c_58
private def t_60 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_60 : checkTwoVarTree true (-557056) (802816) (32768) (16384) (-819200) (360448) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitX3 t_59 t_60
private theorem c_61 : checkTwoVarTree true (-557056) (802816) (32768) (16384) (-851968) (360448) (65536) (32768) t_61 = true := combine_splitX3 (by decide) c_59 c_60
private def t_62 : TwoVarTree := .splitY3 t_54 t_61
private theorem c_62 : checkTwoVarTree true (-557056) (802816) (32768) (16384) (-851968) (327680) (65536) (65536) t_62 = true := combine_splitY3 (by decide) c_54 c_61
private def t_63 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨192,-40⟩ ⟨1,-2⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨72,0⟩ ⟨5,-5⟩ 6))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_63 : checkTwoVarTree true (-557056) (835584) (32768) (16384) (-851968) (327680) (65536) (65536) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitY2 t_62 t_63
private theorem c_64 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (-851968) (327680) (65536) (65536) t_64 = true := combine_splitY2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := .splitX2 t_53 t_64
private theorem c_65 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (-851968) (327680) (65536) (65536) t_65 = true := combine_splitX2 (by decide) c_53 c_64
private def t_66 : TwoVarTree := .splitX3 t_52 t_65
private theorem c_66 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (-917504) (327680) (131072) (65536) t_66 = true := combine_splitX3 (by decide) c_52 c_65
private def t_67 : TwoVarTree := .skip
private theorem c_67 : checkTwoVarTree true (-622592) (819200) (32768) (32768) (-1015808) (425984) (32768) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨70,0⟩ ⟨13,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨72,0⟩ ⟨13,-7⟩ 3)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨136,20⟩ ⟨22,-15⟩ 4)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨35,-4⟩ ⟨4,-4⟩ 4))) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨92,10⟩ ⟨20,-15⟩ 3) (.leaf ⟨0,0⟩ ⟨158,2⟩ ⟨21,-16⟩ 3)) (.leaf ⟨0,0⟩ ⟨68,0⟩ ⟨11,-7⟩ 5))))
private theorem c_68 : checkTwoVarTree true (-622592) (802816) (32768) (16384) (-950272) (425984) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨12,-7⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨21,-16⟩ 8) (.leaf ⟨0,0⟩ ⟨80,-16⟩ ⟨5,-4⟩ 4)))
private theorem c_69 : checkTwoVarTree true (-622592) (835584) (32768) (16384) (-950272) (425984) (32768) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitY2 t_68 t_69
private theorem c_70 : checkTwoVarTree true (-622592) (819200) (32768) (32768) (-950272) (425984) (32768) (32768) t_70 = true := combine_splitY2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .splitX3 t_67 t_70
private theorem c_71 : checkTwoVarTree true (-622592) (819200) (32768) (32768) (-983040) (425984) (65536) (32768) t_71 = true := combine_splitX3 (by decide) c_67 c_70
private def t_72 : TwoVarTree := (.splitX3 .skip (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨132,0⟩ ⟨50,-23⟩ 3) (.leaf ⟨0,0⟩ ⟨145,72⟩ ⟨128,0⟩ 3)) (.splitY3 (.leaf ⟨0,0⟩ ⟨92,0⟩ ⟨22,-13⟩ 8) .skip)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨51,-24⟩ 3) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨14,-7⟩ 3))))
private theorem c_72 : checkTwoVarTree true (-622592) (819200) (32768) (32768) (-983040) (491520) (65536) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY3 t_71 t_72
private theorem c_73 : checkTwoVarTree true (-622592) (819200) (32768) (32768) (-983040) (458752) (65536) (65536) t_73 = true := combine_splitY3 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .skip
private theorem c_74 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (-1015808) (425984) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨49,-4⟩ ⟨8,-9⟩ 3) (.leaf ⟨0,0⟩ ⟨140,20⟩ ⟨33,-28⟩ 3)))) .skip) .skip)
private theorem c_75 : checkTwoVarTree true (-557056) (802816) (32768) (16384) (-950272) (425984) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨146,14⟩ ⟨31,-31⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨110,8⟩ ⟨19,-17⟩ 4) (.leaf ⟨0,0⟩ ⟨144,16⟩ ⟨19,-18⟩ 3))) (.splitX3 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨69,-4⟩ ⟨10,-12⟩ 4) (.leaf ⟨0,0⟩ ⟨150,16⟩ ⟨20,-17⟩ 3))))
private theorem c_76 : checkTwoVarTree true (-573440) (835584) (16384) (16384) (-950272) (425984) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨62,12⟩ ⟨15,-13⟩ 4) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨50,0⟩ ⟨8,-9⟩ 3) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨26,-33⟩ 4)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨94,12⟩ ⟨17,-17⟩ 3) .skip))))
private theorem c_77 : checkTwoVarTree true (-540672) (835584) (16384) (16384) (-950272) (425984) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (-557056) (835584) (32768) (16384) (-950272) (425984) (32768) (32768) t_78 = true := combine_splitX2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitY2 t_75 t_78
private theorem c_79 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (-950272) (425984) (32768) (32768) t_79 = true := combine_splitY2 (by decide) c_75 c_78
private def t_80 : TwoVarTree := .splitX3 t_74 t_79
private theorem c_80 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (-983040) (425984) (65536) (32768) t_80 = true := combine_splitX3 (by decide) c_74 c_79
private def t_81 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨25,-4⟩ ⟨4,-4⟩ 3)) .skip) .skip)))
private theorem c_81 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (-983040) (491520) (65536) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitY3 t_80 t_81
private theorem c_82 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (-983040) (458752) (65536) (65536) t_82 = true := combine_splitY3 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .splitX2 t_73 t_82
private theorem c_83 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (-983040) (458752) (65536) (65536) t_83 = true := combine_splitX2 (by decide) c_73 c_82
private def t_84 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨8,-3⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨14,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨12,-7⟩ 3))) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 4))
private theorem c_84 : checkTwoVarTree true (-622592) (802816) (32768) (16384) (-851968) (425984) (65536) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨68,0⟩ ⟨7,-3⟩ 7) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨136,2⟩ ⟨3,-1⟩ 2)))
private theorem c_85 : checkTwoVarTree true (-622592) (802816) (32768) (16384) (-851968) (491520) (65536) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitY3 t_84 t_85
private theorem c_86 : checkTwoVarTree true (-622592) (802816) (32768) (16384) (-851968) (458752) (65536) (65536) t_86 = true := combine_splitY3 (by decide) c_84 c_85
private def t_87 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨8,-5⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-7⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨5,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨1,-1⟩ 2)))
private theorem c_87 : checkTwoVarTree true (-622592) (835584) (32768) (16384) (-851968) (458752) (65536) (65536) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitY2 t_86 t_87
private theorem c_88 : checkTwoVarTree true (-622592) (819200) (32768) (32768) (-851968) (458752) (65536) (65536) t_88 = true := combine_splitY2 (by decide) c_86 c_87
private def t_89 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨38,4⟩ ⟨5,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨90,0⟩ ⟨10,-9⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨176,-32⟩ ⟨10,-9⟩ 4) (.leaf ⟨0,0⟩ ⟨96,-16⟩ ⟨5,-4⟩ 5)))
private theorem c_89 : checkTwoVarTree true (-573440) (802816) (16384) (16384) (-884736) (425984) (32768) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨118,-2⟩ ⟨19,-24⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨124,0⟩ ⟨10,-9⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨60,0⟩ ⟨5,-4⟩ 4))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨122,16⟩ ⟨18,-17⟩ 2) (.leaf ⟨1,0⟩ ⟨218,-26⟩ ⟨23,-25⟩ 5)) (.leaf ⟨0,0⟩ ⟨176,-16⟩ ⟨11,-8⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,10⟩ ⟨19,-16⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨144,-8⟩ ⟨11,-7⟩ 3))))
private theorem c_90 : checkTwoVarTree true (-540672) (802816) (16384) (16384) (-884736) (425984) (32768) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitX2 t_89 t_90
private theorem c_91 : checkTwoVarTree true (-557056) (802816) (32768) (16384) (-884736) (425984) (32768) (32768) t_91 = true := combine_splitX2 (by decide) c_89 c_90
private def t_92 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_92 : checkTwoVarTree true (-557056) (802816) (32768) (16384) (-819200) (425984) (32768) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitX3 t_91 t_92
private theorem c_93 : checkTwoVarTree true (-557056) (802816) (32768) (16384) (-851968) (425984) (65536) (32768) t_93 = true := combine_splitX3 (by decide) c_91 c_92
private def t_94 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-7⟩ 2)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 2))) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨11,-7⟩ 8) (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨7,-3⟩ 6))) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨116,12⟩ ⟨10,-7⟩ 5)) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨68,-6⟩ ⟨5,-4⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨66,-3⟩ ⟨3,-2⟩ 4)))))
private theorem c_94 : checkTwoVarTree true (-557056) (802816) (32768) (16384) (-884736) (491520) (32768) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨7,-3⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨200,-32⟩ ⟨7,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨184,0⟩ ⟨14,-7⟩ 3)))
private theorem c_95 : checkTwoVarTree true (-557056) (802816) (32768) (16384) (-819200) (491520) (32768) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitX3 t_94 t_95
private theorem c_96 : checkTwoVarTree true (-557056) (802816) (32768) (16384) (-851968) (491520) (65536) (32768) t_96 = true := combine_splitX3 (by decide) c_94 c_95
private def t_97 : TwoVarTree := .splitY3 t_93 t_96
private theorem c_97 : checkTwoVarTree true (-557056) (802816) (32768) (16384) (-851968) (458752) (65536) (65536) t_97 = true := combine_splitY3 (by decide) c_93 c_96
private def t_98 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨176,-16⟩ ⟨11,-8⟩ 5) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨13,-8⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.splitX3 (.leaf ⟨0,0⟩ ⟨144,14⟩ ⟨18,-17⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,8⟩ ⟨10,-9⟩ 3) (.leaf ⟨0,0⟩ ⟨62,0⟩ ⟨5,-4⟩ 5)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_98 : checkTwoVarTree true (-557056) (835584) (32768) (16384) (-851968) (425984) (65536) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨14,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨68,0⟩ ⟨7,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨14,-7⟩ 3))
private theorem c_99 : checkTwoVarTree true (-573440) (835584) (16384) (16384) (-884736) (491520) (32768) (32768) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨55,-17⟩ ⟨4,-8⟩ 2) .skip) (.leaf ⟨0,0⟩ ⟨144,8⟩ ⟨14,-7⟩ 2)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨160,16⟩ ⟨14,-7⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨92,8⟩ ⟨10,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨60,0⟩ ⟨5,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨14,-7⟩ 2))))
private theorem c_100 : checkTwoVarTree true (-540672) (835584) (16384) (16384) (-884736) (491520) (32768) (32768) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitX2 t_99 t_100
private theorem c_101 : checkTwoVarTree true (-557056) (835584) (32768) (16384) (-884736) (491520) (32768) (32768) t_101 = true := combine_splitX2 (by decide) c_99 c_100
private def t_102 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨140,0⟩ ⟨5,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨8,-3⟩ 3))
private theorem c_102 : checkTwoVarTree true (-557056) (835584) (32768) (16384) (-819200) (491520) (32768) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitX3 t_101 t_102
private theorem c_103 : checkTwoVarTree true (-557056) (835584) (32768) (16384) (-851968) (491520) (65536) (32768) t_103 = true := combine_splitX3 (by decide) c_101 c_102
private def t_104 : TwoVarTree := .splitY3 t_98 t_103
private theorem c_104 : checkTwoVarTree true (-557056) (835584) (32768) (16384) (-851968) (458752) (65536) (65536) t_104 = true := combine_splitY3 (by decide) c_98 c_103
private def t_105 : TwoVarTree := .splitY2 t_97 t_104
private theorem c_105 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (-851968) (458752) (65536) (65536) t_105 = true := combine_splitY2 (by decide) c_97 c_104
private def t_106 : TwoVarTree := .splitX2 t_88 t_105
private theorem c_106 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (-851968) (458752) (65536) (65536) t_106 = true := combine_splitX2 (by decide) c_88 c_105
private def t_107 : TwoVarTree := .splitX3 t_83 t_106
private theorem c_107 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (-917504) (458752) (131072) (65536) t_107 = true := combine_splitX3 (by decide) c_83 c_106
private def t_108 : TwoVarTree := .splitY3 t_66 t_107
private theorem c_108 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (-917504) (393216) (131072) (131072) t_108 = true := combine_splitY3 (by decide) c_66 c_107

def s3_tree_54 : TwoVarTree := t_108
theorem s3_cert_54 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (-917504) (393216) (131072) (131072) s3_tree_54 = true := c_108

end DualSmale
