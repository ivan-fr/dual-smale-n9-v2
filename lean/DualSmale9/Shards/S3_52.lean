import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨124,-10⟩ ⟨8,-43⟩ 4) (.leaf ⟨1,-1⟩ ⟨212,-60⟩ ⟨5,-16⟩ 6)) (.leaf ⟨1,0⟩ ⟨160,16⟩ ⟨6,-12⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨62,-2⟩ ⟨5,-21⟩ 4) (.splitY3 (.leaf ⟨0,0⟩ ⟨108,-16⟩ ⟨6,-41⟩ 6) (.leaf ⟨0,0⟩ ⟨110,-16⟩ ⟨7,-41⟩ 5))) (.leaf ⟨0,0⟩ ⟨10,0⟩ ⟨1,-2⟩ 3))) .skip)) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_0 : checkTwoVarTree true (-622592) (868352) (32768) (16384) (-983040) (32768) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨11,-3⟩ ⟨0,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨110,-10⟩ ⟨9,-41⟩ 7)) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 8)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨43,-12⟩ ⟨0,-16⟩ 3) (.leaf ⟨0,0⟩ ⟨54,-1⟩ ⟨6,-20⟩ 4)) (.leaf ⟨0,0⟩ ⟨120,4⟩ ⟨14,-23⟩ 3))) .skip)) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_1 : checkTwoVarTree true (-622592) (868352) (32768) (16384) (-983040) (98304) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY3 t_0 t_1
private theorem c_2 : checkTwoVarTree true (-622592) (868352) (32768) (16384) (-983040) (65536) (65536) (65536) t_2 = true := combine_splitY3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := .skip
private theorem c_3 : checkTwoVarTree true (-622592) (901120) (32768) (16384) (-983040) (65536) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-622592) (884736) (32768) (32768) (-983040) (65536) (65536) (65536) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.leaf ⟨96,8⟩ ⟨0,0⟩ ⟨-1,1⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨64,-24⟩ ⟨-5,-33⟩ 5) (.leaf ⟨0,0⟩ ⟨104,16⟩ ⟨15,-40⟩ 3))) (.splitY3 (.leaf ⟨50,-28⟩ ⟨-1,0⟩ ⟨0,1⟩ 3) (.splitX3 (.splitY2 (.leaf ⟨0,-1⟩ ⟨218,-12⟩ ⟨21,-50⟩ 2) (.leaf ⟨0,0⟩ ⟨124,8⟩ ⟨19,-60⟩ 4)) (.leaf ⟨102,10⟩ ⟨0,0⟩ ⟨-1,1⟩ 2)))) (.leaf ⟨118,16⟩ ⟨0,0⟩ ⟨-1,1⟩ 2))
private theorem c_5 : checkTwoVarTree true (-573440) (860160) (16384) (8192) (-1015808) (16384) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨64,-16⟩ ⟨-4,-33⟩ 4) (.leaf ⟨0,0⟩ ⟨59,0⟩ ⟨8,-20⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨68,-4⟩ ⟨3,-33⟩ 4) (.leaf ⟨0,0⟩ ⟨116,2⟩ ⟨17,-39⟩ 3)))
private theorem c_6 : checkTwoVarTree true (-581632) (860160) (8192) (8192) (-1032192) (49152) (16384) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨120,18⟩ ⟨23,-59⟩ 4) .skip) (.leaf ⟨0,0⟩ ⟨124,16⟩ ⟨21,-60⟩ 4)) (.leaf ⟨96,24⟩ ⟨0,0⟩ ⟨-1,1⟩ 2)) (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨124,16⟩ ⟨25,-58⟩ 4) .skip) (.leaf ⟨0,0⟩ ⟨132,12⟩ ⟨23,-60⟩ 4)) (.leaf ⟨0,0⟩ ⟨46,6⟩ ⟨7,-19⟩ 3)))
private theorem c_7 : checkTwoVarTree true (-565248) (860160) (8192) (8192) (-1032192) (49152) (16384) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (-573440) (860160) (16384) (8192) (-1032192) (49152) (16384) (16384) t_8 = true := combine_splitX2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.leaf ⟨108,18⟩ ⟨0,0⟩ ⟨-1,1⟩ 2)
private theorem c_9 : checkTwoVarTree true (-573440) (860160) (16384) (8192) (-999424) (49152) (16384) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX3 t_8 t_9
private theorem c_10 : checkTwoVarTree true (-573440) (860160) (16384) (8192) (-1015808) (49152) (32768) (16384) t_10 = true := combine_splitX3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitY3 t_5 t_10
private theorem c_11 : checkTwoVarTree true (-573440) (860160) (16384) (8192) (-1015808) (32768) (32768) (32768) t_11 = true := combine_splitY3 (by decide) c_5 c_10
private def t_12 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,-1⟩ ⟨218,-64⟩ ⟨3,-10⟩ 3) (.leaf ⟨1,-1⟩ ⟨210,-48⟩ ⟨2,-6⟩ 5)) (.leaf ⟨1,0⟩ ⟨180,32⟩ ⟨4,-8⟩ 3)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,-1⟩ ⟨204,-72⟩ ⟨5,-15⟩ 3) (.leaf ⟨1,0⟩ ⟨152,60⟩ ⟨12,-10⟩ 2)) (.leaf ⟨1,-1⟩ ⟨196,-64⟩ ⟨5,-15⟩ 5)) (.leaf ⟨1,0⟩ ⟨188,26⟩ ⟨7,-12⟩ 3)))
private theorem c_12 : checkTwoVarTree true (-573440) (876544) (16384) (8192) (-1015808) (32768) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (-573440) (868352) (16384) (16384) (-1015808) (32768) (32768) (32768) t_13 = true := combine_splitY2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := (.splitX3 (.leaf ⟨56,-16⟩ ⟨-1,0⟩ ⟨0,1⟩ 5) (.leaf ⟨120,16⟩ ⟨0,0⟩ ⟨-1,1⟩ 2))
private theorem c_14 : checkTwoVarTree true (-540672) (868352) (16384) (16384) (-1015808) (16384) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,-1⟩ ⟨208,-32⟩ ⟨19,-40⟩ 4) (.leaf ⟨0,-1⟩ ⟨218,-20⟩ ⟨17,-47⟩ 3)) (.splitY3 (.splitX3 .skip (.leaf ⟨0,-1⟩ ⟨218,-40⟩ ⟨12,-43⟩ 3)) (.splitX3 .skip (.leaf ⟨0,-1⟩ ⟨218,-40⟩ ⟨14,-43⟩ 3))))
private theorem c_15 : checkTwoVarTree true (-540672) (860160) (16384) (8192) (-1032192) (49152) (16384) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨120,4⟩ ⟨15,-60⟩ 4) (.leaf ⟨0,0⟩ ⟨132,10⟩ ⟨14,-63⟩ 3)) (.leaf ⟨0,0⟩ ⟨102,0⟩ ⟨9,-40⟩ 3)) (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨124,4⟩ ⟨17,-60⟩ 4) (.leaf ⟨0,0⟩ ⟨140,0⟩ ⟨16,-63⟩ 3)) (.leaf ⟨0,0⟩ ⟨52,0⟩ ⟨5,-20⟩ 3)))
private theorem c_16 : checkTwoVarTree true (-548864) (876544) (8192) (8192) (-1032192) (49152) (16384) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,-1⟩ ⟨218,-22⟩ ⟨13,-51⟩ 3) (.leaf ⟨96,32⟩ ⟨0,0⟩ ⟨-1,1⟩ 3)) (.splitX3 (.leaf ⟨0,-1⟩ ⟨218,-28⟩ ⟨19,-43⟩ 3) (.leaf ⟨0,0⟩ ⟨72,5⟩ ⟨6,-32⟩ 4)))
private theorem c_17 : checkTwoVarTree true (-532480) (876544) (8192) (8192) (-1032192) (49152) (16384) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (-540672) (876544) (16384) (8192) (-1032192) (49152) (16384) (16384) t_18 = true := combine_splitX2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitY2 t_15 t_18
private theorem c_19 : checkTwoVarTree true (-540672) (868352) (16384) (16384) (-1032192) (49152) (16384) (16384) t_19 = true := combine_splitY2 (by decide) c_15 c_18
private def t_20 : TwoVarTree := (.leaf ⟨112,16⟩ ⟨0,0⟩ ⟨-1,1⟩ 2)
private theorem c_20 : checkTwoVarTree true (-540672) (868352) (16384) (16384) (-999424) (49152) (16384) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX3 t_19 t_20
private theorem c_21 : checkTwoVarTree true (-540672) (868352) (16384) (16384) (-1015808) (49152) (32768) (16384) t_21 = true := combine_splitX3 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitY3 t_14 t_21
private theorem c_22 : checkTwoVarTree true (-540672) (868352) (16384) (16384) (-1015808) (32768) (32768) (32768) t_22 = true := combine_splitY3 (by decide) c_14 c_21
private def t_23 : TwoVarTree := .splitX2 t_13 t_22
private theorem c_23 : checkTwoVarTree true (-557056) (868352) (32768) (16384) (-1015808) (32768) (32768) (32768) t_23 = true := combine_splitX2 (by decide) c_13 c_22
private def t_24 : TwoVarTree := (.leaf ⟨118,-84⟩ ⟨-2,0⟩ ⟨1,1⟩ 2)
private theorem c_24 : checkTwoVarTree true (-557056) (868352) (32768) (16384) (-950272) (32768) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX3 t_23 t_24
private theorem c_25 : checkTwoVarTree true (-557056) (868352) (32768) (16384) (-983040) (32768) (65536) (32768) t_25 = true := combine_splitX3 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨144,-28⟩ ⟨9,-65⟩ 4) (.leaf ⟨0,0⟩ ⟨112,12⟩ ⟨18,-39⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨144,-24⟩ ⟨11,-65⟩ 4) (.leaf ⟨0,0⟩ ⟨120,0⟩ ⟨19,-38⟩ 3))) (.splitY3 (.splitX3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨136,8⟩ ⟨25,-60⟩ 4)) (.leaf ⟨0,0⟩ ⟨96,8⟩ ⟨15,-38⟩ 4)) (.splitX3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨26,-59⟩ 4)) (.leaf ⟨0,0⟩ ⟨96,4⟩ ⟨16,-37⟩ 4))))
private theorem c_26 : checkTwoVarTree true (-573440) (860160) (16384) (8192) (-1032192) (81920) (16384) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨144,36⟩ ⟨12,-17⟩ 4) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨48,0⟩ ⟨7,-19⟩ 4) (.leaf ⟨1,0⟩ ⟨170,60⟩ ⟨14,-18⟩ 2)) (.splitX3 (.leaf ⟨0,0⟩ ⟨94,0⟩ ⟨15,-38⟩ 3) (.leaf ⟨1,0⟩ ⟨170,50⟩ ⟨14,-22⟩ 2))))
private theorem c_27 : checkTwoVarTree true (-573440) (876544) (16384) (8192) (-1032192) (81920) (16384) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitY2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (-573440) (868352) (16384) (16384) (-1032192) (81920) (16384) (16384) t_28 = true := combine_splitY2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 3)
private theorem c_29 : checkTwoVarTree true (-573440) (868352) (16384) (16384) (-999424) (81920) (16384) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX3 t_28 t_29
private theorem c_30 : checkTwoVarTree true (-573440) (868352) (16384) (16384) (-1015808) (81920) (32768) (16384) t_30 = true := combine_splitX3 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨142,-20⟩ ⟨13,-65⟩ 3) (.leaf ⟨0,0⟩ ⟨58,6⟩ ⟨10,-19⟩ 3)) (.leaf ⟨0,0⟩ ⟨152,-6⟩ ⟨15,-65⟩ 5)) (.splitY3 (.splitX3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨138,6⟩ ⟨28,-59⟩ 3)) (.leaf ⟨0,0⟩ ⟨104,0⟩ ⟨18,-37⟩ 5)) (.splitX3 (.leaf ⟨0,0⟩ ⟨124,-26⟩ ⟨9,-63⟩ 5) (.leaf ⟨0,0⟩ ⟨104,0⟩ ⟨19,-36⟩ 5)))) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨0,1⟩ 3))
private theorem c_31 : checkTwoVarTree true (-573440) (860160) (16384) (8192) (-1015808) (114688) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨148,38⟩ ⟨15,-14⟩ 4) (.splitY3 (.leaf ⟨0,0⟩ ⟨50,4⟩ ⟨8,-19⟩ 4) (.leaf ⟨1,0⟩ ⟨138,44⟩ ⟨17,-14⟩ 4))) (.leaf ⟨1,0⟩ ⟨188,28⟩ ⟨10,-11⟩ 3))
private theorem c_32 : checkTwoVarTree true (-573440) (876544) (16384) (8192) (-1015808) (114688) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (-573440) (868352) (16384) (16384) (-1015808) (114688) (32768) (16384) t_33 = true := combine_splitY2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitY3 t_30 t_33
private theorem c_34 : checkTwoVarTree true (-573440) (868352) (16384) (16384) (-1015808) (98304) (32768) (32768) t_34 = true := combine_splitY3 (by decide) c_30 c_33
private def t_35 : TwoVarTree := (.splitX2 (.leaf ⟨0,-1⟩ ⟨218,-14⟩ ⟨22,-53⟩ 3) (.splitY3 (.splitX3 .skip (.leaf ⟨0,-1⟩ ⟨218,-44⟩ ⟨16,-43⟩ 3)) (.splitX3 .skip (.leaf ⟨60,-20⟩ ⟨0,0⟩ ⟨0,1⟩ 3))))
private theorem c_35 : checkTwoVarTree true (-540672) (860160) (16384) (8192) (-1032192) (81920) (16384) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,14⟩ ⟨18,-61⟩ 5) (.leaf ⟨0,0⟩ ⟨102,0⟩ ⟨11,-39⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,18⟩ ⟨20,-61⟩ 4) (.leaf ⟨0,0⟩ ⟨102,0⟩ ⟨13,-39⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨0,-1⟩ ⟨218,-30⟩ ⟨21,-43⟩ 3) (.leaf ⟨0,0⟩ ⟨72,8⟩ ⟨7,-32⟩ 4)) (.splitX3 (.leaf ⟨0,-1⟩ ⟨218,-64⟩ ⟨15,-43⟩ 3) (.leaf ⟨0,0⟩ ⟨144,10⟩ ⟨16,-63⟩ 4))))
private theorem c_36 : checkTwoVarTree true (-540672) (876544) (16384) (8192) (-1032192) (81920) (16384) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitY2 t_35 t_36
private theorem c_37 : checkTwoVarTree true (-540672) (868352) (16384) (16384) (-1032192) (81920) (16384) (16384) t_37 = true := combine_splitY2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.leaf ⟨102,16⟩ ⟨0,0⟩ ⟨-1,1⟩ 2)
private theorem c_38 : checkTwoVarTree true (-540672) (868352) (16384) (16384) (-999424) (81920) (16384) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX3 t_37 t_38
private theorem c_39 : checkTwoVarTree true (-540672) (868352) (16384) (16384) (-1015808) (81920) (32768) (16384) t_39 = true := combine_splitX3 (by decide) c_37 c_38
private def t_40 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,-1⟩ ⟨218,-16⟩ ⟨25,-56⟩ 3) (.splitY3 (.splitX3 .skip (.leaf ⟨0,-1⟩ ⟨218,-28⟩ ⟨20,-49⟩ 3)) (.leaf ⟨0,-1⟩ ⟨218,-30⟩ ⟨21,-54⟩ 5))) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨64,8⟩ ⟨11,-30⟩ 4) (.leaf ⟨0,0⟩ ⟨104,0⟩ ⟨14,-39⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨33,2⟩ ⟨6,-15⟩ 4) (.leaf ⟨0,0⟩ ⟨104,0⟩ ⟨15,-38⟩ 3))) (.leaf ⟨0,-1⟩ ⟨218,-54⟩ ⟨18,-43⟩ 3)))
private theorem c_40 : checkTwoVarTree true (-540672) (868352) (16384) (16384) (-1032192) (114688) (16384) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.leaf ⟨64,-16⟩ ⟨0,0⟩ ⟨0,1⟩ 3)
private theorem c_41 : checkTwoVarTree true (-540672) (868352) (16384) (16384) (-999424) (114688) (16384) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (-540672) (868352) (16384) (16384) (-1015808) (114688) (32768) (16384) t_42 = true := combine_splitX3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitY3 t_39 t_42
private theorem c_43 : checkTwoVarTree true (-540672) (868352) (16384) (16384) (-1015808) (98304) (32768) (32768) t_43 = true := combine_splitY3 (by decide) c_39 c_42
private def t_44 : TwoVarTree := .splitX2 t_34 t_43
private theorem c_44 : checkTwoVarTree true (-557056) (868352) (32768) (16384) (-1015808) (98304) (32768) (32768) t_44 = true := combine_splitX2 (by decide) c_34 c_43
private def t_45 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨202,-28⟩ ⟨0,0⟩ 6) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨162,-16⟩ ⟨0,0⟩ 3)))
private theorem c_45 : checkTwoVarTree true (-557056) (868352) (32768) (16384) (-950272) (98304) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX3 t_44 t_45
private theorem c_46 : checkTwoVarTree true (-557056) (868352) (32768) (16384) (-983040) (98304) (65536) (32768) t_46 = true := combine_splitX3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitY3 t_25 t_46
private theorem c_47 : checkTwoVarTree true (-557056) (868352) (32768) (16384) (-983040) (65536) (65536) (65536) t_47 = true := combine_splitY3 (by decide) c_25 c_46
private def t_48 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨148,54⟩ ⟨6,-7⟩ 3)) (.leaf ⟨1,0⟩ ⟨182,8⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨182,60⟩ ⟨11,-15⟩ 5) (.leaf ⟨1,0⟩ ⟨190,4⟩ ⟨0,0⟩ 3))) .skip)
private theorem c_48 : checkTwoVarTree true (-573440) (901120) (16384) (16384) (-1015808) (32768) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,-1⟩ ⟨218,-50⟩ ⟨4,-9⟩ 3) (.leaf ⟨1,-1⟩ ⟨218,-18⟩ ⟨9,-17⟩ 3)) (.leaf ⟨1,0⟩ ⟨144,16⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,-1⟩ ⟨218,-74⟩ ⟨4,-12⟩ 3) (.leaf ⟨1,-1⟩ ⟨218,-66⟩ ⟨4,-12⟩ 6)) (.leaf ⟨1,0⟩ ⟨154,16⟩ ⟨0,0⟩ 3)))
private theorem c_49 : checkTwoVarTree true (-540672) (892928) (16384) (8192) (-1015808) (32768) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨178,72⟩ ⟨9,-10⟩ 4) (.leaf ⟨1,0⟩ ⟨152,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨162,40⟩ ⟨9,-12⟩ 3)) (.leaf ⟨1,0⟩ ⟨164,0⟩ ⟨0,0⟩ 3)))
private theorem c_50 : checkTwoVarTree true (-540672) (909312) (16384) (8192) (-1015808) (32768) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (-540672) (901120) (16384) (16384) (-1015808) (32768) (32768) (32768) t_51 = true := combine_splitY2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitX2 t_48 t_51
private theorem c_52 : checkTwoVarTree true (-557056) (901120) (32768) (16384) (-1015808) (32768) (32768) (32768) t_52 = true := combine_splitX2 (by decide) c_48 c_51
private def t_53 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)
private theorem c_53 : checkTwoVarTree true (-557056) (901120) (32768) (16384) (-950272) (32768) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitX3 t_52 t_53
private theorem c_54 : checkTwoVarTree true (-557056) (901120) (32768) (16384) (-983040) (32768) (65536) (32768) t_54 = true := combine_splitX3 (by decide) c_52 c_53
private def t_55 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨140,34⟩ ⟨7,-7⟩ 3)) (.leaf ⟨1,0⟩ ⟨204,4⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨148,36⟩ ⟨7,-6⟩ 3)) (.leaf ⟨1,0⟩ ⟨212,6⟩ ⟨0,0⟩ 3))) .skip)
private theorem c_55 : checkTwoVarTree true (-573440) (901120) (16384) (16384) (-1015808) (98304) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,-1⟩ ⟨218,-76⟩ ⟨4,-15⟩ 3) (.leaf ⟨0,0⟩ ⟨98,14⟩ ⟨11,-39⟩ 3)) (.leaf ⟨1,0⟩ ⟨152,48⟩ ⟨7,-7⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨144,4⟩ ⟨11,-64⟩ 4) (.leaf ⟨1,0⟩ ⟨148,36⟩ ⟨5,-8⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨144,6⟩ ⟨13,-64⟩ 4) (.leaf ⟨1,0⟩ ⟨166,28⟩ ⟨9,-20⟩ 3)))) (.leaf ⟨1,0⟩ ⟨162,16⟩ ⟨0,0⟩ 3))
private theorem c_56 : checkTwoVarTree true (-540672) (892928) (16384) (8192) (-1015808) (81920) (32768) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨13,-40⟩ 5) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨15,-64⟩ 3) (.leaf ⟨1,0⟩ ⟨124,24⟩ ⟨6,-7⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨142,0⟩ ⟨17,-63⟩ 3) (.leaf ⟨1,0⟩ ⟨120,22⟩ ⟨7,-7⟩ 3)))) (.leaf ⟨1,0⟩ ⟨188,34⟩ ⟨0,0⟩ 3))
private theorem c_57 : checkTwoVarTree true (-540672) (892928) (16384) (8192) (-1015808) (114688) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY3 t_56 t_57
private theorem c_58 : checkTwoVarTree true (-540672) (892928) (16384) (8192) (-1015808) (98304) (32768) (32768) t_58 = true := combine_splitY3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨190,62⟩ ⟨11,-12⟩ 4) (.leaf ⟨1,0⟩ ⟨136,-16⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨170,34⟩ ⟨11,-12⟩ 3)) (.leaf ⟨1,0⟩ ⟨148,-16⟩ ⟨0,0⟩ 3)))
private theorem c_59 : checkTwoVarTree true (-540672) (909312) (16384) (8192) (-1015808) (98304) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY2 t_58 t_59
private theorem c_60 : checkTwoVarTree true (-540672) (901120) (16384) (16384) (-1015808) (98304) (32768) (32768) t_60 = true := combine_splitY2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitX2 t_55 t_60
private theorem c_61 : checkTwoVarTree true (-557056) (901120) (32768) (16384) (-1015808) (98304) (32768) (32768) t_61 = true := combine_splitX2 (by decide) c_55 c_60
private def t_62 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 2)
private theorem c_62 : checkTwoVarTree true (-557056) (901120) (32768) (16384) (-950272) (98304) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX3 t_61 t_62
private theorem c_63 : checkTwoVarTree true (-557056) (901120) (32768) (16384) (-983040) (98304) (65536) (32768) t_63 = true := combine_splitX3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitY3 t_54 t_63
private theorem c_64 : checkTwoVarTree true (-557056) (901120) (32768) (16384) (-983040) (65536) (65536) (65536) t_64 = true := combine_splitY3 (by decide) c_54 c_63
private def t_65 : TwoVarTree := .splitY2 t_47 t_64
private theorem c_65 : checkTwoVarTree true (-557056) (884736) (32768) (32768) (-983040) (65536) (65536) (65536) t_65 = true := combine_splitY2 (by decide) c_47 c_64
private def t_66 : TwoVarTree := .splitX2 t_4 t_65
private theorem c_66 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (-983040) (65536) (65536) (65536) t_66 = true := combine_splitX2 (by decide) c_4 c_65
private def t_67 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_67 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (-851968) (65536) (65536) (65536) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitX3 t_66 t_67
private theorem c_68 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (-917504) (65536) (131072) (65536) t_68 = true := combine_splitX3 (by decide) c_66 c_67
private def t_69 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨43,-17⟩ ⟨0,-16⟩ 3) (.leaf ⟨0,0⟩ ⟨43,-4⟩ ⟨4,-16⟩ 3)) (.leaf ⟨0,0⟩ ⟨116,8⟩ ⟨15,-22⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨48,3⟩ ⟨8,-16⟩ 4) (.leaf ⟨1,0⟩ ⟨170,8⟩ ⟨0,0⟩ 6))) .skip)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_69 : checkTwoVarTree true (-622592) (868352) (32768) (16384) (-983040) (163840) (65536) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨48,-1⟩ ⟨8,-16⟩ 3) (.leaf ⟨1,0⟩ ⟨188,0⟩ ⟨15,-15⟩ 5)) (.splitX3 (.leaf ⟨0,0⟩ ⟨112,16⟩ ⟨23,-37⟩ 3) (.leaf ⟨1,0⟩ ⟨214,0⟩ ⟨22,-25⟩ 4))) .skip)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,4⟩ ⟨9,-11⟩ 4)))
private theorem c_70 : checkTwoVarTree true (-622592) (868352) (32768) (16384) (-983040) (229376) (65536) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitY3 t_69 t_70
private theorem c_71 : checkTwoVarTree true (-622592) (868352) (32768) (16384) (-983040) (196608) (65536) (65536) t_71 = true := combine_splitY3 (by decide) c_69 c_70
private def t_72 : TwoVarTree := .skip
private theorem c_72 : checkTwoVarTree true (-622592) (901120) (32768) (16384) (-983040) (196608) (65536) (65536) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (-622592) (884736) (32768) (32768) (-983040) (196608) (65536) (65536) t_73 = true := combine_splitY2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨96,-6⟩ ⟨11,-39⟩ 4) (.leaf ⟨0,0⟩ ⟨96,-4⟩ ⟨12,-39⟩ 4)) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨62,-8⟩ ⟨6,-31⟩ 4) (.leaf ⟨0,0⟩ ⟨51,2⟩ ⟨10,-18⟩ 5)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨154,-20⟩ ⟨15,-65⟩ 4)))) (.splitX2 (.leaf ⟨1,0⟩ ⟨126,4⟩ ⟨10,-10⟩ 5) (.leaf ⟨1,0⟩ ⟨152,48⟩ ⟨10,-5⟩ 3)))
private theorem c_74 : checkTwoVarTree true (-573440) (860160) (16384) (8192) (-1015808) (147456) (32768) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨48,0⟩ ⟨7,-19⟩ 4) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨16,-63⟩ 5) (.leaf ⟨0,0⟩ ⟨68,-6⟩ ⟨9,-31⟩ 5))) (.splitX2 (.leaf ⟨1,0⟩ ⟨142,10⟩ ⟨12,-11⟩ 4) (.leaf ⟨1,0⟩ ⟨148,32⟩ ⟨17,-12⟩ 4)))
private theorem c_75 : checkTwoVarTree true (-573440) (860160) (16384) (8192) (-1015808) (180224) (32768) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitY3 t_74 t_75
private theorem c_76 : checkTwoVarTree true (-573440) (860160) (16384) (8192) (-1015808) (163840) (32768) (32768) t_76 = true := combine_splitY3 (by decide) c_74 c_75
private def t_77 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨162,44⟩ ⟨19,-12⟩ 3) (.leaf ⟨1,0⟩ ⟨146,48⟩ ⟨21,-12⟩ 4)) (.leaf ⟨1,0⟩ ⟨138,0⟩ ⟨9,-11⟩ 5)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨134,6⟩ ⟨16,-17⟩ 6) (.leaf ⟨0,0⟩ ⟨104,4⟩ ⟨21,-36⟩ 4)) (.leaf ⟨1,0⟩ ⟨156,8⟩ ⟨10,-10⟩ 4)))
private theorem c_77 : checkTwoVarTree true (-573440) (876544) (16384) (8192) (-1015808) (163840) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (-573440) (868352) (16384) (16384) (-1015808) (163840) (32768) (32768) t_78 = true := combine_splitY2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨136,16⟩ ⟨30,-57⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨128,-34⟩ ⟨-6,-65⟩ 3))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨144,6⟩ ⟨29,-58⟩ 4)))) .skip)
private theorem c_79 : checkTwoVarTree true (-540672) (860160) (16384) (8192) (-1032192) (147456) (16384) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨68,4⟩ ⟨13,-30⟩ 3) (.leaf ⟨0,0⟩ ⟨102,0⟩ ⟨16,-37⟩ 3)) (.leaf ⟨0,0⟩ ⟨36,5⟩ ⟨7,-15⟩ 7)) (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨140,12⟩ ⟨21,-61⟩ 5)) (.splitX3 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨136,4⟩ ⟨24,-59⟩ 4) (.leaf ⟨0,0⟩ ⟨144,20⟩ ⟨23,-61⟩ 3)))))
private theorem c_80 : checkTwoVarTree true (-540672) (876544) (16384) (8192) (-1032192) (147456) (16384) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitY2 t_79 t_80
private theorem c_81 : checkTwoVarTree true (-540672) (868352) (16384) (16384) (-1032192) (147456) (16384) (16384) t_81 = true := combine_splitY2 (by decide) c_79 c_80
private def t_82 : TwoVarTree := (.splitY2 (.leaf ⟨56,-20⟩ ⟨0,0⟩ ⟨0,1⟩ 5) (.splitX2 (.leaf ⟨1,0⟩ ⟨168,40⟩ ⟨13,-11⟩ 3) (.leaf ⟨1,0⟩ ⟨146,22⟩ ⟨9,-20⟩ 4)))
private theorem c_82 : checkTwoVarTree true (-540672) (868352) (16384) (16384) (-999424) (147456) (16384) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitX3 t_81 t_82
private theorem c_83 : checkTwoVarTree true (-540672) (868352) (16384) (16384) (-1015808) (147456) (32768) (16384) t_83 = true := combine_splitX3 (by decide) c_81 c_82
private def t_84 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨31,-57⟩ 4))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨136,16⟩ ⟨33,-56⟩ 3)))) .skip) (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨144,14⟩ ⟨29,-59⟩ 4) (.leaf ⟨0,0⟩ ⟨144,14⟩ ⟨31,-59⟩ 4)) (.splitY3 (.splitX3 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨128,16⟩ ⟨25,-58⟩ 3) (.leaf ⟨0,0⟩ ⟨144,12⟩ ⟨25,-60⟩ 3))) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨136,4⟩ ⟨27,-58⟩ 5)))))
private theorem c_84 : checkTwoVarTree true (-540672) (868352) (16384) (16384) (-1032192) (180224) (16384) (16384) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨27,2⟩ ⟨5,-9⟩ 4) (.leaf ⟨0,0⟩ ⟨110,6⟩ ⟨21,-35⟩ 4)) (.leaf ⟨1,0⟩ ⟨124,26⟩ ⟨11,-8⟩ 4)) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨144,14⟩ ⟨28,-59⟩ 5) (.leaf ⟨0,0⟩ ⟨56,6⟩ ⟨9,-19⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨142,-30⟩ ⟨13,-65⟩ 6) (.leaf ⟨0,0⟩ ⟨108,14⟩ ⟨19,-37⟩ 3))))
private theorem c_85 : checkTwoVarTree true (-540672) (860160) (16384) (8192) (-999424) (180224) (16384) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨180,38⟩ ⟨15,-20⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨128,28⟩ ⟨15,-13⟩ 3) (.leaf ⟨1,0⟩ ⟨118,16⟩ ⟨7,-6⟩ 3)))
private theorem c_86 : checkTwoVarTree true (-540672) (876544) (16384) (8192) (-999424) (180224) (16384) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitY2 t_85 t_86
private theorem c_87 : checkTwoVarTree true (-540672) (868352) (16384) (16384) (-999424) (180224) (16384) (16384) t_87 = true := combine_splitY2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := .splitX3 t_84 t_87
private theorem c_88 : checkTwoVarTree true (-540672) (868352) (16384) (16384) (-1015808) (180224) (32768) (16384) t_88 = true := combine_splitX3 (by decide) c_84 c_87
private def t_89 : TwoVarTree := .splitY3 t_83 t_88
private theorem c_89 : checkTwoVarTree true (-540672) (868352) (16384) (16384) (-1015808) (163840) (32768) (32768) t_89 = true := combine_splitY3 (by decide) c_83 c_88
private def t_90 : TwoVarTree := .splitX2 t_78 t_89
private theorem c_90 : checkTwoVarTree true (-557056) (868352) (32768) (16384) (-1015808) (163840) (32768) (32768) t_90 = true := combine_splitX2 (by decide) c_78 c_89
private def t_91 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨120,2⟩ ⟨0,0⟩ 4) (.leaf ⟨64,-2⟩ ⟨-1,-1⟩ ⟨0,1⟩ 1)) (.splitX3 (.leaf ⟨1,0⟩ ⟨142,0⟩ ⟨8,-11⟩ 4) (.leaf ⟨0,0⟩ ⟨57,0⟩ ⟨4,-6⟩ 2))) (.leaf ⟨1,0⟩ ⟨186,-16⟩ ⟨0,0⟩ 4)))
private theorem c_91 : checkTwoVarTree true (-557056) (868352) (32768) (16384) (-950272) (163840) (32768) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitX3 t_90 t_91
private theorem c_92 : checkTwoVarTree true (-557056) (868352) (32768) (16384) (-983040) (163840) (65536) (32768) t_92 = true := combine_splitX3 (by decide) c_90 c_91
private def t_93 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨33,103⟩ ⟨48,4⟩ 3) (.leaf ⟨0,0⟩ ⟨132,-6⟩ ⟨22,-61⟩ 5)) (.splitX2 (.leaf ⟨1,0⟩ ⟨152,8⟩ ⟨15,-18⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨25,-36⟩ 7))) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨75,162⟩ ⟨80,0⟩ 3) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨174,16⟩ ⟨22,-21⟩ 4) (.leaf ⟨0,0⟩ ⟨116,-4⟩ ⟨17,-38⟩ 7))))
private theorem c_93 : checkTwoVarTree true (-573440) (860160) (16384) (8192) (-1015808) (229376) (32768) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨144,2⟩ ⟨18,-20⟩ 4) (.leaf ⟨1,0⟩ ⟨172,48⟩ ⟨29,-18⟩ 3)) (.leaf ⟨1,0⟩ ⟨164,8⟩ ⟨14,-13⟩ 6)) (.splitX3 (.leaf ⟨1,0⟩ ⟨206,40⟩ ⟨34,-30⟩ 4) (.splitX2 (.leaf ⟨1,0⟩ ⟨168,0⟩ ⟨10,-10⟩ 3) (.leaf ⟨1,0⟩ ⟨138,0⟩ ⟨14,-13⟩ 5))))
private theorem c_94 : checkTwoVarTree true (-573440) (876544) (16384) (8192) (-1015808) (229376) (32768) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitY2 t_93 t_94
private theorem c_95 : checkTwoVarTree true (-573440) (868352) (16384) (16384) (-1015808) (229376) (32768) (32768) t_95 = true := combine_splitY2 (by decide) c_93 c_94
private def t_96 : TwoVarTree := (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨154,48⟩ ⟨27,-21⟩ 4) (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨140,2⟩ ⟨29,-58⟩ 4)) .skip)))
private theorem c_96 : checkTwoVarTree true (-540672) (868352) (16384) (16384) (-1032192) (212992) (16384) (16384) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨110,6⟩ ⟨22,-35⟩ 5) (.leaf ⟨0,0⟩ ⟨104,12⟩ ⟨23,-34⟩ 5)) (.leaf ⟨1,0⟩ ⟨132,24⟩ ⟨18,-15⟩ 4)) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨134,20⟩ ⟨31,-56⟩ 6) (.leaf ⟨0,0⟩ ⟨112,8⟩ ⟨20,-37⟩ 3)) (.splitX3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨132,-44⟩ ⟨0,-65⟩ 3)) (.leaf ⟨1,0⟩ ⟨124,16⟩ ⟨15,-18⟩ 3))))
private theorem c_97 : checkTwoVarTree true (-540672) (860160) (16384) (8192) (-999424) (212992) (16384) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨146,16⟩ ⟨14,-20⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨148,50⟩ ⟨22,-14⟩ 3) (.leaf ⟨1,0⟩ ⟨132,20⟩ ⟨16,-13⟩ 3)))
private theorem c_98 : checkTwoVarTree true (-540672) (876544) (16384) (8192) (-999424) (212992) (16384) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitY2 t_97 t_98
private theorem c_99 : checkTwoVarTree true (-540672) (868352) (16384) (16384) (-999424) (212992) (16384) (16384) t_99 = true := combine_splitY2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := .splitX3 t_96 t_99
private theorem c_100 : checkTwoVarTree true (-540672) (868352) (16384) (16384) (-1015808) (212992) (32768) (16384) t_100 = true := combine_splitX3 (by decide) c_96 c_99
private def t_101 : TwoVarTree := (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨99,181⟩ ⟨96,-4⟩ 3) .skip))
private theorem c_101 : checkTwoVarTree true (-540672) (868352) (16384) (16384) (-1032192) (245760) (16384) (16384) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨156,52⟩ ⟨27,-17⟩ 5) (.splitX3 (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨22,-61⟩ 3) (.leaf ⟨1,0⟩ ⟨124,2⟩ ⟨16,-16⟩ 4))) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨126,16⟩ ⟨16,-19⟩ 4)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨126,16⟩ ⟨18,-18⟩ 4))))
private theorem c_102 : checkTwoVarTree true (-540672) (860160) (16384) (8192) (-999424) (245760) (16384) (16384) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨152,20⟩ ⟨19,-19⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨148,40⟩ ⟨21,-19⟩ 3) (.leaf ⟨1,0⟩ ⟨122,16⟩ ⟨18,-18⟩ 4)) (.leaf ⟨1,0⟩ ⟨118,10⟩ ⟨15,-14⟩ 5)))
private theorem c_103 : checkTwoVarTree true (-540672) (876544) (16384) (8192) (-999424) (245760) (16384) (16384) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitY2 t_102 t_103
private theorem c_104 : checkTwoVarTree true (-540672) (868352) (16384) (16384) (-999424) (245760) (16384) (16384) t_104 = true := combine_splitY2 (by decide) c_102 c_103
private def t_105 : TwoVarTree := .splitX3 t_101 t_104
private theorem c_105 : checkTwoVarTree true (-540672) (868352) (16384) (16384) (-1015808) (245760) (32768) (16384) t_105 = true := combine_splitX3 (by decide) c_101 c_104
private def t_106 : TwoVarTree := .splitY3 t_100 t_105
private theorem c_106 : checkTwoVarTree true (-540672) (868352) (16384) (16384) (-1015808) (229376) (32768) (32768) t_106 = true := combine_splitY3 (by decide) c_100 c_105
private def t_107 : TwoVarTree := .splitX2 t_95 t_106
private theorem c_107 : checkTwoVarTree true (-557056) (868352) (32768) (16384) (-1015808) (229376) (32768) (32768) t_107 = true := combine_splitX2 (by decide) c_95 c_106
private def t_108 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨102,0⟩ ⟨8,-11⟩ 4)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨96,8⟩ ⟨13,-22⟩ 5) (.leaf ⟨0,0⟩ ⟨104,-6⟩ ⟨7,-12⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨158,0⟩ ⟨14,-13⟩ 3) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨11,-14⟩ 4)) (.leaf ⟨0,0⟩ ⟨88,0⟩ ⟨7,-11⟩ 2))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6)))
private theorem c_108 : checkTwoVarTree true (-557056) (868352) (32768) (16384) (-950272) (229376) (32768) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitX3 t_107 t_108
private theorem c_109 : checkTwoVarTree true (-557056) (868352) (32768) (16384) (-983040) (229376) (65536) (32768) t_109 = true := combine_splitX3 (by decide) c_107 c_108
private def t_110 : TwoVarTree := .splitY3 t_92 t_109
private theorem c_110 : checkTwoVarTree true (-557056) (868352) (32768) (16384) (-983040) (196608) (65536) (65536) t_110 = true := combine_splitY3 (by decide) c_92 c_109
private def t_111 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨148,18⟩ ⟨10,-10⟩ 8) (.leaf ⟨1,0⟩ ⟨188,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨44,4⟩ ⟨7,-13⟩ 3) (.leaf ⟨1,0⟩ ⟨188,0⟩ ⟨0,0⟩ 3))) .skip)
private theorem c_111 : checkTwoVarTree true (-573440) (901120) (16384) (16384) (-1015808) (163840) (32768) (32768) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨15,-39⟩ 4) (.leaf ⟨1,0⟩ ⟨138,48⟩ ⟨8,-5⟩ 6)) (.leaf ⟨1,0⟩ ⟨198,36⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨144,22⟩ ⟨16,-17⟩ 3) (.leaf ⟨0,0⟩ ⟨92,4⟩ ⟨14,-37⟩ 5)) (.leaf ⟨1,0⟩ ⟨162,8⟩ ⟨6,-11⟩ 5)))
private theorem c_112 : checkTwoVarTree true (-540672) (892928) (16384) (8192) (-1015808) (163840) (32768) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨158,22⟩ ⟨10,-11⟩ 3)) (.leaf ⟨1,0⟩ ⟨158,-16⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,10⟩ ⟨15,-41⟩ 5) (.leaf ⟨1,0⟩ ⟨172,-14⟩ ⟨0,0⟩ 3)))
private theorem c_113 : checkTwoVarTree true (-540672) (909312) (16384) (8192) (-1015808) (163840) (32768) (32768) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitY2 t_112 t_113
private theorem c_114 : checkTwoVarTree true (-540672) (901120) (16384) (16384) (-1015808) (163840) (32768) (32768) t_114 = true := combine_splitY2 (by decide) c_112 c_113
private def t_115 : TwoVarTree := .splitX2 t_111 t_114
private theorem c_115 : checkTwoVarTree true (-557056) (901120) (32768) (16384) (-1015808) (163840) (32768) (32768) t_115 = true := combine_splitX2 (by decide) c_111 c_114
private def t_116 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-15⟩ 3) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_116 : checkTwoVarTree true (-557056) (901120) (32768) (16384) (-950272) (163840) (32768) (32768) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := .splitX3 t_115 t_116
private theorem c_117 : checkTwoVarTree true (-557056) (901120) (32768) (16384) (-983040) (163840) (65536) (32768) t_117 = true := combine_splitX3 (by decide) c_115 c_116
private def t_118 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨140,0⟩ ⟨23,-38⟩ 3) (.leaf ⟨1,0⟩ ⟨154,-16⟩ ⟨8,-11⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨182,0⟩ ⟨22,-22⟩ 3) (.leaf ⟨1,0⟩ ⟨156,-16⟩ ⟨10,-11⟩ 4))) .skip)
private theorem c_118 : checkTwoVarTree true (-573440) (901120) (16384) (16384) (-1015808) (229376) (32768) (32768) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨162,26⟩ ⟨21,-20⟩ 3) (.leaf ⟨1,0⟩ ⟨140,24⟩ ⟨19,-20⟩ 4)) (.leaf ⟨1,0⟩ ⟨174,16⟩ ⟨14,-15⟩ 5)) (.splitX3 (.leaf ⟨0,0⟩ ⟨48,5⟩ ⟨10,-18⟩ 7) (.splitX2 (.leaf ⟨1,0⟩ ⟨164,4⟩ ⟨15,-17⟩ 3) (.leaf ⟨1,0⟩ ⟨172,20⟩ ⟨17,-21⟩ 3))))
private theorem c_119 : checkTwoVarTree true (-540672) (892928) (16384) (8192) (-1015808) (229376) (32768) (32768) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨164,8⟩ ⟨14,-15⟩ 4) (.leaf ⟨1,0⟩ ⟨194,-8⟩ ⟨0,0⟩ 4)) (.splitX3 (.leaf ⟨1,0⟩ ⟨152,0⟩ ⟨9,-11⟩ 5) (.leaf ⟨1,0⟩ ⟨212,-4⟩ ⟨10,-11⟩ 4)))
private theorem c_120 : checkTwoVarTree true (-540672) (909312) (16384) (8192) (-1015808) (229376) (32768) (32768) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := .splitY2 t_119 t_120
private theorem c_121 : checkTwoVarTree true (-540672) (901120) (16384) (16384) (-1015808) (229376) (32768) (32768) t_121 = true := combine_splitY2 (by decide) c_119 c_120
private def t_122 : TwoVarTree := .splitX2 t_118 t_121
private theorem c_122 : checkTwoVarTree true (-557056) (901120) (32768) (16384) (-1015808) (229376) (32768) (32768) t_122 = true := combine_splitX2 (by decide) c_118 c_121
private def t_123 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨2,-15⟩ 4) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_123 : checkTwoVarTree true (-557056) (901120) (32768) (16384) (-950272) (229376) (32768) (32768) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := .splitX3 t_122 t_123
private theorem c_124 : checkTwoVarTree true (-557056) (901120) (32768) (16384) (-983040) (229376) (65536) (32768) t_124 = true := combine_splitX3 (by decide) c_122 c_123
private def t_125 : TwoVarTree := .splitY3 t_117 t_124
private theorem c_125 : checkTwoVarTree true (-557056) (901120) (32768) (16384) (-983040) (196608) (65536) (65536) t_125 = true := combine_splitY3 (by decide) c_117 c_124
private def t_126 : TwoVarTree := .splitY2 t_110 t_125
private theorem c_126 : checkTwoVarTree true (-557056) (884736) (32768) (32768) (-983040) (196608) (65536) (65536) t_126 = true := combine_splitY2 (by decide) c_110 c_125
private def t_127 : TwoVarTree := .splitX2 t_73 t_126
private theorem c_127 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (-983040) (196608) (65536) (65536) t_127 = true := combine_splitX2 (by decide) c_73 c_126
private def t_128 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_128 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (-851968) (196608) (65536) (65536) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := .splitX3 t_127 t_128
private theorem c_129 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (-917504) (196608) (131072) (65536) t_129 = true := combine_splitX3 (by decide) c_127 c_128
private def t_130 : TwoVarTree := .splitY3 t_68 t_129
private theorem c_130 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (-917504) (131072) (131072) (131072) t_130 = true := combine_splitY3 (by decide) c_68 c_129

def s3_tree_52 : TwoVarTree := t_130
theorem s3_cert_52 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (-917504) (131072) (131072) (131072) s3_tree_52 = true := c_130

end DualSmale
