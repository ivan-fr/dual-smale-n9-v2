import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (-983040) (589824) (65536) (65536) (65536) (950272) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨92,4⟩ ⟨15,159⟩ 3) (.leaf ⟨0,0⟩ ⟨10,-63⟩ ⟨148,-4⟩ 8)) (.splitX2 (.leaf ⟨0,0⟩ ⟨100,0⟩ ⟨33,145⟩ 3) (.leaf ⟨0,0⟩ ⟨13,-60⟩ ⟨120,2⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨4,-31⟩ ⟨64,0⟩ 4) (.leaf ⟨1,1⟩ ⟨4,-5⟩ ⟨182,34⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨21,-75⟩ ⟨136,4⟩ 3) (.leaf ⟨0,0⟩ ⟨13,-62⟩ ⟨146,16⟩ 5))))
private theorem c_1 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (16384) (933888) (16384) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨15,-77⟩ ⟨144,8⟩ 4) (.leaf ⟨1,1⟩ ⟨3,-3⟩ ⟨154,22⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨40,0⟩ ⟨11,63⟩ 3) (.leaf ⟨0,0⟩ ⟨4,-61⟩ ⟨128,-12⟩ 4))) (.splitY2 (.leaf ⟨1,1⟩ ⟨2,-3⟩ ⟨126,-6⟩ 7) (.splitX2 (.leaf ⟨0,0⟩ ⟨9,-38⟩ ⟨74,2⟩ 4) (.leaf ⟨1,1⟩ ⟨2,-3⟩ ⟨134,-6⟩ 4))))
private theorem c_2 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (49152) (933888) (16384) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (32768) (933888) (32768) (16384) t_3 = true := combine_splitX3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,2⟩ ⟨1,-3⟩ ⟨124,0⟩ 4) (.leaf ⟨1,2⟩ ⟨1,-1⟩ ⟨128,0⟩ 3)) (.leaf ⟨1,1⟩ ⟨3,-3⟩ ⟨210,40⟩ 4)) (.splitX2 (.leaf ⟨1,1⟩ ⟨7,-6⟩ ⟨192,72⟩ 4) (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 6))) (.splitY2 (.leaf ⟨1,1⟩ ⟨3,-3⟩ ⟨214,32⟩ 6) (.splitX2 (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨64,0⟩ 4) (.leaf ⟨1,1⟩ ⟨2,-3⟩ ⟨218,34⟩ 4))))
private theorem c_4 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (16384) (933888) (16384) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨2,-4⟩ ⟨154,-18⟩ 3) (.leaf ⟨1,2⟩ ⟨1,-1⟩ ⟨126,-6⟩ 3)) (.leafQ3 3)) (.splitX2 (.splitX3 (.leaf ⟨1,2⟩ ⟨1,-1⟩ ⟨144,0⟩ 4) (.leaf ⟨1,2⟩ ⟨1,-2⟩ ⟨134,-6⟩ 3)) (.leaf ⟨1,2⟩ ⟨1,-2⟩ ⟨146,-6⟩ 6)))
private theorem c_5 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (49152) (925696) (16384) (8192) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨218,54⟩ 4) (.leaf ⟨1,1⟩ ⟨-1,-8⟩ ⟨180,-48⟩ 4)) (.leaf ⟨1,1⟩ ⟨2,-3⟩ ⟨154,6⟩ 4))
private theorem c_6 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (49152) (942080) (16384) (8192) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY3 t_5 t_6
private theorem c_7 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (49152) (933888) (16384) (16384) t_7 = true := combine_splitY3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitX3 t_4 t_7
private theorem c_8 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (32768) (933888) (32768) (16384) t_8 = true := combine_splitX3 (by decide) c_4 c_7
private def t_9 : TwoVarTree := .splitX2 t_3 t_8
private theorem c_9 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (32768) (933888) (32768) (16384) t_9 = true := combine_splitX2 (by decide) c_3 c_8
private def t_10 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨33,158⟩ 3) (.leaf ⟨0,0⟩ ⟨8,-30⟩ ⟨62,5⟩ 4))) .skip) (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨23,-77⟩ ⟨144,16⟩ 3) (.leaf ⟨0,0⟩ ⟨2,-21⟩ ⟨44,0⟩ 4))) .skip))
private theorem c_10 : checkTwoVarTree true (-884736) (622592) (32768) (32768) (32768) (933888) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨9,-30⟩ ⟨72,2⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨14,-37⟩ ⟨126,2⟩ 3) (.leaf ⟨1,2⟩ ⟨1,-2⟩ ⟨148,0⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨12,-29⟩ ⟨60,2⟩ 3) (.leaf ⟨0,0⟩ ⟨7,-60⟩ ⟨152,-16⟩ 4)))
private theorem c_11 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (16384) (925696) (16384) (8192) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨11,-9⟩ ⟨212,68⟩ 4) (.leafQ3 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨21,-60⟩ ⟨144,4⟩ 4) (.leaf ⟨0,0⟩ ⟨14,-37⟩ ⟨124,2⟩ 7)))
private theorem c_12 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (16384) (942080) (16384) (8192) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY3 t_11 t_12
private theorem c_13 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (16384) (933888) (16384) (16384) t_13 = true := combine_splitY3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,2⟩ ⟨1,-2⟩ ⟨128,0⟩ 3) (.leaf ⟨1,2⟩ ⟨2,-3⟩ ⟨134,-6⟩ 4)) (.splitX3 (.leaf ⟨1,2⟩ ⟨1,-2⟩ ⟨184,0⟩ 4) (.leaf ⟨1,2⟩ ⟨1,-2⟩ ⟨146,-6⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨6,-61⟩ ⟨128,-22⟩ 4) (.leaf ⟨1,1⟩ ⟨2,-5⟩ ⟨134,-26⟩ 7)))
private theorem c_14 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (49152) (925696) (16384) (8192) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨5,-7⟩ ⟨184,12⟩ 4) (.leaf ⟨1,1⟩ ⟨5,-6⟩ ⟨214,16⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨11,-47⟩ ⟨120,-4⟩ 5) (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 4)))
private theorem c_15 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (49152) (942080) (16384) (8192) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY3 t_14 t_15
private theorem c_16 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (49152) (933888) (16384) (16384) t_16 = true := combine_splitY3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitX3 t_13 t_16
private theorem c_17 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (32768) (933888) (32768) (16384) t_17 = true := combine_splitX3 (by decide) c_13 c_16
private def t_18 : TwoVarTree := .splitX2 t_10 t_17
private theorem c_18 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (32768) (933888) (32768) (16384) t_18 = true := combine_splitX2 (by decide) c_10 c_17
private def t_19 : TwoVarTree := .splitY2 t_9 t_18
private theorem c_19 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (32768) (933888) (32768) (16384) t_19 = true := combine_splitY2 (by decide) c_9 c_18
private def t_20 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨13,-48⟩ ⟨120,8⟩ 8) (.leaf ⟨1,2⟩ ⟨1,-1⟩ ⟨144,0⟩ 8)) (.splitX2 (.leaf ⟨0,0⟩ ⟨14,-61⟩ ⟨128,0⟩ 4) (.leaf ⟨1,1⟩ ⟨0,-3⟩ ⟨152,-20⟩ 6))) (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨3,-6⟩ ⟨166,-6⟩ 4) (.leaf ⟨1,2⟩ ⟨1,-1⟩ ⟨180,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨8,-11⟩ ⟨184,28⟩ 5)))
private theorem c_20 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (16384) (966656) (16384) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨138,-6⟩ 5) (.splitX2 (.leaf ⟨1,1⟩ ⟨2,-5⟩ ⟨134,-6⟩ 4) (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.splitY2 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨182,-4⟩ 6) (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 5)))
private theorem c_21 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (49152) (966656) (16384) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (32768) (966656) (32768) (16384) t_22 = true := combine_splitX3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.leaf ⟨1,1⟩ ⟨6,-5⟩ ⟨218,44⟩ 4)) (.leafQ3 5)) (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨2,-3⟩ ⟨216,-14⟩ 5) (.leaf ⟨1,1⟩ ⟨2,-3⟩ ⟨204,-12⟩ 6)) (.leaf ⟨1,1⟩ ⟨2,-3⟩ ⟨218,18⟩ 4)))
private theorem c_23 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (32768) (966656) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (32768) (966656) (32768) (16384) t_24 = true := combine_splitX2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨-1,-62⟩ ⟨144,-32⟩ 4)) .skip) (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨5,-11⟩ ⟨154,-26⟩ 3)) .skip)) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) .skip) (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨64,0⟩ 6)))
private theorem c_25 : checkTwoVarTree true (-884736) (622592) (32768) (32768) (32768) (966656) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨182,-6⟩ 6) (.splitX2 (.leaf ⟨1,1⟩ ⟨13,-11⟩ ⟨218,62⟩ 4) (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨202,-6⟩ 4))) (.leaf ⟨1,1⟩ ⟨4,-7⟩ ⟨154,-26⟩ 8)) (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨5,-6⟩ ⟨218,12⟩ 6) (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitY2 (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,1⟩ ⟨3,-6⟩ ⟨202,-26⟩ 7))))
private theorem c_26 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (32768) (966656) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX2 t_25 t_26
private theorem c_27 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (32768) (966656) (32768) (16384) t_27 = true := combine_splitX2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitY2 t_24 t_27
private theorem c_28 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (32768) (966656) (32768) (16384) t_28 = true := combine_splitY2 (by decide) c_24 c_27
private def t_29 : TwoVarTree := .splitY3 t_19 t_28
private theorem c_29 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (32768) (950272) (32768) (32768) t_29 = true := combine_splitY3 (by decide) c_19 c_28
private def t_30 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨8,0⟩ ⟨0,15⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨5,-32⟩ ⟨80,8⟩ 3) (.leaf ⟨1,1⟩ ⟨1,-7⟩ ⟨164,0⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨104,0⟩ ⟨24,169⟩ 3) (.leaf ⟨0,0⟩ ⟨11,-62⟩ ⟨136,8⟩ 5))) (.splitY2 (.leaf ⟨1,1⟩ ⟨5,-7⟩ ⟨188,48⟩ 7) (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨78,-6⟩ 8)))
private theorem c_30 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (81920) (933888) (16384) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨-3,-62⟩ ⟨128,-2⟩ 4) (.splitX3 (.leaf ⟨1,2⟩ ⟨0,-8⟩ ⟨172,-16⟩ 3) (.leaf ⟨0,0⟩ ⟨4,-20⟩ ⟨59,8⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨9,176⟩ 4) (.splitX3 (.leaf ⟨2,4⟩ ⟨0,-1⟩ ⟨106,-28⟩ 6) (.leaf ⟨0,1⟩ ⟨13,-33⟩ ⟨138,46⟩ 3))))
private theorem c_31 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (114688) (925696) (16384) (8192) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨2,5⟩ ⟨0,-1⟩ ⟨138,-24⟩ 4) (.leaf ⟨0,1⟩ ⟨7,-31⟩ ⟨136,48⟩ 3)) (.leafQ3 6)) (.splitX2 (.leaf ⟨0,0⟩ ⟨-1,-63⟩ ⟨136,-16⟩ 5) (.splitX3 (.leaf ⟨1,1⟩ ⟨1,-8⟩ ⟨180,2⟩ 3) (.leaf ⟨0,0⟩ ⟨5,-20⟩ ⟨56,16⟩ 3))))
private theorem c_32 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (114688) (942080) (16384) (8192) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY3 t_31 t_32
private theorem c_33 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (114688) (933888) (16384) (16384) t_33 = true := combine_splitY3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitX3 t_30 t_33
private theorem c_34 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (98304) (933888) (32768) (16384) t_34 = true := combine_splitX3 (by decide) c_30 c_33
private def t_35 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨2,-3⟩ ⟨204,64⟩ 6) (.splitX2 (.splitX3 (.leaf ⟨1,4⟩ ⟨0,-1⟩ ⟨120,0⟩ 7) (.leaf ⟨0,0⟩ ⟨2,-13⟩ ⟨40,4⟩ 4)) (.leaf ⟨1,1⟩ ⟨3,-2⟩ ⟨206,68⟩ 4))) (.splitY2 (.leafQ3 4) (.leaf ⟨1,1⟩ ⟨3,-3⟩ ⟨216,58⟩ 5)))
private theorem c_35 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (81920) (933888) (16384) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 6) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨3,-40⟩ ⟨136,0⟩ 4) (.leaf ⟨0,0⟩ ⟨-5,-40⟩ ⟨136,-28⟩ 4)) (.leafQ3 3))) (.splitY2 (.leafQ3 3) (.splitX2 (.leaf ⟨1,1⟩ ⟨1,-7⟩ ⟨176,-32⟩ 4) (.leafQ3 2))))
private theorem c_36 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (114688) (933888) (16384) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX3 t_35 t_36
private theorem c_37 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (98304) (933888) (32768) (16384) t_37 = true := combine_splitX3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .splitX2 t_34 t_37
private theorem c_38 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (98304) (933888) (32768) (16384) t_38 = true := combine_splitX2 (by decide) c_34 c_37
private def t_39 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨1,1⟩ ⟨9,-20⟩ ⟨188,40⟩ 4) (.leaf ⟨0,0⟩ ⟨7,-31⟩ ⟨68,10⟩ 4))) .skip) (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨3,-62⟩ ⟨128,-2⟩ 4) (.leaf ⟨3,6⟩ ⟨1,-2⟩ ⟨218,-46⟩ 6))) .skip))
private theorem c_39 : checkTwoVarTree true (-884736) (622592) (32768) (32768) (98304) (933888) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨78,-6⟩ 3) (.leaf ⟨0,0⟩ ⟨13,-47⟩ ⟨126,12⟩ 3)) (.splitX3 (.leaf ⟨1,4⟩ ⟨1,-1⟩ ⟨144,0⟩ 4) (.leaf ⟨3,9⟩ ⟨0,0⟩ ⟨128,0⟩ 3))) (.splitX2 (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨78,-6⟩ 5) (.leaf ⟨1,1⟩ ⟨8,-9⟩ ⟨204,60⟩ 4)))
private theorem c_40 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (81920) (925696) (16384) (8192) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,1⟩ ⟨7,-6⟩ ⟨206,64⟩ 3) (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨122,-14⟩ 3)) (.leaf ⟨1,1⟩ ⟨1,-3⟩ ⟨154,-26⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨3,-62⟩ ⟨150,-24⟩ 5) (.splitX3 (.leaf ⟨1,5⟩ ⟨1,-1⟩ ⟨174,0⟩ 6) (.leaf ⟨1,4⟩ ⟨0,-1⟩ ⟨146,-10⟩ 4))))
private theorem c_41 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (81920) (942080) (16384) (8192) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (81920) (933888) (16384) (16384) t_42 = true := combine_splitY3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,1⟩ ⟨5,-7⟩ ⟨184,36⟩ 3) (.leaf ⟨4,8⟩ ⟨-1,-3⟩ ⟨212,-72⟩ 6)) (.leafQ3 5)) (.splitX2 (.leaf ⟨3,6⟩ ⟨1,-2⟩ ⟨218,-42⟩ 8) (.leaf ⟨3,8⟩ ⟨0,0⟩ ⟨128,0⟩ 7))) (.splitY2 (.leaf ⟨1,1⟩ ⟨3,-3⟩ ⟨200,20⟩ 6) (.splitX2 (.leaf ⟨1,1⟩ ⟨1,-5⟩ ⟨146,-32⟩ 5) (.leaf ⟨3,8⟩ ⟨1,-1⟩ ⟨184,-32⟩ 6))))
private theorem c_43 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (114688) (933888) (16384) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX3 t_42 t_43
private theorem c_44 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (98304) (933888) (32768) (16384) t_44 = true := combine_splitX3 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitX2 t_39 t_44
private theorem c_45 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (98304) (933888) (32768) (16384) t_45 = true := combine_splitX2 (by decide) c_39 c_44
private def t_46 : TwoVarTree := .splitY2 t_38 t_45
private theorem c_46 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (98304) (933888) (32768) (16384) t_46 = true := combine_splitY2 (by decide) c_38 c_45
private def t_47 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨5,-7⟩ ⟨196,48⟩ 4) (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨122,-14⟩ 4)) (.leaf ⟨1,1⟩ ⟨5,-7⟩ ⟨198,54⟩ 6)) (.splitY2 (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨152,-14⟩ 6) (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨142,-14⟩ 8)))
private theorem c_47 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (81920) (966656) (16384) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨0,-20⟩ ⟨59,-1⟩ 3) (.leaf ⟨0,2⟩ ⟨0,-1⟩ ⟨93,17⟩ 3)) (.leafQ3 3)) (.splitX2 (.leaf ⟨3,7⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨3,8⟩ ⟨0,0⟩ ⟨128,0⟩ 5)))
private theorem c_48 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (114688) (958464) (16384) (8192) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨3,7⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨0,1⟩ ⟨4,-14⟩ ⟨144,50⟩ 5)) (.splitX2 (.leaf ⟨3,7⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,1⟩ ⟨1,-7⟩ ⟨194,-32⟩ 4)))
private theorem c_49 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (114688) (974848) (16384) (8192) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (114688) (966656) (16384) (16384) t_50 = true := combine_splitY3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitX3 t_47 t_50
private theorem c_51 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (98304) (966656) (32768) (16384) t_51 = true := combine_splitX3 (by decide) c_47 c_50
private def t_52 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨114,-22⟩ 5) (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨114,-22⟩ 6)) (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨218,24⟩ 4)) (.splitY3 (.leaf ⟨1,1⟩ ⟨3,-3⟩ ⟨218,48⟩ 5) (.leafQ3 3)))
private theorem c_52 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (98304) (966656) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX2 t_51 t_52
private theorem c_53 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (98304) (966656) (32768) (16384) t_53 = true := combine_splitX2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨5,-6⟩ ⟨196,24⟩ 4)) .skip) (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨3,-5⟩ ⟨202,-6⟩ 4)) .skip)) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨3,-7⟩ ⟨186,0⟩ 4)) .skip) (.splitY2 (.leaf ⟨1,0⟩ ⟨3,-8⟩ ⟨156,-12⟩ 4) .skip)))
private theorem c_54 : checkTwoVarTree true (-884736) (622592) (32768) (32768) (98304) (966656) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨146,-18⟩ 6) (.splitX2 (.splitX3 (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨192,-4⟩ 3) (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨154,-14⟩ 3)) (.leafQ3 4))) (.leaf ⟨1,1⟩ ⟨1,-3⟩ ⟨174,-22⟩ 5)) (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨1,-3⟩ ⟨216,2⟩ 5) (.leaf ⟨3,8⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) (.leaf ⟨1,1⟩ ⟨2,-3⟩ ⟨218,14⟩ 5)))
private theorem c_55 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (98304) (966656) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitX2 t_54 t_55
private theorem c_56 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (98304) (966656) (32768) (16384) t_56 = true := combine_splitX2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .splitY2 t_53 t_56
private theorem c_57 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (98304) (966656) (32768) (16384) t_57 = true := combine_splitY2 (by decide) c_53 c_56
private def t_58 : TwoVarTree := .splitY3 t_46 t_57
private theorem c_58 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (98304) (950272) (32768) (32768) t_58 = true := combine_splitY3 (by decide) c_46 c_57
private def t_59 : TwoVarTree := .splitX3 t_29 t_58
private theorem c_59 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (65536) (950272) (65536) (32768) t_59 = true := combine_splitX3 (by decide) c_29 c_58
private def t_60 : TwoVarTree := .splitX2 t_0 t_59
private theorem c_60 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (65536) (950272) (65536) (32768) t_60 = true := combine_splitX2 (by decide) c_0 c_59
private def t_61 : TwoVarTree := .skip
private theorem c_61 : checkTwoVarTree true (-983040) (589824) (65536) (65536) (65536) (1015808) (65536) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨182,-6⟩ 5) (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨182,-6⟩ 5)) (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨186,-14⟩ 5)) (.splitY3 (.leaf ⟨1,2⟩ ⟨3,-4⟩ ⟨182,22⟩ 4) (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 5))) (.splitX3 (.leafQ3 4) (.leafQ3 4)))
private theorem c_62 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (32768) (999424) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨182,-6⟩ 7) .skip) (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) (.splitY3 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨210,-22⟩ 6) (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨218,-30⟩ 5)) (.splitY3 (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,1⟩ ⟨5,-5⟩ ⟨218,6⟩ 4))))
private theorem c_63 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (32768) (999424) (32768) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitY2 t_62 t_63
private theorem c_64 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (32768) (999424) (32768) (16384) t_64 = true := combine_splitY2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨194,-22⟩ 4) (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,2⟩ ⟨2,-2⟩ ⟨218,6⟩ 3))) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_65 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (32768) (1032192) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitY3 (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,1⟩ ⟨2,-5⟩ ⟨212,-60⟩ 6))) (.splitX3 (.leafQ3 4) (.leaf ⟨1,1⟩ ⟨5,-5⟩ ⟨218,22⟩ 7)))
private theorem c_66 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (32768) (1032192) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY2 t_65 t_66
private theorem c_67 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (32768) (1032192) (32768) (16384) t_67 = true := combine_splitY2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitY3 t_64 t_67
private theorem c_68 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (32768) (1015808) (32768) (32768) t_68 = true := combine_splitY3 (by decide) c_64 c_67
private def t_69 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨2,3⟩ ⟨0,-1⟩ ⟨198,-50⟩ 5) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨186,-34⟩ 5)) (.splitY3 (.splitY2 (.leafQ3 4) (.leaf ⟨1,0⟩ ⟨1,-7⟩ ⟨176,-32⟩ 4)) (.leaf ⟨2,7⟩ ⟨0,0⟩ ⟨128,0⟩ 6))) (.splitX3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_69 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (98304) (999424) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨208,-4⟩ 7) .skip) (.leaf ⟨1,1⟩ ⟨2,-4⟩ ⟨142,-12⟩ 3)) (.splitY3 (.splitY2 (.leaf ⟨1,5⟩ ⟨0,0⟩ ⟨128,0⟩ 5) .skip) (.leaf ⟨1,1⟩ ⟨1,-3⟩ ⟨208,-26⟩ 8)))
private theorem c_70 : checkTwoVarTree true (-884736) (622592) (32768) (32768) (98304) (999424) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leaf ⟨1,1⟩ ⟨3,-5⟩ ⟨218,-34⟩ 4)) (.leaf ⟨1,2⟩ ⟨1,-2⟩ ⟨218,-42⟩ 6)) (.splitY3 (.leafQ3 5) (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨154,-50⟩ 3)))
private theorem c_71 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (98304) (999424) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitX2 t_70 t_71
private theorem c_72 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (98304) (999424) (32768) (16384) t_72 = true := combine_splitX2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .splitY2 t_69 t_72
private theorem c_73 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (98304) (999424) (32768) (16384) t_73 = true := combine_splitY2 (by decide) c_69 c_72
private def t_74 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨206,-34⟩ 4) (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨154,-42⟩ 3)) (.leafQ3 6)) (.leafQ3 5))
private theorem c_74 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (98304) (1032192) (32768) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨4,-9⟩ ⟨198,4⟩ 4) (.leaf ⟨1,1⟩ ⟨2,-6⟩ ⟨218,-80⟩ 6)) (.splitY3 (.leaf ⟨1,0⟩ ⟨3,-7⟩ ⟨192,-32⟩ 4) (.splitY2 (.leaf ⟨0,1⟩ ⟨0,-1⟩ ⟨74,0⟩ 8) .skip))) (.splitX3 (.leaf ⟨1,1⟩ ⟨4,-4⟩ ⟨218,6⟩ 6) (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨154,-26⟩ 3)))
private theorem c_75 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (98304) (1032192) (32768) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitY2 t_74 t_75
private theorem c_76 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (98304) (1032192) (32768) (16384) t_76 = true := combine_splitY2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .splitY3 t_73 t_76
private theorem c_77 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (98304) (1015808) (32768) (32768) t_77 = true := combine_splitY3 (by decide) c_73 c_76
private def t_78 : TwoVarTree := .splitX3 t_68 t_77
private theorem c_78 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (65536) (1015808) (65536) (32768) t_78 = true := combine_splitX3 (by decide) c_68 c_77
private def t_79 : TwoVarTree := .splitX2 t_61 t_78
private theorem c_79 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (65536) (1015808) (65536) (32768) t_79 = true := combine_splitX2 (by decide) c_61 c_78
private def t_80 : TwoVarTree := .splitY3 t_60 t_79
private theorem c_80 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (65536) (983040) (65536) (65536) t_80 = true := combine_splitY3 (by decide) c_60 c_79
private def t_81 : TwoVarTree := .skip
private theorem c_81 : checkTwoVarTree true (-983040) (720896) (65536) (65536) (65536) (983040) (65536) (65536) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .skip
private theorem c_82 : checkTwoVarTree true (-884736) (688128) (32768) (32768) (32768) (950272) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.splitX2 .skip (.leaf ⟨2,3⟩ ⟨14,-20⟩ ⟨218,-6⟩ 4)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨2,-59⟩ ⟨144,-56⟩ 4))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨96,4⟩ ⟨65,166⟩ 3) (.leaf ⟨0,0⟩ ⟨7,-14⟩ ⟨34,2⟩ 3)))) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨15,-60⟩ ⟨146,-2⟩ 4)) (.leaf ⟨0,0⟩ ⟨94,0⟩ ⟨53,146⟩ 6)) (.splitY2 (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨64,0⟩ 5) (.leaf ⟨1,0⟩ ⟨17,-26⟩ ⟨186,24⟩ 6))))
private theorem c_83 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (32768) (933888) (32768) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨15,-14⟩ ⟨218,50⟩ 5) (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 5))) (.leaf ⟨1,1⟩ ⟨16,-14⟩ ⟨218,50⟩ 5)) (.splitY3 (.splitY2 (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨7,-12⟩ ⟨158,-20⟩ 4))) (.splitY2 (.leaf ⟨1,1⟩ ⟨3,-6⟩ ⟨166,-22⟩ 5) (.leaf ⟨1,1⟩ ⟨12,-13⟩ ⟨218,14⟩ 5))))
private theorem c_84 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (32768) (966656) (32768) (16384) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitY3 t_83 t_84
private theorem c_85 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (32768) (950272) (32768) (32768) t_85 = true := combine_splitY3 (by decide) c_83 c_84
private def t_86 : TwoVarTree := .splitX2 t_82 t_85
private theorem c_86 : checkTwoVarTree true (-851968) (688128) (65536) (32768) (32768) (950272) (32768) (32768) t_86 = true := combine_splitX2 (by decide) c_82 c_85
private def t_87 : TwoVarTree := .skip
private theorem c_87 : checkTwoVarTree true (-851968) (753664) (65536) (32768) (32768) (950272) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitY2 t_86 t_87
private theorem c_88 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (32768) (950272) (32768) (32768) t_88 = true := combine_splitY2 (by decide) c_86 c_87
private def t_89 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨5,-8⟩ ⟨164,-8⟩ 6)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨24,-65⟩ ⟨138,6⟩ 3))) (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨8,-9⟩ ⟨216,28⟩ 4)) (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨8,-12⟩ ⟨186,-2⟩ 4)))) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨13,-46⟩ ⟨120,20⟩ 8)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨15,-59⟩ ⟨128,0⟩ 4))) (.splitY2 (.leaf ⟨3,8⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.splitX2 .skip (.leaf ⟨1,4⟩ ⟨0,0⟩ ⟨64,0⟩ 5)))))) .skip)
private theorem c_89 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (98304) (933888) (32768) (16384) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨198,-20⟩ 5)) (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨2,-5⟩ ⟨192,-16⟩ 5))) (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨218,-32⟩ 4)) (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.splitY3 (.splitY2 (.leaf ⟨1,4⟩ ⟨0,0⟩ ⟨64,0⟩ 5) (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨11,-10⟩ ⟨218,72⟩ 3))) (.splitY2 (.leaf ⟨1,5⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,1⟩ ⟨11,-10⟩ ⟨218,68⟩ 4))))) .skip)
private theorem c_90 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (98304) (966656) (32768) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitY3 t_89 t_90
private theorem c_91 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (98304) (950272) (32768) (32768) t_91 = true := combine_splitY3 (by decide) c_89 c_90
private def t_92 : TwoVarTree := .splitX3 t_88 t_91
private theorem c_92 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (65536) (950272) (65536) (32768) t_92 = true := combine_splitX3 (by decide) c_88 c_91
private def t_93 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,1⟩ ⟨10,-13⟩ ⟨218,6⟩ 4)) (.splitY3 (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,1⟩ ⟨3,-6⟩ ⟨218,-34⟩ 6)))) .skip) (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨5,-9⟩ ⟨154,-30⟩ 3) (.leaf ⟨1,1⟩ ⟨2,-8⟩ ⟨204,-90⟩ 7)) (.splitY3 (.leaf ⟨1,1⟩ ⟨5,-9⟩ ⟨218,-22⟩ 4) (.leaf ⟨1,1⟩ ⟨2,-6⟩ ⟨196,-90⟩ 5)))) .skip))
private theorem c_93 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (32768) (1015808) (32768) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨1,5⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY2 (.leaf ⟨1,1⟩ ⟨6,-7⟩ ⟨218,32⟩ 3) (.leaf ⟨0,1⟩ ⟨7,-4⟩ ⟨146,86⟩ 5))))) .skip)
private theorem c_94 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (98304) (999424) (32768) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨218,-58⟩ 5) (.leaf ⟨1,1⟩ ⟨5,-7⟩ ⟨218,-10⟩ 3)) (.splitY3 (.leafQ3 6) (.leaf ⟨1,1⟩ ⟨3,-6⟩ ⟨218,-42⟩ 3)))) .skip)
private theorem c_95 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (98304) (1032192) (32768) (16384) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitY3 t_94 t_95
private theorem c_96 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (98304) (1015808) (32768) (32768) t_96 = true := combine_splitY3 (by decide) c_94 c_95
private def t_97 : TwoVarTree := .splitX3 t_93 t_96
private theorem c_97 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (65536) (1015808) (65536) (32768) t_97 = true := combine_splitX3 (by decide) c_93 c_96
private def t_98 : TwoVarTree := .splitY3 t_92 t_97
private theorem c_98 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (65536) (983040) (65536) (65536) t_98 = true := combine_splitY3 (by decide) c_92 c_97
private def t_99 : TwoVarTree := .splitX2 t_81 t_98
private theorem c_99 : checkTwoVarTree true (-917504) (720896) (131072) (65536) (65536) (983040) (65536) (65536) t_99 = true := combine_splitX2 (by decide) c_81 c_98
private def t_100 : TwoVarTree := .splitY2 t_80 t_99
private theorem c_100 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (65536) (983040) (65536) (65536) t_100 = true := combine_splitY2 (by decide) c_80 c_99

def s3_tree_120 : TwoVarTree := t_100
theorem s3_cert_120 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (65536) (983040) (65536) (65536) s3_tree_120 = true := c_100

end DualSmale
