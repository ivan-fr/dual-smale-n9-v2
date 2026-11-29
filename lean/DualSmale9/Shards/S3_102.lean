import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (-983040) (589824) (65536) (65536) (-65536) (950272) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitX2 (.leaf ⟨0,0⟩ ⟨38,-85⟩ ⟨136,0⟩ 3) (.leaf ⟨1,0⟩ ⟨17,-26⟩ ⟨196,8⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5))
private theorem c_1 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (-114688) (933888) (16384) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨21,-86⟩ ⟨144,-8⟩ 3) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨64,0⟩ 6)) (.splitX2 (.leaf ⟨0,0⟩ ⟨33,-83⟩ ⟨128,0⟩ 3) (.leaf ⟨1,0⟩ ⟨8,-27⟩ ⟨184,-30⟩ 4))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)))
private theorem c_2 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (-81920) (933888) (16384) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (-98304) (933888) (32768) (16384) t_3 = true := combine_splitX3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,1⟩ ⟨3,-6⟩ ⟨138,0⟩ 4) (.leaf ⟨1,1⟩ ⟨5,-6⟩ ⟨136,0⟩ 4)) (.leaf ⟨1,1⟩ ⟨6,-5⟩ ⟨206,32⟩ 4)) (.splitX2 (.leaf ⟨1,1⟩ ⟨13,-13⟩ ⟨182,26⟩ 5) (.leaf ⟨1,1⟩ ⟨2,-3⟩ ⟨166,0⟩ 6))) (.splitY2 (.leaf ⟨1,1⟩ ⟨12,-9⟩ ⟨218,76⟩ 4) (.splitX2 (.leaf ⟨1,1⟩ ⟨2,-3⟩ ⟨156,0⟩ 8) (.leaf ⟨1,1⟩ ⟨5,-7⟩ ⟨170,-16⟩ 5))))
private theorem c_4 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (-114688) (933888) (16384) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨3,-4⟩ ⟨126,0⟩ 6) (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨160,0⟩ 5)) (.splitX2 (.leaf ⟨1,1⟩ ⟨15,-11⟩ ⟨206,68⟩ 4) (.leaf ⟨1,1⟩ ⟨3,-5⟩ ⟨160,0⟩ 5))) (.splitY2 (.leaf ⟨1,1⟩ ⟨9,-6⟩ ⟨218,54⟩ 6) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 7)))
private theorem c_5 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (-81920) (933888) (16384) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (-98304) (933888) (32768) (16384) t_6 = true := combine_splitX3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitX2 t_3 t_6
private theorem c_7 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (-98304) (933888) (32768) (16384) t_7 = true := combine_splitX2 (by decide) c_3 c_6
private def t_8 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨48,-2⟩ ⟨35,75⟩ 3) (.leaf ⟨1,0⟩ ⟨18,-29⟩ ⟨208,-12⟩ 3))) .skip) (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨26,-83⟩ ⟨144,-8⟩ 3) (.leaf ⟨1,1⟩ ⟨10,-14⟩ ⟨134,0⟩ 5))) .skip))
private theorem c_8 : checkTwoVarTree true (-884736) (622592) (32768) (32768) (-98304) (933888) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨11,-16⟩ ⟨144,0⟩ 5) (.leaf ⟨1,1⟩ ⟨10,-11⟩ ⟨184,0⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨25,-55⟩ ⟨120,-12⟩ 3) (.leaf ⟨1,1⟩ ⟨12,-16⟩ ⟨188,-6⟩ 5))) (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨11,-13⟩ ⟨176,0⟩ 5) (.leaf ⟨1,1⟩ ⟨9,-13⟩ ⟨188,-16⟩ 4)) (.leaf ⟨1,0⟩ ⟨17,-27⟩ ⟨218,-24⟩ 4)))
private theorem c_9 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (-114688) (933888) (16384) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨10,-12⟩ ⟨136,0⟩ 5) (.leaf ⟨1,1⟩ ⟨8,-10⟩ ⟨166,0⟩ 5)) (.splitX2 (.leaf ⟨1,1⟩ ⟨13,-20⟩ ⟨148,0⟩ 5) (.leaf ⟨1,1⟩ ⟨21,-17⟩ ⟨218,48⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5))
private theorem c_10 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (-81920) (933888) (16384) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (-98304) (933888) (32768) (16384) t_11 = true := combine_splitX3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitX2 t_8 t_11
private theorem c_12 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (-98304) (933888) (32768) (16384) t_12 = true := combine_splitX2 (by decide) c_8 c_11
private def t_13 : TwoVarTree := .splitY2 t_7 t_12
private theorem c_13 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-98304) (933888) (32768) (16384) t_13 = true := combine_splitY2 (by decide) c_7 c_12
private def t_14 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨13,-63⟩ ⟨148,-16⟩ 4) (.leaf ⟨1,1⟩ ⟨3,-5⟩ ⟨150,0⟩ 6)) (.splitX2 (.leaf ⟨1,0⟩ ⟨17,-26⟩ ⟨206,4⟩ 3) (.leaf ⟨1,0⟩ ⟨11,-18⟩ ⟨212,-28⟩ 3)))
private theorem c_14 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (-114688) (958464) (16384) (8192) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨9,-19⟩ ⟨212,-28⟩ 3) (.leaf ⟨1,0⟩ ⟨1,-13⟩ ⟨200,-48⟩ 3)) (.leaf ⟨1,1⟩ ⟨5,-5⟩ ⟨200,24⟩ 4)) (.splitX2 (.leaf ⟨1,1⟩ ⟨9,-14⟩ ⟨160,0⟩ 6) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨166,0⟩ 6)))
private theorem c_15 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (-114688) (974848) (16384) (8192) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY3 t_14 t_15
private theorem c_16 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (-114688) (966656) (16384) (16384) t_16 = true := combine_splitY3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨11,-15⟩ ⟨202,26⟩ 5) (.splitX2 (.leaf ⟨1,0⟩ ⟨8,-19⟩ ⟨174,-40⟩ 4) (.leaf ⟨1,0⟩ ⟨15,-16⟩ ⟨214,30⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨13,-13⟩ ⟨204,32⟩ 3) (.leaf ⟨1,1⟩ ⟨3,-4⟩ ⟨172,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨15,-17⟩ ⟨218,30⟩ 4)))
private theorem c_17 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (-81920) (966656) (16384) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX3 t_16 t_17
private theorem c_18 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (-98304) (966656) (32768) (16384) t_18 = true := combine_splitX3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨1,1⟩ ⟨9,-6⟩ ⟨218,48⟩ 6) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 4)))
private theorem c_19 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (-98304) (966656) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (-98304) (966656) (32768) (16384) t_20 = true := combine_splitX2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨11,-15⟩ ⟨188,-2⟩ 4)) .skip)) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨9,-13⟩ ⟨150,-2⟩ 5)) .skip) (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨9,-13⟩ ⟨174,-2⟩ 4)) .skip)))
private theorem c_21 : checkTwoVarTree true (-884736) (622592) (32768) (32768) (-98304) (966656) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.splitY2 (.leaf ⟨1,1⟩ ⟨11,-11⟩ ⟨218,26⟩ 4) (.leaf ⟨1,1⟩ ⟨10,-15⟩ ⟨214,-20⟩ 8))))
private theorem c_22 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (-98304) (966656) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (-98304) (966656) (32768) (16384) t_23 = true := combine_splitX2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitY2 t_20 t_23
private theorem c_24 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-98304) (966656) (32768) (16384) t_24 = true := combine_splitY2 (by decide) c_20 c_23
private def t_25 : TwoVarTree := .splitY3 t_13 t_24
private theorem c_25 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-98304) (950272) (32768) (32768) t_25 = true := combine_splitY3 (by decide) c_13 c_24
private def t_26 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨21,-74⟩ ⟨128,8⟩ 3) (.leaf ⟨0,0⟩ ⟨22,-61⟩ ⟨144,14⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨112,-12⟩ ⟨68,145⟩ 3) (.leaf ⟨1,0⟩ ⟨11,-27⟩ ⟨184,4⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨26,-61⟩ ⟨128,32⟩ 4) (.leaf ⟨1,0⟩ ⟨4,-11⟩ ⟨154,-36⟩ 4)) (.splitX2 (.leaf ⟨1,0⟩ ⟨15,-23⟩ ⟨172,24⟩ 3) (.leaf ⟨1,1⟩ ⟨5,-8⟩ ⟨140,-2⟩ 8))))
private theorem c_26 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (-49152) (933888) (16384) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨11,-61⟩ ⟨104,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨4,-61⟩ ⟨134,-22⟩ 6)) (.splitX2 (.leaf ⟨0,0⟩ ⟨31,-82⟩ ⟨128,8⟩ 3) (.leaf ⟨1,1⟩ ⟨4,-10⟩ ⟨128,0⟩ 6)))
private theorem c_27 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (-16384) (925696) (16384) (8192) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨4,-9⟩ ⟨130,0⟩ 5) (.splitX3 (.leaf ⟨1,1⟩ ⟨6,-21⟩ ⟨184,0⟩ 3) (.leaf ⟨1,1⟩ ⟨5,-6⟩ ⟨194,40⟩ 3))) (.splitX2 (.leaf ⟨1,1⟩ ⟨4,-11⟩ ⟨128,0⟩ 6) (.leaf ⟨0,0⟩ ⟨7,-60⟩ ⟨132,0⟩ 4)))
private theorem c_28 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (-16384) (942080) (16384) (8192) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitY3 t_27 t_28
private theorem c_29 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (-16384) (933888) (16384) (16384) t_29 = true := combine_splitY3 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitX3 t_26 t_29
private theorem c_30 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (-32768) (933888) (32768) (16384) t_30 = true := combine_splitX3 (by decide) c_26 c_29
private def t_31 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨146,-16⟩ 6)) (.splitX2 (.leaf ⟨0,0⟩ ⟨9,-31⟩ ⟨86,0⟩ 7) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨3,-9⟩ ⟨154,-42⟩ 5))
private theorem c_31 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (-49152) (933888) (16384) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨140,0⟩ 3) (.leaf ⟨1,2⟩ ⟨1,-3⟩ ⟨124,0⟩ 5)) (.leaf ⟨1,1⟩ ⟨2,-3⟩ ⟨154,2⟩ 4)) (.splitX2 (.leaf ⟨1,1⟩ ⟨9,-8⟩ ⟨192,52⟩ 4) (.leafQ3 5)))
private theorem c_32 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (-16384) (925696) (16384) (8192) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY2 (.leaf ⟨1,1⟩ ⟨2,-3⟩ ⟨154,-2⟩ 5) (.splitX2 (.splitX3 (.leaf ⟨1,2⟩ ⟨3,-9⟩ ⟨136,0⟩ 4) (.leaf ⟨1,2⟩ ⟨1,-1⟩ ⟨142,0⟩ 4)) (.leaf ⟨1,1⟩ ⟨9,-6⟩ ⟨218,76⟩ 3)))
private theorem c_33 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (-16384) (942080) (16384) (8192) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (-16384) (933888) (16384) (16384) t_34 = true := combine_splitY3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitX3 t_31 t_34
private theorem c_35 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (-32768) (933888) (32768) (16384) t_35 = true := combine_splitX3 (by decide) c_31 c_34
private def t_36 : TwoVarTree := .splitX2 t_30 t_35
private theorem c_36 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (-32768) (933888) (32768) (16384) t_36 = true := combine_splitX2 (by decide) c_30 c_35
private def t_37 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨96,-8⟩ ⟨58,147⟩ 3) (.leaf ⟨1,1⟩ ⟨9,-16⟩ ⟨148,0⟩ 5))) .skip) (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨7,-28⟩ ⟨48,0⟩ 3) (.leaf ⟨1,1⟩ ⟨7,-11⟩ ⟨142,-2⟩ 5))) .skip))
private theorem c_37 : checkTwoVarTree true (-884736) (622592) (32768) (32768) (-32768) (933888) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨8,-11⟩ ⟨140,-2⟩ 6) (.leaf ⟨1,1⟩ ⟨5,-7⟩ ⟨178,0⟩ 6)) (.splitX2 (.leaf ⟨1,1⟩ ⟨13,-22⟩ ⟨158,0⟩ 5) (.leaf ⟨1,1⟩ ⟨10,-13⟩ ⟨178,-2⟩ 5))) (.splitY2 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.splitX2 (.leaf ⟨1,1⟩ ⟨8,-12⟩ ⟨162,-2⟩ 5) (.leaf ⟨1,1⟩ ⟨8,-12⟩ ⟨192,-16⟩ 5))))
private theorem c_38 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (-49152) (933888) (16384) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨5,-9⟩ ⟨144,0⟩ 6) (.splitX3 (.leaf ⟨1,2⟩ ⟨5,-11⟩ ⟨142,0⟩ 4) (.leaf ⟨1,2⟩ ⟨1,-2⟩ ⟨146,0⟩ 4))) (.splitX2 (.leaf ⟨1,1⟩ ⟨21,-20⟩ ⟨198,60⟩ 4) (.leaf ⟨1,1⟩ ⟨15,-11⟩ ⟨212,56⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨3,-5⟩ ⟨158,0⟩ 5) (.leafQ3 4)) (.leaf ⟨1,1⟩ ⟨18,-13⟩ ⟨218,82⟩ 5)))
private theorem c_39 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (-16384) (933888) (16384) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX3 t_38 t_39
private theorem c_40 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (-32768) (933888) (32768) (16384) t_40 = true := combine_splitX3 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitX2 t_37 t_40
private theorem c_41 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (-32768) (933888) (32768) (16384) t_41 = true := combine_splitX2 (by decide) c_37 c_40
private def t_42 : TwoVarTree := .splitY2 t_36 t_41
private theorem c_42 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-32768) (933888) (32768) (16384) t_42 = true := combine_splitY2 (by decide) c_36 c_41
private def t_43 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨7,-14⟩ ⟨192,-4⟩ 6) (.splitX2 (.leaf ⟨0,0⟩ ⟨9,-30⟩ ⟨62,2⟩ 4) (.leaf ⟨1,1⟩ ⟨5,-6⟩ ⟨166,0⟩ 6))) (.splitY2 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,0⟩ ⟨9,-14⟩ ⟨202,-8⟩ 5)))
private theorem c_43 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (-49152) (966656) (16384) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨7,-62⟩ ⟨144,-20⟩ 7) (.splitX3 (.leaf ⟨1,2⟩ ⟨2,-4⟩ ⟨112,0⟩ 4) (.leaf ⟨1,2⟩ ⟨1,-1⟩ ⟨140,0⟩ 4))) (.splitX2 (.leaf ⟨1,1⟩ ⟨3,-6⟩ ⟨138,0⟩ 5) (.leaf ⟨1,1⟩ ⟨2,-5⟩ ⟨154,-4⟩ 5)))
private theorem c_44 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (-16384) (958464) (16384) (8192) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨11,-14⟩ ⟨182,54⟩ 3) (.leaf ⟨1,2⟩ ⟨3,-4⟩ ⟨198,16⟩ 5)) (.splitX2 (.leaf ⟨1,1⟩ ⟨3,-4⟩ ⟨154,0⟩ 5) (.splitX3 (.leaf ⟨1,2⟩ ⟨1,-2⟩ ⟨134,0⟩ 4) (.leaf ⟨1,2⟩ ⟨1,-1⟩ ⟨164,0⟩ 4))))
private theorem c_45 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (-16384) (974848) (16384) (8192) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY3 t_44 t_45
private theorem c_46 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (-16384) (966656) (16384) (16384) t_46 = true := combine_splitY3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitX3 t_43 t_46
private theorem c_47 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (-32768) (966656) (32768) (16384) t_47 = true := combine_splitX3 (by decide) c_43 c_46
private def t_48 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,0⟩ ⟨7,-10⟩ ⟨218,-10⟩ 4)) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨134,-6⟩ 4) (.leaf ⟨1,1⟩ ⟨9,-6⟩ ⟨218,72⟩ 4)) (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨148,-4⟩ 4)))
private theorem c_48 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (-32768) (966656) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX2 t_47 t_48
private theorem c_49 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (-32768) (966656) (32768) (16384) t_49 = true := combine_splitX2 (by decide) c_47 c_48
private def t_50 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨9,-11⟩ ⟨166,0⟩ 5)) .skip) (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨5,-9⟩ ⟨162,-16⟩ 5)) .skip)) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨6,-9⟩ ⟨160,0⟩ 5)) .skip) (.splitY2 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 5) .skip)))
private theorem c_50 : checkTwoVarTree true (-884736) (622592) (32768) (32768) (-32768) (966656) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨10,-9⟩ ⟨218,46⟩ 4) (.splitX2 (.leaf ⟨1,1⟩ ⟨2,-3⟩ ⟨152,-16⟩ 6) (.leaf ⟨0,0⟩ ⟨15,-34⟩ ⟨136,8⟩ 6))) (.leaf ⟨1,1⟩ ⟨10,-9⟩ ⟨218,36⟩ 5)))
private theorem c_51 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (-32768) (966656) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX2 t_50 t_51
private theorem c_52 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (-32768) (966656) (32768) (16384) t_52 = true := combine_splitX2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitY2 t_49 t_52
private theorem c_53 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-32768) (966656) (32768) (16384) t_53 = true := combine_splitY2 (by decide) c_49 c_52
private def t_54 : TwoVarTree := .splitY3 t_42 t_53
private theorem c_54 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-32768) (950272) (32768) (32768) t_54 = true := combine_splitY3 (by decide) c_42 c_53
private def t_55 : TwoVarTree := .splitX3 t_25 t_54
private theorem c_55 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-65536) (950272) (65536) (32768) t_55 = true := combine_splitX3 (by decide) c_25 c_54
private def t_56 : TwoVarTree := .splitX2 t_0 t_55
private theorem c_56 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (-65536) (950272) (65536) (32768) t_56 = true := combine_splitX2 (by decide) c_0 c_55
private def t_57 : TwoVarTree := .skip
private theorem c_57 : checkTwoVarTree true (-983040) (589824) (65536) (65536) (-65536) (1015808) (65536) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨10,-13⟩ ⟨218,0⟩ 4) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) (.leaf ⟨1,0⟩ ⟨11,-13⟩ ⟨218,8⟩ 4)) (.splitY3 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨1,0⟩ ⟨4,-11⟩ ⟨154,-46⟩ 3))) (.splitX3 (.leafQ3 3) (.leafQ3 4)))
private theorem c_58 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (-98304) (999424) (32768) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨9,-15⟩ ⟨190,-16⟩ 4)) .skip) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨16,-20⟩ ⟨218,16⟩ 4) .skip) (.leaf ⟨1,0⟩ ⟨17,-20⟩ ⟨218,22⟩ 4))) (.splitX3 (.leafQ3 5) (.splitY3 (.leaf ⟨1,1⟩ ⟨11,-9⟩ ⟨218,26⟩ 4) (.leafQ3 3))))
private theorem c_59 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (-98304) (999424) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY2 t_58 t_59
private theorem c_60 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-98304) (999424) (32768) (16384) t_60 = true := combine_splitY2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,1⟩ ⟨3,-5⟩ ⟨210,-44⟩ 5)) (.splitY3 (.leaf ⟨1,0⟩ ⟨4,-7⟩ ⟨218,-18⟩ 3) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨204,-44⟩ 6))) (.leafQ3 4))
private theorem c_61 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (-98304) (1032192) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨12,-20⟩ ⟨218,-34⟩ 3) (.leaf ⟨1,1⟩ ⟨7,-13⟩ ⟨218,-50⟩ 8)) (.splitY3 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,1⟩ ⟨7,-12⟩ ⟨218,-34⟩ 6))) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_62 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (-98304) (1032192) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY2 t_61 t_62
private theorem c_63 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-98304) (1032192) (32768) (16384) t_63 = true := combine_splitY2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitY3 t_60 t_63
private theorem c_64 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-98304) (1015808) (32768) (32768) t_64 = true := combine_splitY3 (by decide) c_60 c_63
private def t_65 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,0⟩ ⟨1,-7⟩ ⟨214,-72⟩ 6)) (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨3,-8⟩ ⟨212,-2⟩ 4) (.splitX2 (.leaf ⟨1,0⟩ ⟨5,-12⟩ ⟨192,-44⟩ 3) (.leaf ⟨1,2⟩ ⟨1,-2⟩ ⟨192,0⟩ 6))) (.leaf ⟨1,0⟩ ⟨4,-9⟩ ⟨154,-12⟩ 3))) (.splitX3 (.leafQ3 4) (.leafQ3 4)))
private theorem c_65 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (-32768) (999424) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨1,0⟩ ⟨16,-16⟩ ⟨202,48⟩ 8) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitY3 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 4))))
private theorem c_66 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (-32768) (999424) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY2 t_65 t_66
private theorem c_67 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-32768) (999424) (32768) (16384) t_67 = true := combine_splitY2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨3,-8⟩ ⟨218,-58⟩ 4) (.leaf ⟨1,0⟩ ⟨3,-7⟩ ⟨218,-34⟩ 3)) (.splitY3 (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 3))) (.leafQ3 8))
private theorem c_68 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (-32768) (1032192) (32768) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨1,0⟩ ⟨7,-15⟩ ⟨218,-48⟩ 3)) (.splitY3 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨1,0⟩ ⟨9,-14⟩ ⟨218,4⟩ 3))) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_69 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (-32768) (1032192) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitY2 t_68 t_69
private theorem c_70 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-32768) (1032192) (32768) (16384) t_70 = true := combine_splitY2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .splitY3 t_67 t_70
private theorem c_71 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-32768) (1015808) (32768) (32768) t_71 = true := combine_splitY3 (by decide) c_67 c_70
private def t_72 : TwoVarTree := .splitX3 t_64 t_71
private theorem c_72 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-65536) (1015808) (65536) (32768) t_72 = true := combine_splitX3 (by decide) c_64 c_71
private def t_73 : TwoVarTree := .splitX2 t_57 t_72
private theorem c_73 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (-65536) (1015808) (65536) (32768) t_73 = true := combine_splitX2 (by decide) c_57 c_72
private def t_74 : TwoVarTree := .splitY3 t_56 t_73
private theorem c_74 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (-65536) (983040) (65536) (65536) t_74 = true := combine_splitY3 (by decide) c_56 c_73
private def t_75 : TwoVarTree := .skip
private theorem c_75 : checkTwoVarTree true (-983040) (720896) (65536) (65536) (-65536) (983040) (65536) (65536) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .skip
private theorem c_76 : checkTwoVarTree true (-884736) (688128) (32768) (32768) (-98304) (950272) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨1,1⟩ ⟨20,-28⟩ ⟨192,-12⟩ 4) (.leaf ⟨1,1⟩ ⟨10,-26⟩ ⟨160,-32⟩ 4))) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨73,105⟩ 5))) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨48,-63⟩ ⟨152,26⟩ 5) (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨13,-22⟩ ⟨180,-20⟩ 4))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨83,137⟩ 2) (.leaf ⟨0,0⟩ ⟨8,-19⟩ ⟨48,-8⟩ 3)))))
private theorem c_77 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (-98304) (933888) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨19,-30⟩ ⟨214,-36⟩ 3) (.leaf ⟨0,0⟩ ⟨11,-18⟩ ⟨52,0⟩ 4)) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨22,-21⟩ ⟨218,26⟩ 4) (.leaf ⟨1,1⟩ ⟨19,-29⟩ ⟨192,-20⟩ 7)) (.leaf ⟨1,1⟩ ⟨23,-21⟩ ⟨218,26⟩ 5)))
private theorem c_78 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (-98304) (966656) (32768) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitY3 t_77 t_78
private theorem c_79 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (-98304) (950272) (32768) (32768) t_79 = true := combine_splitY3 (by decide) c_77 c_78
private def t_80 : TwoVarTree := .splitX2 t_76 t_79
private theorem c_80 : checkTwoVarTree true (-851968) (688128) (65536) (32768) (-98304) (950272) (32768) (32768) t_80 = true := combine_splitX2 (by decide) c_76 c_79
private def t_81 : TwoVarTree := .skip
private theorem c_81 : checkTwoVarTree true (-851968) (753664) (65536) (32768) (-98304) (950272) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitY2 t_80 t_81
private theorem c_82 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (-98304) (950272) (32768) (32768) t_82 = true := combine_splitY2 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .skip
private theorem c_83 : checkTwoVarTree true (-884736) (688128) (32768) (32768) (-32768) (950272) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨13,-18⟩ ⟨160,-8⟩ 4)) (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨9,-19⟩ ⟨168,-24⟩ 4))) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨23,-40⟩ ⟨64,0⟩ 6))) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨9,-16⟩ ⟨152,-16⟩ 5)) (.leaf ⟨0,0⟩ ⟨92,0⟩ ⟨67,132⟩ 3)) (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨8,-13⟩ ⟨172,-16⟩ 5)) (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨75,173⟩ 4))))
private theorem c_84 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (-32768) (933888) (32768) (16384) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨0,0⟩ ⟨18,-55⟩ ⟨128,-16⟩ 8)) (.leaf ⟨1,1⟩ ⟨18,-19⟩ ⟨218,12⟩ 8)) (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 4)))
private theorem c_85 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (-32768) (966656) (32768) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitY3 t_84 t_85
private theorem c_86 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (-32768) (950272) (32768) (32768) t_86 = true := combine_splitY3 (by decide) c_84 c_85
private def t_87 : TwoVarTree := .splitX2 t_83 t_86
private theorem c_87 : checkTwoVarTree true (-851968) (688128) (65536) (32768) (-32768) (950272) (32768) (32768) t_87 = true := combine_splitX2 (by decide) c_83 c_86
private def t_88 : TwoVarTree := .skip
private theorem c_88 : checkTwoVarTree true (-851968) (753664) (65536) (32768) (-32768) (950272) (32768) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitY2 t_87 t_88
private theorem c_89 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (-32768) (950272) (32768) (32768) t_89 = true := combine_splitY2 (by decide) c_87 c_88
private def t_90 : TwoVarTree := .splitX3 t_82 t_89
private theorem c_90 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (-65536) (950272) (65536) (32768) t_90 = true := combine_splitX3 (by decide) c_82 c_89
private def t_91 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leafQ3 4)) (.splitY3 (.splitY2 (.leafQ3 6) (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨14,-21⟩ ⟨214,-28⟩ 6))) (.leaf ⟨1,1⟩ ⟨13,-18⟩ ⟨218,-22⟩ 5)))) .skip) (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 3) (.leafQ3 4))) .skip))
private theorem c_91 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (-98304) (1015808) (32768) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨10,-13⟩ ⟨218,-20⟩ 3)) (.leaf ⟨1,1⟩ ⟨19,-21⟩ ⟨218,14⟩ 3)) (.leaf ⟨1,1⟩ ⟨10,-17⟩ ⟨218,-34⟩ 6)) (.splitY3 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨1,1⟩ ⟨12,-14⟩ ⟨218,4⟩ 4)))) .skip)
private theorem c_92 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (-32768) (999424) (32768) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨9,-15⟩ ⟨218,-38⟩ 4) (.leaf ⟨1,1⟩ ⟨9,-13⟩ ⟨218,-30⟩ 3)) (.splitY3 (.leaf ⟨1,1⟩ ⟨9,-13⟩ ⟨218,-22⟩ 4) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨212,-84⟩ 8)))) .skip)
private theorem c_93 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (-32768) (1032192) (32768) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitY3 t_92 t_93
private theorem c_94 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (-32768) (1015808) (32768) (32768) t_94 = true := combine_splitY3 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitX3 t_91 t_94
private theorem c_95 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (-65536) (1015808) (65536) (32768) t_95 = true := combine_splitX3 (by decide) c_91 c_94
private def t_96 : TwoVarTree := .splitY3 t_90 t_95
private theorem c_96 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (-65536) (983040) (65536) (65536) t_96 = true := combine_splitY3 (by decide) c_90 c_95
private def t_97 : TwoVarTree := .splitX2 t_75 t_96
private theorem c_97 : checkTwoVarTree true (-917504) (720896) (131072) (65536) (-65536) (983040) (65536) (65536) t_97 = true := combine_splitX2 (by decide) c_75 c_96
private def t_98 : TwoVarTree := .splitY2 t_74 t_97
private theorem c_98 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (-65536) (983040) (65536) (65536) t_98 = true := combine_splitY2 (by decide) c_74 c_97

def s3_tree_102 : TwoVarTree := t_98
theorem s3_cert_102 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (-65536) (983040) (65536) (65536) s3_tree_102 = true := c_98

end DualSmale
