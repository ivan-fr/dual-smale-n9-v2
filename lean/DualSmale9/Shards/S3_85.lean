import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-983040) (589824) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨192,68⟩ ⟨11,-4⟩ 3) .skip)) .skip)) .skip)) .skip)
private theorem c_1 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (-884736) (557056) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,16⟩ ⟨7,-3⟩ 2)) (.splitX3 (.leaf ⟨0,0⟩ ⟨32,0⟩ ⟨2,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨7,-3⟩ 2))) (.splitY2 .skip (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨106,-32⟩ ⟨2,-3⟩ 4))))
private theorem c_2 : checkTwoVarTree true (-491520) (802816) (32768) (16384) (-819200) (540672) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨192,-60⟩ ⟨5,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨204,12⟩ ⟨14,-7⟩ 3)) (.splitY2 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨208,56⟩ ⟨12,-3⟩ 2)) (.splitX3 (.leaf ⟨0,0⟩ ⟨176,32⟩ ⟨10,-7⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))))
private theorem c_3 : checkTwoVarTree true (-491520) (835584) (32768) (16384) (-819200) (540672) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-491520) (819200) (32768) (32768) (-819200) (540672) (32768) (16384) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨212,4⟩ ⟨3,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨154,32⟩ ⟨9,-7⟩ 4))) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨150,-10⟩ ⟨1,0⟩ 4))) (.splitY2 .skip (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨60,-3⟩ ⟨3,-4⟩ 3) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))))
private theorem c_5 : checkTwoVarTree true (-425984) (819200) (32768) (32768) (-819200) (540672) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (-819200) (540672) (32768) (16384) t_6 = true := combine_splitX2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨144,32⟩ ⟨7,-3⟩ 6) .skip)) (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨112,8⟩ ⟨7,-3⟩ 2)) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨56,0⟩ ⟨7,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨212,-24⟩ ⟨7,-6⟩ 4)))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨9,-12⟩ 4))) .skip)))
private theorem c_7 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (-819200) (573440) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (-819200) (557056) (32768) (32768) t_8 = true := combine_splitY3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitX3 t_1 t_8
private theorem c_9 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (-851968) (557056) (65536) (32768) t_9 = true := combine_splitX3 (by decide) c_1 c_8
private def t_10 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitX2 (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨52,0⟩ ⟨7,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨208,-28⟩ ⟨3,-2⟩ 4))) (.splitY2 .skip (.splitX2 (.leafQ3 2) .skip)))) .skip) .skip))
private theorem c_10 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (-851968) (622592) (65536) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (-851968) (589824) (65536) (65536) t_11 = true := combine_splitY3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨192,24⟩ ⟨11,-7⟩ 3)) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,-2⟩ ⟨10,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨102,0⟩ ⟨13,-7⟩ 3))) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨96,2⟩ ⟨9,-8⟩ 8)) .skip)))
private theorem c_12 : checkTwoVarTree true (-491520) (868352) (32768) (16384) (-884736) (557056) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨208,36⟩ ⟨10,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 8)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨218,-26⟩ ⟨8,-9⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨212,-24⟩ ⟨4,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨14,-7⟩ 2))) (.splitY3 (.leaf ⟨0,0⟩ ⟨192,-32⟩ ⟨6,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨214,0⟩ ⟨8,-5⟩ 3))))
private theorem c_13 : checkTwoVarTree true (-491520) (868352) (32768) (16384) (-819200) (557056) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX3 t_12 t_13
private theorem c_14 : checkTwoVarTree true (-491520) (868352) (32768) (16384) (-851968) (557056) (65536) (32768) t_14 = true := combine_splitX3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨84,0⟩ ⟨14,-5⟩ 3)) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 3)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨112,16⟩ ⟨7,-3⟩ 2)) .skip) (.leaf ⟨0,0⟩ ⟨186,-28⟩ ⟨9,-8⟩ 6))))
private theorem c_15 : checkTwoVarTree true (-491520) (868352) (32768) (16384) (-851968) (622592) (65536) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY3 t_14 t_15
private theorem c_16 : checkTwoVarTree true (-491520) (868352) (32768) (16384) (-851968) (589824) (65536) (65536) t_16 = true := combine_splitY3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-7⟩ 4) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨148,-4⟩ ⟨9,-8⟩ 3)) (.leaf ⟨0,0⟩ ⟨52,0⟩ ⟨5,-4⟩ 6)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨11,-7⟩ 6))) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨8,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨192,-32⟩ ⟨6,-5⟩ 4)))
private theorem c_17 : checkTwoVarTree true (-491520) (901120) (32768) (16384) (-851968) (557056) (65536) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨52,0⟩ ⟨14,-7⟩ 3) .skip) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨124,0⟩ ⟨27,-14⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨7,-3⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨7,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-7⟩ 3))))
private theorem c_18 : checkTwoVarTree true (-491520) (901120) (32768) (16384) (-851968) (622592) (65536) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (-491520) (901120) (32768) (16384) (-851968) (589824) (65536) (65536) t_19 = true := combine_splitY3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitY2 t_16 t_19
private theorem c_20 : checkTwoVarTree true (-491520) (884736) (32768) (32768) (-851968) (589824) (65536) (65536) t_20 = true := combine_splitY2 (by decide) c_16 c_19
private def t_21 : TwoVarTree := .skip
private theorem c_21 : checkTwoVarTree true (-425984) (868352) (32768) (16384) (-884736) (557056) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨130,16⟩ ⟨9,-8⟩ 3) (.leaf ⟨0,0⟩ ⟨43,2⟩ ⟨4,-5⟩ 4)) (.leaf ⟨0,0⟩ ⟨204,-12⟩ ⟨8,-5⟩ 2)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨212,14⟩ ⟨2,-1⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨166,16⟩ ⟨10,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨116,28⟩ ⟨5,-4⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨8,-5⟩ 2))))
private theorem c_22 : checkTwoVarTree true (-442368) (868352) (16384) (16384) (-819200) (557056) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨124,-26⟩ ⟨5,-8⟩ 6)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨204,-48⟩ ⟨5,-11⟩ 3) .skip))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨55,-10⟩ ⟨4,-8⟩ 3) (.leaf ⟨1,0⟩ ⟨218,-48⟩ ⟨11,-16⟩ 4)) (.leaf ⟨0,0⟩ ⟨79,-11⟩ ⟨2,-3⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨186,-40⟩ ⟨5,-8⟩ 5))))
private theorem c_23 : checkTwoVarTree true (-409600) (868352) (16384) (16384) (-819200) (557056) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (-425984) (868352) (32768) (16384) (-819200) (557056) (32768) (32768) t_24 = true := combine_splitX2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitX3 t_21 t_24
private theorem c_25 : checkTwoVarTree true (-425984) (868352) (32768) (16384) (-851968) (557056) (65536) (32768) t_25 = true := combine_splitX3 (by decide) c_21 c_24
private def t_26 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨51,-5⟩ ⟨1,-1⟩ 3)) .skip)) .skip))
private theorem c_26 : checkTwoVarTree true (-425984) (868352) (32768) (16384) (-851968) (622592) (65536) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY3 t_25 t_26
private theorem c_27 : checkTwoVarTree true (-425984) (868352) (32768) (16384) (-851968) (589824) (65536) (65536) t_27 = true := combine_splitY3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨96,-16⟩ ⟨8,-11⟩ 3) (.leaf ⟨0,0⟩ ⟨126,24⟩ ⟨19,-15⟩ 4))) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨54,2⟩ ⟨5,-6⟩ 4)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨27,-5⟩ ⟨2,-3⟩ 3)))) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨218,-10⟩ ⟨22,-26⟩ 6)) .skip)))
private theorem c_28 : checkTwoVarTree true (-425984) (901120) (32768) (16384) (-884736) (557056) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨212,24⟩ ⟨8,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨3,-6⟩ 5)) (.leaf ⟨0,0⟩ ⟨218,48⟩ ⟨8,-5⟩ 4))
private theorem c_29 : checkTwoVarTree true (-442368) (901120) (16384) (16384) (-819200) (557056) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨110,0⟩ ⟨9,-12⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨126,0⟩ ⟨10,-11⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨214,30⟩ ⟨8,-5⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨156,-24⟩ ⟨4,-5⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨9,-8⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))))
private theorem c_30 : checkTwoVarTree true (-409600) (901120) (16384) (16384) (-819200) (557056) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX2 t_29 t_30
private theorem c_31 : checkTwoVarTree true (-425984) (901120) (32768) (16384) (-819200) (557056) (32768) (32768) t_31 = true := combine_splitX2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := .splitX3 t_28 t_31
private theorem c_32 : checkTwoVarTree true (-425984) (901120) (32768) (16384) (-851968) (557056) (65536) (32768) t_32 = true := combine_splitX3 (by decide) c_28 c_31
private def t_33 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨212,-24⟩ ⟨6,-7⟩ 5) (.leaf ⟨0,0⟩ ⟨192,-36⟩ ⟨8,-7⟩ 2)) (.leaf ⟨0,0⟩ ⟨53,-10⟩ ⟨2,-2⟩ 5)) (.leaf ⟨0,0⟩ ⟨200,36⟩ ⟨13,-7⟩ 4)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨208,-56⟩ ⟨1,-3⟩ 4)) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨33,1⟩ ⟨2,-2⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨212,-4⟩ ⟨8,-5⟩ 2)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨214,-28⟩ ⟨4,-7⟩ 3))))))
private theorem c_33 : checkTwoVarTree true (-425984) (901120) (32768) (16384) (-851968) (622592) (65536) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (-425984) (901120) (32768) (16384) (-851968) (589824) (65536) (65536) t_34 = true := combine_splitY3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitY2 t_27 t_34
private theorem c_35 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-851968) (589824) (65536) (65536) t_35 = true := combine_splitY2 (by decide) c_27 c_34
private def t_36 : TwoVarTree := .splitX2 t_20 t_35
private theorem c_36 : checkTwoVarTree true (-458752) (884736) (65536) (32768) (-851968) (589824) (65536) (65536) t_36 = true := combine_splitX2 (by decide) c_20 c_35
private def t_37 : TwoVarTree := .splitY2 t_11 t_36
private theorem c_37 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-851968) (589824) (65536) (65536) t_37 = true := combine_splitY2 (by decide) c_11 c_36
private def t_38 : TwoVarTree := .splitX3 t_0 t_37
private theorem c_38 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-917504) (589824) (131072) (65536) t_38 = true := combine_splitX3 (by decide) c_0 c_37
private def t_39 : TwoVarTree := .skip
private theorem c_39 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-983040) (589824) (65536) (65536) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .skip
private theorem c_40 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-884736) (557056) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .skip
private theorem c_41 : checkTwoVarTree true (-327680) (819200) (65536) (32768) (-819200) (557056) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨140,-26⟩ ⟨8,-23⟩ 4) (.leaf ⟨1,0⟩ ⟨218,24⟩ ⟨11,-8⟩ 3))) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨9,-8⟩ 4) .skip)))) (.splitY3 (.splitY2 .skip (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨218,20⟩ ⟨11,-8⟩ 3) (.leaf ⟨1,0⟩ ⟨218,34⟩ ⟨11,-9⟩ 3)))) .skip))
private theorem c_42 : checkTwoVarTree true (-360448) (868352) (32768) (16384) (-819200) (557056) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-52⟩ ⟨11,-16⟩ 3) (.leaf ⟨1,0⟩ ⟨218,-36⟩ ⟨11,-16⟩ 4)) (.leaf ⟨0,0⟩ ⟨106,0⟩ ⟨5,-4⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨77,-21⟩ ⟨2,-6⟩ 3) (.leaf ⟨0,0⟩ ⟨112,16⟩ ⟨9,-8⟩ 3))))
private theorem c_43 : checkTwoVarTree true (-376832) (892928) (16384) (8192) (-819200) (557056) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨176,-40⟩ ⟨4,-5⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨148,16⟩ ⟨17,-17⟩ 4) (.leaf ⟨1,0⟩ ⟨218,-30⟩ ⟨11,-12⟩ 3)) (.leaf ⟨0,0⟩ ⟨178,-40⟩ ⟨5,-8⟩ 3)))
private theorem c_44 : checkTwoVarTree true (-376832) (909312) (16384) (8192) (-819200) (557056) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitY2 t_43 t_44
private theorem c_45 : checkTwoVarTree true (-376832) (901120) (16384) (16384) (-819200) (557056) (32768) (32768) t_45 = true := combine_splitY2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨31,-6⟩ ⟨2,-4⟩ 8) (.leaf ⟨1,0⟩ ⟨218,24⟩ ⟨11,-8⟩ 3)))) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨218,0⟩ ⟨11,-11⟩ 6) (.leaf ⟨0,0⟩ ⟨142,0⟩ ⟨9,-9⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨140,-4⟩ ⟨9,-12⟩ 2) (.leaf ⟨0,0⟩ ⟨94,8⟩ ⟨9,-10⟩ 3)))))
private theorem c_46 : checkTwoVarTree true (-344064) (901120) (16384) (16384) (-819200) (557056) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX2 t_45 t_46
private theorem c_47 : checkTwoVarTree true (-360448) (901120) (32768) (16384) (-819200) (557056) (32768) (32768) t_47 = true := combine_splitX2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitY2 t_42 t_47
private theorem c_48 : checkTwoVarTree true (-360448) (884736) (32768) (32768) (-819200) (557056) (32768) (32768) t_48 = true := combine_splitY2 (by decide) c_42 c_47
private def t_49 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨218,26⟩ ⟨11,-9⟩ 3) (.leaf ⟨1,0⟩ ⟨218,28⟩ ⟨15,-18⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨218,14⟩ ⟨10,-9⟩ 5) .skip) (.leaf ⟨1,0⟩ ⟨218,12⟩ ⟨11,-9⟩ 3))) (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨218,14⟩ ⟨12,-16⟩ 4)))))
private theorem c_49 : checkTwoVarTree true (-294912) (884736) (32768) (32768) (-819200) (540672) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨218,8⟩ ⟨11,-9⟩ 2) (.leaf ⟨1,0⟩ ⟨218,24⟩ ⟨11,-9⟩ 3))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨218,14⟩ ⟨10,-11⟩ 3) .skip)))))
private theorem c_50 : checkTwoVarTree true (-294912) (884736) (32768) (32768) (-819200) (573440) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY3 t_49 t_50
private theorem c_51 : checkTwoVarTree true (-294912) (884736) (32768) (32768) (-819200) (557056) (32768) (32768) t_51 = true := combine_splitY3 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitX2 t_48 t_51
private theorem c_52 : checkTwoVarTree true (-327680) (884736) (65536) (32768) (-819200) (557056) (32768) (32768) t_52 = true := combine_splitX2 (by decide) c_48 c_51
private def t_53 : TwoVarTree := .splitY2 t_41 t_52
private theorem c_53 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-819200) (557056) (32768) (32768) t_53 = true := combine_splitY2 (by decide) c_41 c_52
private def t_54 : TwoVarTree := .splitX3 t_40 t_53
private theorem c_54 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-851968) (557056) (65536) (32768) t_54 = true := combine_splitX3 (by decide) c_40 c_53
private def t_55 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨136,12⟩ ⟨9,-9⟩ 4) .skip)) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨101,-16⟩ ⟨2,-6⟩ 3) (.leaf ⟨0,0⟩ ⟨164,12⟩ ⟨9,-12⟩ 3))) .skip)) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨27,0⟩ ⟨2,-3⟩ 5) .skip)) .skip))))) .skip))
private theorem c_55 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-851968) (622592) (65536) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY3 t_54 t_55
private theorem c_56 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-851968) (589824) (65536) (65536) t_56 = true := combine_splitY3 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .splitX3 t_39 t_56
private theorem c_57 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-917504) (589824) (131072) (65536) t_57 = true := combine_splitX3 (by decide) c_39 c_56
private def t_58 : TwoVarTree := .splitX2 t_38 t_57
private theorem c_58 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-917504) (589824) (131072) (65536) t_58 = true := combine_splitX2 (by decide) c_38 c_57
private def t_59 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitX2 (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.leafQ3 4) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨49,0⟩ ⟨26,-10⟩ 3) (.leaf ⟨0,0⟩ ⟨49,0⟩ ⟨14,-6⟩ 5))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨92,0⟩ ⟨13,-6⟩ 3)) .skip)))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨27,2⟩ ⟨36,-11⟩ 3) .skip)) .skip)))) .skip) .skip))
private theorem c_59 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-917504) (720896) (131072) (65536) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-917504) (655360) (131072) (131072) t_60 = true := combine_splitY3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .skip
private theorem c_61 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (-983040) (589824) (65536) (65536) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨13,-7⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-8⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨200,4⟩ ⟨5,-3⟩ 2))) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨51,-25⟩ 3) (.leaf ⟨0,0⟩ ⟨110,0⟩ ⟨27,-14⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨14,-7⟩ 2)))) .skip)
private theorem c_62 : checkTwoVarTree true (-491520) (950272) (32768) (32768) (-851968) (589824) (65536) (65536) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨86,8⟩ ⟨9,-8⟩ 6) (.leaf ⟨0,0⟩ ⟨46,8⟩ ⟨5,-4⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,-8⟩ ⟨10,-9⟩ 3)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨148,12⟩ ⟨17,-18⟩ 5)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨140,16⟩ ⟨18,-17⟩ 4))) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨55,7⟩ ⟨8,-8⟩ 3) (.leaf ⟨0,0⟩ ⟨120,4⟩ ⟨9,-11⟩ 3)) (.leaf ⟨0,0⟩ ⟨80,2⟩ ⟨9,-9⟩ 5))))
private theorem c_63 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (-884736) (557056) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨192,-16⟩ ⟨6,-5⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨192,-8⟩ ⟨7,-6⟩ 2) (.leaf ⟨0,0⟩ ⟨204,24⟩ ⟨7,-5⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨5,-4⟩ 3)))
private theorem c_64 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (-819200) (557056) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX3 t_63 t_64
private theorem c_65 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (-851968) (557056) (65536) (32768) t_65 = true := combine_splitX3 (by decide) c_63 c_64
private def t_66 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨42,0⟩ ⟨7,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨76,0⟩ ⟨13,-7⟩ 2)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨146,0⟩ ⟨19,-14⟩ 6))) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨176,8⟩ ⟨14,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨206,-44⟩ ⟨5,-8⟩ 5) (.leaf ⟨0,0⟩ ⟨184,-56⟩ ⟨8,-9⟩ 3)) (.leaf ⟨0,0⟩ ⟨180,-60⟩ ⟨8,-9⟩ 3))))
private theorem c_66 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (-851968) (622592) (65536) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY3 t_65 t_66
private theorem c_67 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (-851968) (589824) (65536) (65536) t_67 = true := combine_splitY3 (by decide) c_65 c_66
private def t_68 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨13,-8⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨62,0⟩ ⟨5,-4⟩ 5) (.leaf ⟨0,0⟩ ⟨160,-16⟩ ⟨10,-9⟩ 2))) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨7,-6⟩ 3)))
private theorem c_68 : checkTwoVarTree true (-425984) (966656) (32768) (16384) (-851968) (557056) (65536) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨68,0⟩ ⟨13,-8⟩ 3) (.leaf ⟨0,0⟩ ⟨92,0⟩ ⟨13,-8⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨13,-8⟩ 3)))
private theorem c_69 : checkTwoVarTree true (-425984) (966656) (32768) (16384) (-851968) (622592) (65536) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitY3 t_68 t_69
private theorem c_70 : checkTwoVarTree true (-425984) (966656) (32768) (16384) (-851968) (589824) (65536) (65536) t_70 = true := combine_splitY3 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .splitY2 t_67 t_70
private theorem c_71 : checkTwoVarTree true (-425984) (950272) (32768) (32768) (-851968) (589824) (65536) (65536) t_71 = true := combine_splitY2 (by decide) c_67 c_70
private def t_72 : TwoVarTree := .splitX2 t_62 t_71
private theorem c_72 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (-851968) (589824) (65536) (65536) t_72 = true := combine_splitX2 (by decide) c_62 c_71
private def t_73 : TwoVarTree := .splitX3 t_61 t_72
private theorem c_73 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (-917504) (589824) (131072) (65536) t_73 = true := combine_splitX3 (by decide) c_61 c_72
private def t_74 : TwoVarTree := .skip
private theorem c_74 : checkTwoVarTree true (-458752) (1015808) (65536) (32768) (-917504) (589824) (131072) (65536) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitY2 t_73 t_74
private theorem c_75 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (-917504) (589824) (131072) (65536) t_75 = true := combine_splitY2 (by decide) c_73 c_74
private def t_76 : TwoVarTree := .skip
private theorem c_76 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (-983040) (720896) (65536) (65536) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨89,-35⟩ 7) (.splitY3 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨29,-13⟩ 3) (.leaf ⟨0,0⟩ ⟨143,64⟩ ⟨112,2⟩ 3))) .skip)) .skip)
private theorem c_77 : checkTwoVarTree true (-491520) (950272) (32768) (32768) (-851968) (720896) (65536) (65536) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨36,0⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨64,2⟩ ⟨25,-11⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨102,0⟩ ⟨13,-6⟩ 4) (.leaf ⟨0,0⟩ ⟨78,0⟩ ⟨13,-7⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨88,0⟩ ⟨29,-14⟩ 5) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨13,-7⟩ 4)))) .skip)
private theorem c_78 : checkTwoVarTree true (-425984) (950272) (32768) (32768) (-851968) (720896) (65536) (65536) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitX2 t_77 t_78
private theorem c_79 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (-851968) (720896) (65536) (65536) t_79 = true := combine_splitX2 (by decide) c_77 c_78
private def t_80 : TwoVarTree := .skip
private theorem c_80 : checkTwoVarTree true (-458752) (1015808) (65536) (32768) (-851968) (720896) (65536) (65536) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitY2 t_79 t_80
private theorem c_81 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (-851968) (720896) (65536) (65536) t_81 = true := combine_splitY2 (by decide) c_79 c_80
private def t_82 : TwoVarTree := .splitX3 t_76 t_81
private theorem c_82 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (-917504) (720896) (131072) (65536) t_82 = true := combine_splitX3 (by decide) c_76 c_81
private def t_83 : TwoVarTree := .splitY3 t_75 t_82
private theorem c_83 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (-917504) (655360) (131072) (131072) t_83 = true := combine_splitY3 (by decide) c_75 c_82
private def t_84 : TwoVarTree := .skip
private theorem c_84 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (-983040) (589824) (65536) (65536) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-76⟩ ⟨10,-17⟩ 3) (.leaf ⟨1,0⟩ ⟨218,-38⟩ ⟨13,-19⟩ 4))) .skip) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨218,-42⟩ ⟨21,-27⟩ 4) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨59,-5⟩ ⟨6,-9⟩ 7)))) (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip)) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-54⟩ ⟨11,-17⟩ 3) (.leaf ⟨1,0⟩ ⟨214,-50⟩ ⟨10,-17⟩ 4))) .skip)))
private theorem c_85 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-884736) (557056) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨71,-15⟩ ⟨2,-6⟩ 6) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨118,2⟩ ⟨8,-9⟩ 3) (.leaf ⟨0,0⟩ ⟨92,0⟩ ⟨8,-9⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨158,-30⟩ ⟨4,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨42,-10⟩ ⟨1,-3⟩ 5)))
private theorem c_86 : checkTwoVarTree true (-376832) (933888) (16384) (16384) (-819200) (557056) (32768) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨218,-34⟩ ⟨11,-13⟩ 3) (.leaf ⟨0,0⟩ ⟨184,-52⟩ ⟨3,-13⟩ 2)) (.splitX3 (.leaf ⟨1,0⟩ ⟨218,-48⟩ ⟨11,-20⟩ 7) (.leaf ⟨0,0⟩ ⟨33,-10⟩ ⟨1,-3⟩ 3)))
private theorem c_87 : checkTwoVarTree true (-344064) (925696) (16384) (8192) (-819200) (557056) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨108,0⟩ ⟨8,-9⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨34,0⟩ ⟨3,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨74,4⟩ ⟨8,-9⟩ 3)) (.leaf ⟨0,0⟩ ⟨156,-24⟩ ⟨4,-5⟩ 2)))
private theorem c_88 : checkTwoVarTree true (-344064) (942080) (16384) (8192) (-819200) (557056) (32768) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitY2 t_87 t_88
private theorem c_89 : checkTwoVarTree true (-344064) (933888) (16384) (16384) (-819200) (557056) (32768) (32768) t_89 = true := combine_splitY2 (by decide) c_87 c_88
private def t_90 : TwoVarTree := .splitX2 t_86 t_89
private theorem c_90 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-819200) (557056) (32768) (32768) t_90 = true := combine_splitX2 (by decide) c_86 c_89
private def t_91 : TwoVarTree := .splitX3 t_85 t_90
private theorem c_91 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-851968) (557056) (65536) (32768) t_91 = true := combine_splitX3 (by decide) c_85 c_90
private def t_92 : TwoVarTree := .skip
private theorem c_92 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-884736) (622592) (32768) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨96,12⟩ ⟨9,-8⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨218,-28⟩ ⟨5,-8⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨32,0⟩ ⟨1,-3⟩ 6))) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨76,0⟩ ⟨5,-6⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,38⟩ ⟨10,-7⟩ 5)))
private theorem c_93 : checkTwoVarTree true (-376832) (933888) (16384) (16384) (-819200) (622592) (32768) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨136,-32⟩ ⟨5,-12⟩ 2) (.leaf ⟨0,0⟩ ⟨130,-8⟩ ⟨9,-16⟩ 3))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨84,4⟩ ⟨9,-8⟩ 3) (.leaf ⟨1,0⟩ ⟨218,-66⟩ ⟨11,-24⟩ 3)) (.leaf ⟨0,0⟩ ⟨37,-8⟩ ⟨1,-3⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨130,-8⟩ ⟨5,-8⟩ 2) (.leaf ⟨0,0⟩ ⟨134,4⟩ ⟨9,-12⟩ 3)))))
private theorem c_94 : checkTwoVarTree true (-344064) (933888) (16384) (16384) (-819200) (622592) (32768) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitX2 t_93 t_94
private theorem c_95 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-819200) (622592) (32768) (32768) t_95 = true := combine_splitX2 (by decide) c_93 c_94
private def t_96 : TwoVarTree := .splitX3 t_92 t_95
private theorem c_96 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-851968) (622592) (65536) (32768) t_96 = true := combine_splitX3 (by decide) c_92 c_95
private def t_97 : TwoVarTree := .splitY3 t_91 t_96
private theorem c_97 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (-851968) (589824) (65536) (65536) t_97 = true := combine_splitY3 (by decide) c_91 c_96
private def t_98 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨60,8⟩ ⟨9,-9⟩ 3) (.leaf ⟨0,0⟩ ⟨98,8⟩ ⟨9,-9⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨94,4⟩ ⟨9,-10⟩ 3))) (.leaf ⟨0,0⟩ ⟨92,10⟩ ⟨9,-9⟩ 5))
private theorem c_98 : checkTwoVarTree true (-376832) (966656) (16384) (16384) (-884736) (557056) (32768) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨218,-22⟩ ⟨21,-25⟩ 3) (.leaf ⟨1,0⟩ ⟨218,-58⟩ ⟨11,-17⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨218,-8⟩ ⟨22,-24⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨106,16⟩ ⟨15,-20⟩ 3) (.leaf ⟨1,1⟩ ⟨218,0⟩ ⟨13,-10⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨108,0⟩ ⟨16,-19⟩ 3) (.leaf ⟨0,0⟩ ⟨86,0⟩ ⟨8,-11⟩ 3))))
private theorem c_99 : checkTwoVarTree true (-344064) (966656) (16384) (16384) (-884736) (557056) (32768) (32768) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitX2 t_98 t_99
private theorem c_100 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-884736) (557056) (32768) (32768) t_100 = true := combine_splitX2 (by decide) c_98 c_99
private def t_101 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨204,8⟩ ⟨7,-6⟩ 5) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨160,-44⟩ ⟨3,-9⟩ 3) (.leaf ⟨0,0⟩ ⟨152,-64⟩ ⟨3,-13⟩ 5)) (.leaf ⟨0,0⟩ ⟨168,-16⟩ ⟨4,-5⟩ 3)))
private theorem c_101 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-819200) (557056) (32768) (32768) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitX3 t_100 t_101
private theorem c_102 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-851968) (557056) (65536) (32768) t_102 = true := combine_splitX3 (by decide) c_100 c_101
private def t_103 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨136,12⟩ ⟨19,-16⟩ 4) .skip) (.leaf ⟨0,0⟩ ⟨88,-8⟩ ⟨9,-8⟩ 3)) (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨120,4⟩ ⟨17,-18⟩ 4) .skip)))
private theorem c_103 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-884736) (622592) (32768) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨200,-52⟩ ⟨7,-9⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 7)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨96,8⟩ ⟨9,-8⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨92,8⟩ ⟨9,-8⟩ 3) (.leaf ⟨0,0⟩ ⟨87,-22⟩ ⟨2,-4⟩ 3))) (.leaf ⟨0,0⟩ ⟨44,-17⟩ ⟨1,-2⟩ 4)))
private theorem c_104 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-819200) (622592) (32768) (32768) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitX3 t_103 t_104
private theorem c_105 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-851968) (622592) (65536) (32768) t_105 = true := combine_splitX3 (by decide) c_103 c_104
private def t_106 : TwoVarTree := .splitY3 t_102 t_105
private theorem c_106 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (-851968) (589824) (65536) (65536) t_106 = true := combine_splitY3 (by decide) c_102 c_105
private def t_107 : TwoVarTree := .splitY2 t_97 t_106
private theorem c_107 : checkTwoVarTree true (-360448) (950272) (32768) (32768) (-851968) (589824) (65536) (65536) t_107 = true := combine_splitY2 (by decide) c_97 c_106
private def t_108 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip)) .skip)) .skip)
private theorem c_108 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-884736) (557056) (32768) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨218,0⟩ ⟨10,-9⟩ 4) (.leaf ⟨1,1⟩ ⟨218,-10⟩ ⟨0,0⟩ 5)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨106,0⟩ ⟨8,-11⟩ 3) (.leaf ⟨1,1⟩ ⟨218,26⟩ ⟨9,-7⟩ 4)))) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨218,-32⟩ ⟨11,-17⟩ 3) (.leaf ⟨0,0⟩ ⟨150,-36⟩ ⟨4,-9⟩ 2)) (.splitX3 (.leaf ⟨1,0⟩ ⟨218,-20⟩ ⟨11,-13⟩ 4) (.leaf ⟨0,0⟩ ⟨78,0⟩ ⟨4,-5⟩ 3))))
private theorem c_109 : checkTwoVarTree true (-311296) (933888) (16384) (16384) (-819200) (557056) (32768) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨218,14⟩ ⟨10,-9⟩ 4) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨218,-18⟩ ⟨8,-9⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨218,14⟩ ⟨11,-9⟩ 2) (.leaf ⟨1,0⟩ ⟨218,2⟩ ⟨12,-20⟩ 3))))
private theorem c_110 : checkTwoVarTree true (-278528) (925696) (16384) (8192) (-819200) (557056) (32768) (32768) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨218,-2⟩ ⟨11,-13⟩ 3) (.leaf ⟨1,1⟩ ⟨212,-16⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-2⟩ ⟨10,-11⟩ 3) .skip) (.splitX2 (.leaf ⟨1,1⟩ ⟨208,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨178,0⟩ ⟨0,0⟩ 4))))
private theorem c_111 : checkTwoVarTree true (-278528) (942080) (16384) (8192) (-819200) (557056) (32768) (32768) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := .splitY2 t_110 t_111
private theorem c_112 : checkTwoVarTree true (-278528) (933888) (16384) (16384) (-819200) (557056) (32768) (32768) t_112 = true := combine_splitY2 (by decide) c_110 c_111
private def t_113 : TwoVarTree := .splitX2 t_109 t_112
private theorem c_113 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-819200) (557056) (32768) (32768) t_113 = true := combine_splitX2 (by decide) c_109 c_112
private def t_114 : TwoVarTree := .splitX3 t_108 t_113
private theorem c_114 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-851968) (557056) (65536) (32768) t_114 = true := combine_splitX3 (by decide) c_108 c_113
private def t_115 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨132,-40⟩ ⟨7,-23⟩ 5) (.leaf ⟨1,0⟩ ⟨216,20⟩ ⟨11,-8⟩ 3))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨110,16⟩ ⟨9,-11⟩ 3) (.leaf ⟨0,0⟩ ⟨100,0⟩ ⟨8,-13⟩ 3))) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨146,-32⟩ ⟨8,-23⟩ 4) .skip)))) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨218,6⟩ ⟨11,-9⟩ 2) (.leaf ⟨1,0⟩ ⟨218,24⟩ ⟨11,-9⟩ 3))) .skip))))
private theorem c_115 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-851968) (622592) (65536) (32768) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := .splitY3 t_114 t_115
private theorem c_116 : checkTwoVarTree true (-294912) (933888) (32768) (16384) (-851968) (589824) (65536) (65536) t_116 = true := combine_splitY3 (by decide) c_114 c_115
private def t_117 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨218,-48⟩ ⟨10,-17⟩ 6)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-82⟩ ⟨10,-21⟩ 3) .skip))) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨218,-82⟩ ⟨10,-24⟩ 4) (.leaf ⟨1,0⟩ ⟨218,-54⟩ ⟨10,-16⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨218,-84⟩ ⟨10,-21⟩ 3))))
private theorem c_117 : checkTwoVarTree true (-311296) (966656) (16384) (16384) (-884736) (557056) (32768) (32768) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-26⟩ ⟨10,-14⟩ 4) (.leaf ⟨1,0⟩ ⟨214,-8⟩ ⟨10,-14⟩ 5))) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨218,-36⟩ ⟨10,-16⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨218,-62⟩ ⟨10,-21⟩ 4))))
private theorem c_118 : checkTwoVarTree true (-278528) (966656) (16384) (16384) (-884736) (557056) (32768) (32768) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := .splitX2 t_117 t_118
private theorem c_119 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-884736) (557056) (32768) (32768) t_119 = true := combine_splitX2 (by decide) c_117 c_118
private def t_120 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨218,4⟩ ⟨11,-9⟩ 3) (.leaf ⟨1,0⟩ ⟨218,-36⟩ ⟨11,-17⟩ 2)) (.leaf ⟨0,0⟩ ⟨188,-44⟩ ⟨4,-13⟩ 2))) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 6))
private theorem c_120 : checkTwoVarTree true (-311296) (966656) (16384) (16384) (-819200) (557056) (32768) (32768) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨218,-44⟩ ⟨8,-13⟩ 2) (.leaf ⟨0,0⟩ ⟨160,-56⟩ ⟨2,-13⟩ 2)) (.splitX3 (.leaf ⟨1,0⟩ ⟨218,-24⟩ ⟨10,-13⟩ 3) (.leaf ⟨1,1⟩ ⟨218,-30⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨1,1⟩ ⟨218,-32⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨178,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨186,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨150,-30⟩ ⟨3,-11⟩ 2))))
private theorem c_121 : checkTwoVarTree true (-278528) (966656) (16384) (16384) (-819200) (557056) (32768) (32768) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := .splitX2 t_120 t_121
private theorem c_122 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-819200) (557056) (32768) (32768) t_122 = true := combine_splitX2 (by decide) c_120 c_121
private def t_123 : TwoVarTree := .splitX3 t_119 t_122
private theorem c_123 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-851968) (557056) (65536) (32768) t_123 = true := combine_splitX3 (by decide) c_119 c_122
private def t_124 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨114,4⟩ ⟨15,-21⟩ 4)) .skip)) .skip)
private theorem c_124 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-884736) (622592) (32768) (32768) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨72,0⟩ ⟨8,-9⟩ 3) (.leaf ⟨1,0⟩ ⟨218,-54⟩ ⟨11,-25⟩ 2)) (.leaf ⟨0,0⟩ ⟨160,16⟩ ⟨8,-9⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨144,8⟩ ⟨9,-12⟩ 3) (.leaf ⟨1,1⟩ ⟨218,4⟩ ⟨11,-9⟩ 3))))
private theorem c_125 : checkTwoVarTree true (-311296) (958464) (16384) (8192) (-819200) (622592) (32768) (32768) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨8,-9⟩ 4) (.leaf ⟨0,0⟩ ⟨156,-32⟩ ⟨4,-5⟩ 2)) (.splitX3 (.leaf ⟨0,0⟩ ⟨82,6⟩ ⟨8,-9⟩ 3) (.leaf ⟨0,0⟩ ⟨94,-20⟩ ⟨3,-4⟩ 3)))
private theorem c_126 : checkTwoVarTree true (-311296) (974848) (16384) (8192) (-819200) (622592) (32768) (32768) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := .splitY2 t_125 t_126
private theorem c_127 : checkTwoVarTree true (-311296) (966656) (16384) (16384) (-819200) (622592) (32768) (32768) t_127 = true := combine_splitY2 (by decide) c_125 c_126
private def t_128 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨218,-20⟩ ⟨13,-19⟩ 4) (.splitX2 (.leaf ⟨1,1⟩ ⟨208,-24⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨100,0⟩ ⟨8,-13⟩ 3))) (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨218,22⟩ ⟨11,-9⟩ 4) (.leaf ⟨1,0⟩ ⟨218,12⟩ ⟨11,-9⟩ 3))))
private theorem c_128 : checkTwoVarTree true (-278528) (958464) (16384) (8192) (-819200) (622592) (32768) (32768) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨72,2⟩ ⟨7,-10⟩ 3) (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨17,-22⟩ 4)) (.leaf ⟨0,0⟩ ⟨118,-38⟩ ⟨3,-12⟩ 3)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))
private theorem c_129 : checkTwoVarTree true (-278528) (974848) (16384) (8192) (-819200) (622592) (32768) (32768) t_129 = true := by decide +kernel
private def t_130 : TwoVarTree := .splitY2 t_128 t_129
private theorem c_130 : checkTwoVarTree true (-278528) (966656) (16384) (16384) (-819200) (622592) (32768) (32768) t_130 = true := combine_splitY2 (by decide) c_128 c_129
private def t_131 : TwoVarTree := .splitX2 t_127 t_130
private theorem c_131 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-819200) (622592) (32768) (32768) t_131 = true := combine_splitX2 (by decide) c_127 c_130
private def t_132 : TwoVarTree := .splitX3 t_124 t_131
private theorem c_132 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-851968) (622592) (65536) (32768) t_132 = true := combine_splitX3 (by decide) c_124 c_131
private def t_133 : TwoVarTree := .splitY3 t_123 t_132
private theorem c_133 : checkTwoVarTree true (-294912) (966656) (32768) (16384) (-851968) (589824) (65536) (65536) t_133 = true := combine_splitY3 (by decide) c_123 c_132
private def t_134 : TwoVarTree := .splitY2 t_116 t_133
private theorem c_134 : checkTwoVarTree true (-294912) (950272) (32768) (32768) (-851968) (589824) (65536) (65536) t_134 = true := combine_splitY2 (by decide) c_116 c_133
private def t_135 : TwoVarTree := .splitX2 t_107 t_134
private theorem c_135 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (-851968) (589824) (65536) (65536) t_135 = true := combine_splitX2 (by decide) c_107 c_134
private def t_136 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨176,-32⟩ ⟨9,-10⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨48,2⟩ ⟨4,-5⟩ 7) .skip)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨136,-36⟩ ⟨3,-3⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨13,-9⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨84,4⟩ ⟨9,-9⟩ 3) .skip)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨200,-40⟩ ⟨3,-2⟩ 3)))) .skip)
private theorem c_136 : checkTwoVarTree true (-360448) (1015808) (32768) (32768) (-851968) (589824) (65536) (65536) t_136 = true := by decide +kernel
private def t_137 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨218,-88⟩ ⟨10,-22⟩ 2) (.leaf ⟨1,1⟩ ⟨216,-16⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨46,4⟩ ⟨4,-5⟩ 5)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨218,-72⟩ ⟨10,-18⟩ 3) (.leaf ⟨1,0⟩ ⟨218,-78⟩ ⟨7,-16⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨16,-23⟩ 5))) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))
private theorem c_137 : checkTwoVarTree true (-294912) (999424) (32768) (16384) (-884736) (557056) (32768) (32768) t_137 = true := by decide +kernel
private def t_138 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨156,-28⟩ ⟨3,-6⟩ 4) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_138 : checkTwoVarTree true (-294912) (999424) (32768) (16384) (-819200) (557056) (32768) (32768) t_138 = true := by decide +kernel
private def t_139 : TwoVarTree := .splitX3 t_137 t_138
private theorem c_139 : checkTwoVarTree true (-294912) (999424) (32768) (16384) (-851968) (557056) (65536) (32768) t_139 = true := combine_splitX3 (by decide) c_137 c_138
private def t_140 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-20⟩ 5) .skip) (.leaf ⟨0,0⟩ ⟨80,8⟩ ⟨9,-9⟩ 3)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨200,-18⟩ ⟨15,-18⟩ 8)) .skip) (.leaf ⟨1,1⟩ ⟨218,-22⟩ ⟨22,-28⟩ 5))) (.splitX2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨148,-44⟩ ⟨3,-13⟩ 3))))
private theorem c_140 : checkTwoVarTree true (-294912) (999424) (32768) (16384) (-851968) (622592) (65536) (32768) t_140 = true := by decide +kernel
private def t_141 : TwoVarTree := .splitY3 t_139 t_140
private theorem c_141 : checkTwoVarTree true (-294912) (999424) (32768) (16384) (-851968) (589824) (65536) (65536) t_141 = true := combine_splitY3 (by decide) c_139 c_140
private def t_142 : TwoVarTree := .skip
private theorem c_142 : checkTwoVarTree true (-294912) (1032192) (32768) (16384) (-851968) (589824) (65536) (65536) t_142 = true := by decide +kernel
private def t_143 : TwoVarTree := .splitY2 t_141 t_142
private theorem c_143 : checkTwoVarTree true (-294912) (1015808) (32768) (32768) (-851968) (589824) (65536) (65536) t_143 = true := combine_splitY2 (by decide) c_141 c_142
private def t_144 : TwoVarTree := .splitX2 t_136 t_143
private theorem c_144 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (-851968) (589824) (65536) (65536) t_144 = true := combine_splitX2 (by decide) c_136 c_143
private def t_145 : TwoVarTree := .splitY2 t_135 t_144
private theorem c_145 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (-851968) (589824) (65536) (65536) t_145 = true := combine_splitY2 (by decide) c_135 c_144
private def t_146 : TwoVarTree := .splitX3 t_84 t_145
private theorem c_146 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (-917504) (589824) (131072) (65536) t_146 = true := combine_splitX3 (by decide) c_84 c_145
private def t_147 : TwoVarTree := .skip
private theorem c_147 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (-983040) (720896) (65536) (65536) t_147 = true := by decide +kernel
private def t_148 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨13,-7⟩ 4)) .skip)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-7⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨86,4⟩ ⟨5,-4⟩ 5) .skip) (.leaf ⟨0,0⟩ ⟨140,0⟩ ⟨13,-8⟩ 3))))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨134,0⟩ ⟨9,-12⟩ 5) .skip)) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨112,2⟩ ⟨9,-10⟩ 4)) .skip))))) .skip))
private theorem c_148 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (-851968) (720896) (65536) (65536) t_148 = true := by decide +kernel
private def t_149 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-7⟩ 2) (.leaf ⟨0,0⟩ ⟨104,0⟩ ⟨13,-8⟩ 3)) .skip)) .skip) (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨144,12⟩ ⟨13,-8⟩ 4) (.splitY2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨44,-2⟩ ⟨3,-3⟩ 3)))) .skip) .skip))
private theorem c_149 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (-851968) (720896) (65536) (65536) t_149 = true := by decide +kernel
private def t_150 : TwoVarTree := .splitY2 t_148 t_149
private theorem c_150 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (-851968) (720896) (65536) (65536) t_150 = true := combine_splitY2 (by decide) c_148 c_149
private def t_151 : TwoVarTree := .splitX3 t_147 t_150
private theorem c_151 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (-917504) (720896) (131072) (65536) t_151 = true := combine_splitX3 (by decide) c_147 c_150
private def t_152 : TwoVarTree := .splitY3 t_146 t_151
private theorem c_152 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (-917504) (655360) (131072) (131072) t_152 = true := combine_splitY3 (by decide) c_146 c_151
private def t_153 : TwoVarTree := .splitX2 t_83 t_152
private theorem c_153 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (-917504) (655360) (131072) (131072) t_153 = true := combine_splitX2 (by decide) c_83 c_152
private def t_154 : TwoVarTree := .splitY2 t_60 t_153
private theorem c_154 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (-917504) (655360) (131072) (131072) t_154 = true := combine_splitY2 (by decide) c_60 c_153

def s3_tree_85 : TwoVarTree := t_154
theorem s3_cert_85 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (-917504) (655360) (131072) (131072) s3_tree_85 = true := c_154

end DualSmale
