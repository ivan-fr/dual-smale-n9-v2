import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip) .skip)
private theorem c_0 : checkTwoVarTree true (-196608) (819200) (65536) (32768) (-753664) (557056) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))
private theorem c_1 : checkTwoVarTree true (-229376) (868352) (32768) (16384) (-753664) (557056) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨214,-72⟩ ⟨0,-8⟩ 3) (.leaf ⟨1,0⟩ ⟨208,-40⟩ ⟨1,-5⟩ 4)) (.leaf ⟨1,1⟩ ⟨218,-26⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨200,-16⟩ ⟨5,-12⟩ 4) .skip) (.splitX2 (.leaf ⟨1,1⟩ ⟨148,-16⟩ ⟨0,0⟩ 5) (.leaf ⟨1,1⟩ ⟨174,2⟩ ⟨2,-5⟩ 4))))
private theorem c_2 : checkTwoVarTree true (-245760) (892928) (16384) (8192) (-753664) (557056) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨172,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨218,-4⟩ ⟨7,-10⟩ 2)) (.leaf ⟨1,1⟩ ⟨184,-70⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨218,-4⟩ ⟨5,-8⟩ 4) (.leaf ⟨1,1⟩ ⟨218,-40⟩ ⟨0,0⟩ 4)))
private theorem c_3 : checkTwoVarTree true (-245760) (909312) (16384) (8192) (-753664) (557056) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-245760) (901120) (16384) (16384) (-753664) (557056) (32768) (32768) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨176,-40⟩ ⟨1,-5⟩ 5) (.leaf ⟨1,0⟩ ⟨218,46⟩ ⟨11,-15⟩ 4)) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨218,-10⟩ ⟨3,-8⟩ 4)))
private theorem c_5 : checkTwoVarTree true (-212992) (892928) (16384) (8192) (-753664) (557056) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨158,10⟩ ⟨4,-6⟩ 4) (.leaf ⟨1,0⟩ ⟨198,-72⟩ ⟨0,-8⟩ 3)) (.leaf ⟨1,1⟩ ⟨176,-50⟩ ⟨0,-2⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨192,0⟩ ⟨4,-7⟩ 4)) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_6 : checkTwoVarTree true (-212992) (909312) (16384) (8192) (-753664) (557056) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (-212992) (901120) (16384) (16384) (-753664) (557056) (32768) (32768) t_7 = true := combine_splitY2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitX2 t_4 t_7
private theorem c_8 : checkTwoVarTree true (-229376) (901120) (32768) (16384) (-753664) (557056) (32768) (32768) t_8 = true := combine_splitX2 (by decide) c_4 c_7
private def t_9 : TwoVarTree := .splitY2 t_1 t_8
private theorem c_9 : checkTwoVarTree true (-229376) (884736) (32768) (32768) (-753664) (557056) (32768) (32768) t_9 = true := combine_splitY2 (by decide) c_1 c_8
private def t_10 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨212,40⟩ ⟨9,-12⟩ 3)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨156,-12⟩ ⟨3,-6⟩ 3))) (.splitX2 (.leaf ⟨1,1⟩ ⟨158,16⟩ ⟨5,-7⟩ 5) (.leaf ⟨1,1⟩ ⟨150,20⟩ ⟨5,-9⟩ 5))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨216,86⟩ ⟨12,-11⟩ 4) (.leaf ⟨1,0⟩ ⟨154,0⟩ ⟨5,-8⟩ 3))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_10 : checkTwoVarTree true (-163840) (884736) (32768) (32768) (-753664) (540672) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨218,32⟩ ⟨10,-15⟩ 3)) .skip)) .skip))
private theorem c_11 : checkTwoVarTree true (-163840) (884736) (32768) (32768) (-770048) (573440) (16384) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨186,8⟩ ⟨4,-8⟩ 3) (.leaf ⟨1,1⟩ ⟨184,16⟩ ⟨4,-9⟩ 3)) (.leaf ⟨1,0⟩ ⟨154,2⟩ ⟨5,-10⟩ 3)) (.leaf ⟨1,1⟩ ⟨136,0⟩ ⟨2,-4⟩ 6)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨218,86⟩ ⟨13,-16⟩ 5) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨138,24⟩ ⟨4,-6⟩ 4))) (.splitX2 (.leaf ⟨1,1⟩ ⟨148,0⟩ ⟨1,-4⟩ 4) (.leaf ⟨1,1⟩ ⟨136,0⟩ ⟨1,-4⟩ 5)))))
private theorem c_12 : checkTwoVarTree true (-163840) (884736) (32768) (32768) (-737280) (573440) (16384) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX3 t_11 t_12
private theorem c_13 : checkTwoVarTree true (-163840) (884736) (32768) (32768) (-753664) (573440) (32768) (16384) t_13 = true := combine_splitX3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitY3 t_10 t_13
private theorem c_14 : checkTwoVarTree true (-163840) (884736) (32768) (32768) (-753664) (557056) (32768) (32768) t_14 = true := combine_splitY3 (by decide) c_10 c_13
private def t_15 : TwoVarTree := .splitX2 t_9 t_14
private theorem c_15 : checkTwoVarTree true (-196608) (884736) (65536) (32768) (-753664) (557056) (32768) (32768) t_15 = true := combine_splitX2 (by decide) c_9 c_14
private def t_16 : TwoVarTree := .splitY2 t_0 t_15
private theorem c_16 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-753664) (557056) (32768) (32768) t_16 = true := combine_splitY2 (by decide) c_0 c_15
private def t_17 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_17 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-688128) (557056) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX3 t_16 t_17
private theorem c_18 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-720896) (557056) (65536) (32768) t_18 = true := combine_splitX3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .skip
private theorem c_19 : checkTwoVarTree true (-196608) (819200) (65536) (32768) (-753664) (622592) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨212,-58⟩ ⟨0,-8⟩ 3) (.leaf ⟨1,0⟩ ⟨212,10⟩ ⟨7,-15⟩ 3)) (.splitX2 (.leaf ⟨1,1⟩ ⟨200,-24⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨180,2⟩ ⟨2,-6⟩ 5) (.splitY2 (.leaf ⟨1,1⟩ ⟨196,32⟩ ⟨5,-9⟩ 3) (.leaf ⟨1,1⟩ ⟨204,2⟩ ⟨3,-8⟩ 3))))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨212,26⟩ ⟨4,-8⟩ 5) .skip)) .skip))))
private theorem c_20 : checkTwoVarTree true (-229376) (884736) (32768) (32768) (-753664) (622592) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨138,0⟩ ⟨2,-5⟩ 4)) (.leaf ⟨1,0⟩ ⟨212,48⟩ ⟨11,-16⟩ 3))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨218,82⟩ ⟨14,-17⟩ 4) .skip))))) .skip)
private theorem c_21 : checkTwoVarTree true (-163840) (884736) (32768) (32768) (-753664) (622592) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-196608) (884736) (65536) (32768) (-753664) (622592) (32768) (32768) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitY2 t_19 t_22
private theorem c_23 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-753664) (622592) (32768) (32768) t_23 = true := combine_splitY2 (by decide) c_19 c_22
private def t_24 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) .skip) .skip)
private theorem c_24 : checkTwoVarTree true (-196608) (819200) (65536) (32768) (-688128) (622592) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))))
private theorem c_25 : checkTwoVarTree true (-229376) (868352) (32768) (16384) (-688128) (622592) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨208,72⟩ ⟨6,-9⟩ 4) (.leaf ⟨1,1⟩ ⟨218,52⟩ ⟨5,-9⟩ 3)) (.leaf ⟨0,0⟩ ⟨212,52⟩ ⟨1,-2⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨204,24⟩ ⟨1,-2⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨204,88⟩ ⟨5,-6⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))))
private theorem c_26 : checkTwoVarTree true (-245760) (901120) (16384) (16384) (-688128) (622592) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨218,2⟩ ⟨2,-9⟩ 7) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨178,28⟩ ⟨4,-9⟩ 3) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨32,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨79,0⟩ ⟨0,-3⟩ 3))))
private theorem c_27 : checkTwoVarTree true (-212992) (892928) (16384) (8192) (-688128) (622592) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨176,-58⟩ ⟨0,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨204,-44⟩ ⟨0,-8⟩ 4) (.leaf ⟨1,1⟩ ⟨192,-28⟩ ⟨0,-8⟩ 5)) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 3)))
private theorem c_28 : checkTwoVarTree true (-212992) (909312) (16384) (8192) (-688128) (622592) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitY2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (-212992) (901120) (16384) (16384) (-688128) (622592) (32768) (32768) t_29 = true := combine_splitY2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitX2 t_26 t_29
private theorem c_30 : checkTwoVarTree true (-229376) (901120) (32768) (16384) (-688128) (622592) (32768) (32768) t_30 = true := combine_splitX2 (by decide) c_26 c_29
private def t_31 : TwoVarTree := .splitY2 t_25 t_30
private theorem c_31 : checkTwoVarTree true (-229376) (884736) (32768) (32768) (-688128) (622592) (32768) (32768) t_31 = true := combine_splitY2 (by decide) c_25 c_30
private def t_32 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨172,66⟩ ⟨-1,-5⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨142,0⟩ ⟨0,-7⟩ 3)) .skip)) .skip)))
private theorem c_32 : checkTwoVarTree true (-163840) (868352) (32768) (16384) (-688128) (622592) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨112,0⟩ ⟨2,-5⟩ 3) (.leaf ⟨1,0⟩ ⟨144,0⟩ ⟨2,-5⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,6⟩ ⟨2,-7⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨124,20⟩ ⟨3,-7⟩ 4) (.splitY2 (.leaf ⟨0,0⟩ ⟨54,-8⟩ ⟨1,-6⟩ 4) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨3,-7⟩ 3)))))
private theorem c_33 : checkTwoVarTree true (-180224) (892928) (16384) (8192) (-688128) (622592) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨188,0⟩ ⟨2,-6⟩ 3) (.leaf ⟨0,0⟩ ⟨66,-2⟩ ⟨0,-1⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨128,8⟩ ⟨3,-6⟩ 3) (.leaf ⟨1,1⟩ ⟨124,0⟩ ⟨2,-6⟩ 4)) (.leaf ⟨0,0⟩ ⟨184,40⟩ ⟨3,-8⟩ 4)))
private theorem c_34 : checkTwoVarTree true (-180224) (909312) (16384) (8192) (-688128) (622592) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (-180224) (901120) (16384) (16384) (-688128) (622592) (32768) (32768) t_35 = true := combine_splitY2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨150,4⟩ ⟨3,-11⟩ 4) (.leaf ⟨1,1⟩ ⟨136,0⟩ ⟨1,-5⟩ 3)) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨136,0⟩ ⟨1,-5⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨144,16⟩ ⟨2,-7⟩ 3) (.leaf ⟨1,1⟩ ⟨144,16⟩ ⟨2,-7⟩ 3))))
private theorem c_36 : checkTwoVarTree true (-147456) (892928) (16384) (8192) (-688128) (622592) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨144,-12⟩ ⟨1,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨192,0⟩ ⟨1,-7⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨120,0⟩ ⟨2,-6⟩ 4) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨162,0⟩ ⟨1,-6⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨184,-24⟩ ⟨3,-12⟩ 3) (.leaf ⟨1,1⟩ ⟨200,0⟩ ⟨1,-7⟩ 2))))
private theorem c_37 : checkTwoVarTree true (-147456) (909312) (16384) (8192) (-688128) (622592) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (-147456) (901120) (16384) (16384) (-688128) (622592) (32768) (32768) t_38 = true := combine_splitY2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitX2 t_35 t_38
private theorem c_39 : checkTwoVarTree true (-163840) (901120) (32768) (16384) (-688128) (622592) (32768) (32768) t_39 = true := combine_splitX2 (by decide) c_35 c_38
private def t_40 : TwoVarTree := .splitY2 t_32 t_39
private theorem c_40 : checkTwoVarTree true (-163840) (884736) (32768) (32768) (-688128) (622592) (32768) (32768) t_40 = true := combine_splitY2 (by decide) c_32 c_39
private def t_41 : TwoVarTree := .splitX2 t_31 t_40
private theorem c_41 : checkTwoVarTree true (-196608) (884736) (65536) (32768) (-688128) (622592) (32768) (32768) t_41 = true := combine_splitX2 (by decide) c_31 c_40
private def t_42 : TwoVarTree := .splitY2 t_24 t_41
private theorem c_42 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-688128) (622592) (32768) (32768) t_42 = true := combine_splitY2 (by decide) c_24 c_41
private def t_43 : TwoVarTree := .splitX3 t_23 t_42
private theorem c_43 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-720896) (622592) (65536) (32768) t_43 = true := combine_splitX3 (by decide) c_23 c_42
private def t_44 : TwoVarTree := .splitY3 t_18 t_43
private theorem c_44 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-720896) (589824) (65536) (65536) t_44 = true := combine_splitY3 (by decide) c_18 c_43
private def t_45 : TwoVarTree := .skip
private theorem c_45 : checkTwoVarTree true (-65536) (819200) (65536) (32768) (-753664) (557056) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨134,4⟩ ⟨3,-4⟩ 3) (.leaf ⟨1,1⟩ ⟨156,24⟩ ⟨5,-8⟩ 4)) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨152,32⟩ ⟨5,-8⟩ 4)))) (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨138,24⟩ ⟨4,-6⟩ 4) (.leaf ⟨1,1⟩ ⟨148,32⟩ ⟨4,-8⟩ 5))) .skip))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_46 : checkTwoVarTree true (-98304) (884736) (32768) (32768) (-753664) (540672) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨120,0⟩ ⟨1,-3⟩ 5) (.leaf ⟨1,0⟩ ⟨218,54⟩ ⟨8,-11⟩ 4))) (.splitY2 .skip (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨190,0⟩ ⟨4,-11⟩ 3) (.splitY3 (.leaf ⟨1,0⟩ ⟨204,-78⟩ ⟨0,-8⟩ 2) (.leaf ⟨1,0⟩ ⟨148,0⟩ ⟨1,-3⟩ 2))) (.leaf ⟨1,1⟩ ⟨180,68⟩ ⟨3,-4⟩ 5))))))
private theorem c_47 : checkTwoVarTree true (-98304) (884736) (32768) (32768) (-753664) (573440) (32768) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY3 t_46 t_47
private theorem c_48 : checkTwoVarTree true (-98304) (884736) (32768) (32768) (-753664) (557056) (32768) (32768) t_48 = true := combine_splitY3 (by decide) c_46 c_47
private def t_49 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨138,16⟩ ⟨3,-8⟩ 7) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨122,0⟩ ⟨2,-3⟩ 3)))) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip)) .skip))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨128,0⟩ ⟨-1,-13⟩ ⟨0,0⟩ 4) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨140,0⟩ ⟨2,-4⟩ 4) (.leaf ⟨128,0⟩ ⟨0,-13⟩ ⟨0,0⟩ 4))) .skip)))))
private theorem c_49 : checkTwoVarTree true (-32768) (884736) (32768) (32768) (-753664) (557056) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX2 t_48 t_49
private theorem c_50 : checkTwoVarTree true (-65536) (884736) (65536) (32768) (-753664) (557056) (32768) (32768) t_50 = true := combine_splitX2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitY2 t_45 t_50
private theorem c_51 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-753664) (557056) (32768) (32768) t_51 = true := combine_splitY2 (by decide) c_45 c_50
private def t_52 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 8)
private theorem c_52 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-688128) (557056) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX3 t_51 t_52
private theorem c_53 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-720896) (557056) (65536) (32768) t_53 = true := combine_splitX3 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .skip
private theorem c_54 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-753664) (622592) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .skip
private theorem c_55 : checkTwoVarTree true (-65536) (819200) (65536) (32768) (-688128) (622592) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitX3 .skip (.leaf ⟨136,36⟩ ⟨-1,-3⟩ ⟨0,0⟩ 2))
private theorem c_56 : checkTwoVarTree true (-98304) (868352) (32768) (16384) (-688128) (606208) (32768) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨122,16⟩ ⟨3,-6⟩ 4) (.leaf ⟨1,1⟩ ⟨124,16⟩ ⟨3,-6⟩ 6)) (.leaf ⟨64,24⟩ ⟨-1,-5⟩ ⟨0,0⟩ 5)) (.splitX3 (.leaf ⟨1,1⟩ ⟨172,16⟩ ⟨3,-7⟩ 4) (.leaf ⟨1,2⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_57 : checkTwoVarTree true (-114688) (901120) (16384) (16384) (-688128) (606208) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨136,0⟩ ⟨2,-7⟩ 5)) .skip) (.leaf ⟨86,36⟩ ⟨-1,-6⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨176,8⟩ ⟨3,-8⟩ 4) (.leaf ⟨1,0⟩ ⟨184,-32⟩ ⟨1,-7⟩ 3)) (.leaf ⟨1,2⟩ ⟨156,0⟩ ⟨1,-4⟩ 4)))
private theorem c_58 : checkTwoVarTree true (-81920) (901120) (16384) (16384) (-688128) (606208) (32768) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (-98304) (901120) (32768) (16384) (-688128) (606208) (32768) (16384) t_59 = true := combine_splitX2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .splitY2 t_56 t_59
private theorem c_60 : checkTwoVarTree true (-98304) (884736) (32768) (32768) (-688128) (606208) (32768) (16384) t_60 = true := combine_splitY2 (by decide) c_56 c_59
private def t_61 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨126,-2⟩ ⟨0,-5⟩ 4) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨160,20⟩ ⟨3,-9⟩ 3))) (.splitX2 (.leaf ⟨1,1⟩ ⟨200,2⟩ ⟨1,-7⟩ 3) (.leaf ⟨1,1⟩ ⟨200,24⟩ ⟨3,-9⟩ 3))) (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨176,24⟩ ⟨3,-9⟩ 3)) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨138,20⟩ ⟨3,-7⟩ 3))) (.leaf ⟨1,1⟩ ⟨182,74⟩ ⟨7,-9⟩ 3)))))
private theorem c_61 : checkTwoVarTree true (-98304) (884736) (32768) (32768) (-688128) (638976) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitY3 t_60 t_61
private theorem c_62 : checkTwoVarTree true (-98304) (884736) (32768) (32768) (-688128) (622592) (32768) (32768) t_62 = true := combine_splitY3 (by decide) c_60 c_61
private def t_63 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨178,0⟩ ⟨1,-7⟩ 6) (.splitY2 (.leaf ⟨1,2⟩ ⟨218,70⟩ ⟨7,-10⟩ 4) (.leaf ⟨1,1⟩ ⟨168,-16⟩ ⟨0,-5⟩ 3)))) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨110,0⟩ ⟨2,-4⟩ 5)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨116,0⟩ ⟨1,-4⟩ 7) (.leaf ⟨1,0⟩ ⟨196,-32⟩ ⟨0,-7⟩ 3))) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨136,0⟩ ⟨2,-6⟩ 4))))))
private theorem c_63 : checkTwoVarTree true (-32768) (884736) (32768) (32768) (-688128) (622592) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitX2 t_62 t_63
private theorem c_64 : checkTwoVarTree true (-65536) (884736) (65536) (32768) (-688128) (622592) (32768) (32768) t_64 = true := combine_splitX2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := .splitY2 t_55 t_64
private theorem c_65 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-688128) (622592) (32768) (32768) t_65 = true := combine_splitY2 (by decide) c_55 c_64
private def t_66 : TwoVarTree := .splitX3 t_54 t_65
private theorem c_66 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-720896) (622592) (65536) (32768) t_66 = true := combine_splitX3 (by decide) c_54 c_65
private def t_67 : TwoVarTree := .splitY3 t_53 t_66
private theorem c_67 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-720896) (589824) (65536) (65536) t_67 = true := combine_splitY3 (by decide) c_53 c_66
private def t_68 : TwoVarTree := .splitX2 t_44 t_67
private theorem c_68 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (-720896) (589824) (65536) (65536) t_68 = true := combine_splitX2 (by decide) c_44 c_67

def s3_tree_91 : TwoVarTree := t_68
theorem s3_cert_91 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (-720896) (589824) (65536) (65536) s3_tree_91 = true := c_68

end DualSmale
