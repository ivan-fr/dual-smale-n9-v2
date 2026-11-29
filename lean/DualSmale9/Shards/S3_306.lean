import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_0 : checkTwoVarTree true (557056) (671744) (32768) (16384) (-196608) (819200) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitX2 (.splitY2 .skip (.splitX3 (.splitX2 .skip (.leaf ⟨2,7⟩ ⟨16,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨64,0⟩ ⟨25,-59⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX3 (.leaf ⟨128,0⟩ ⟨56,-115⟩ ⟨0,0⟩ 4) (.leaf ⟨104,0⟩ ⟨97,-193⟩ ⟨-7,-14⟩ 3)) (.splitX3 (.leaf ⟨8,14⟩ ⟨128,0⟩ ⟨0,-3⟩ 2) (.leaf ⟨15,36⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨11,14⟩ ⟨202,0⟩ ⟨1,-3⟩ 5))))))
private theorem c_1 : checkTwoVarTree true (557056) (671744) (32768) (16384) (-229376) (884736) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨29,55⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 (.splitY3 (.leaf ⟨64,0⟩ ⟨29,-57⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨4,5⟩ ⟨48,-4⟩ ⟨0,-1⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨4,6⟩ ⟨80,0⟩ ⟨0,-1⟩ 4)) (.splitX2 (.leaf ⟨11,8⟩ ⟨136,-38⟩ ⟨0,-4⟩ 3) (.leaf ⟨4,5⟩ ⟨68,-4⟩ ⟨0,-1⟩ 3))))))
private theorem c_2 : checkTwoVarTree true (557056) (671744) (32768) (16384) (-163840) (884736) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (557056) (671744) (32768) (16384) (-196608) (884736) (65536) (32768) t_3 = true := combine_splitX3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitY3 t_0 t_3
private theorem c_4 : checkTwoVarTree true (557056) (671744) (32768) (16384) (-196608) (851968) (65536) (65536) t_4 = true := combine_splitY3 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨46,-119⟩ ⟨0,0⟩ 2) (.leaf ⟨38,0⟩ ⟨104,-181⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨51,-117⟩ ⟨0,0⟩ 2))
private theorem c_5 : checkTwoVarTree true (557056) (704512) (32768) (16384) (-196608) (819200) (65536) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨8,15⟩ ⟨168,0⟩ ⟨1,-3⟩ 4) (.leaf ⟨17,18⟩ ⟨192,-40⟩ ⟨2,-4⟩ 3)) (.leaf ⟨128,0⟩ ⟨48,-119⟩ ⟨0,0⟩ 2)) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨3,5⟩ ⟨72,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨4,5⟩ ⟨80,-8⟩ ⟨0,-1⟩ 2)) (.leaf ⟨16,37⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨7,8⟩ ⟨160,-24⟩ ⟨1,-4⟩ 4)))))
private theorem c_6 : checkTwoVarTree true (540672) (704512) (16384) (16384) (-229376) (884736) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY3 (.leaf ⟨4,5⟩ ⟨68,-4⟩ ⟨0,-1⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨8,9⟩ ⟨160,-32⟩ ⟨1,-3⟩ 3)) (.splitX2 (.leaf ⟨8,11⟩ ⟨176,-20⟩ ⟨1,-4⟩ 3) (.leaf ⟨4,5⟩ ⟨88,-4⟩ ⟨0,-1⟩ 3))))
private theorem c_7 : checkTwoVarTree true (573440) (696320) (16384) (8192) (-229376) (884736) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY3 (.leaf ⟨4,5⟩ ⟨72,-8⟩ ⟨0,-1⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨7,8⟩ ⟨176,-16⟩ ⟨1,-3⟩ 3) (.leaf ⟨11,12⟩ ⟨190,-16⟩ ⟨1,-2⟩ 3)) (.splitX2 (.leaf ⟨5,10⟩ ⟨140,8⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨132,0⟩ ⟨1,-2⟩ 3))))
private theorem c_8 : checkTwoVarTree true (573440) (712704) (16384) (8192) (-229376) (884736) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (573440) (704512) (16384) (16384) (-229376) (884736) (32768) (32768) t_9 = true := combine_splitY2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitX2 t_6 t_9
private theorem c_10 : checkTwoVarTree true (557056) (704512) (32768) (16384) (-229376) (884736) (32768) (32768) t_10 = true := combine_splitX2 (by decide) c_6 c_9
private def t_11 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨64,0⟩ ⟨25,-59⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨10,10⟩ ⟨144,-28⟩ ⟨1,-5⟩ 5)))) (.splitY3 (.leaf ⟨10,11⟩ ⟨146,-22⟩ ⟨-1,-2⟩ 4) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨10,8⟩ ⟨184,-52⟩ ⟨-1,-4⟩ 3)) (.leaf ⟨8,10⟩ ⟨176,-16⟩ ⟨1,-4⟩ 3)) (.splitX2 (.leaf ⟨15,36⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨8,10⟩ ⟨160,-24⟩ ⟨1,-5⟩ 3)))))
private theorem c_11 : checkTwoVarTree true (540672) (704512) (16384) (16384) (-163840) (884736) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY3 (.leaf ⟨6,8⟩ ⟨88,0⟩ ⟨1,-2⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨8,10⟩ ⟨160,-16⟩ ⟨1,-4⟩ 3) (.leaf ⟨14,11⟩ ⟨200,-44⟩ ⟨1,-4⟩ 2)) (.splitX2 (.leaf ⟨3,5⟩ ⟨68,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨9,10⟩ ⟨144,-24⟩ ⟨0,-3⟩ 2))))
private theorem c_12 : checkTwoVarTree true (573440) (696320) (16384) (8192) (-163840) (884736) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY3 (.leaf ⟨5,10⟩ ⟨104,16⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨8,8⟩ ⟨160,-18⟩ ⟨1,-4⟩ 2) (.leaf ⟨4,5⟩ ⟨88,-8⟩ ⟨0,-1⟩ 2)) (.leaf ⟨11,8⟩ ⟨160,-38⟩ ⟨0,-3⟩ 3)))
private theorem c_13 : checkTwoVarTree true (573440) (712704) (16384) (8192) (-163840) (884736) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (573440) (704512) (16384) (16384) (-163840) (884736) (32768) (32768) t_14 = true := combine_splitY2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitX2 t_11 t_14
private theorem c_15 : checkTwoVarTree true (557056) (704512) (32768) (16384) (-163840) (884736) (32768) (32768) t_15 = true := combine_splitX2 (by decide) c_11 c_14
private def t_16 : TwoVarTree := .splitX3 t_10 t_15
private theorem c_16 : checkTwoVarTree true (557056) (704512) (32768) (16384) (-196608) (884736) (65536) (32768) t_16 = true := combine_splitX3 (by decide) c_10 c_15
private def t_17 : TwoVarTree := .splitY3 t_5 t_16
private theorem c_17 : checkTwoVarTree true (557056) (704512) (32768) (16384) (-196608) (851968) (65536) (65536) t_17 = true := combine_splitY3 (by decide) c_5 c_16
private def t_18 : TwoVarTree := .splitY2 t_4 t_17
private theorem c_18 : checkTwoVarTree true (557056) (688128) (32768) (32768) (-196608) (851968) (65536) (65536) t_18 = true := combine_splitY2 (by decide) c_4 c_17
private def t_19 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨63,-112⟩ ⟨0,0⟩ 2) (.leaf ⟨19,29⟩ ⟨120,8⟩ ⟨0,0⟩ 3))
private theorem c_19 : checkTwoVarTree true (622592) (671744) (32768) (16384) (-196608) (819200) (65536) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨10,17⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨8,9⟩ ⟨120,-6⟩ ⟨1,-2⟩ 2)) (.leaf ⟨9,11⟩ ⟨128,0⟩ ⟨1,-3⟩ 4))) (.splitY3 (.leaf ⟨9,10⟩ ⟨120,-8⟩ ⟨0,-1⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨8,17⟩ ⟨194,34⟩ ⟨3,-3⟩ 2) (.leaf ⟨9,11⟩ ⟨168,-8⟩ ⟨1,-2⟩ 2)) (.splitX2 (.leaf ⟨10,12⟩ ⟨156,-4⟩ ⟨2,-3⟩ 2) (.leaf ⟨11,12⟩ ⟨176,0⟩ ⟨2,-3⟩ 2)))))
private theorem c_20 : checkTwoVarTree true (606208) (671744) (16384) (16384) (-229376) (884736) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨13,20⟩ ⟨180,16⟩ ⟨0,0⟩ 3) (.leaf ⟨13,11⟩ ⟨180,-16⟩ ⟨1,-2⟩ 5)) (.leaf ⟨10,10⟩ ⟨144,-16⟩ ⟨0,-1⟩ 4))
private theorem c_21 : checkTwoVarTree true (638976) (671744) (16384) (16384) (-229376) (884736) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (622592) (671744) (32768) (16384) (-229376) (884736) (32768) (32768) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨3,5⟩ ⟨34,4⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨5,5⟩ ⟨68,-10⟩ ⟨0,-1⟩ 6) (.leaf ⟨6,10⟩ ⟨104,12⟩ ⟨1,-2⟩ 3))) (.splitY3 (.leaf ⟨7,10⟩ ⟨88,4⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨9,10⟩ ⟨144,-8⟩ ⟨1,-2⟩ 4) (.leaf ⟨9,10⟩ ⟨134,0⟩ ⟨1,-2⟩ 3)))) (.splitY2 (.leaf ⟨5,5⟩ ⟨52,-8⟩ ⟨0,-1⟩ 3) (.leaf ⟨3,5⟩ ⟨52,12⟩ ⟨0,0⟩ 4)))
private theorem c_23 : checkTwoVarTree true (622592) (671744) (32768) (16384) (-163840) (884736) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX3 t_22 t_23
private theorem c_24 : checkTwoVarTree true (622592) (671744) (32768) (16384) (-196608) (884736) (65536) (32768) t_24 = true := combine_splitX3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitY3 t_19 t_24
private theorem c_25 : checkTwoVarTree true (622592) (671744) (32768) (16384) (-196608) (851968) (65536) (65536) t_25 = true := combine_splitY3 (by decide) c_19 c_24
private def t_26 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨61,-113⟩ ⟨0,0⟩ 4)
private theorem c_26 : checkTwoVarTree true (622592) (704512) (32768) (16384) (-196608) (819200) (65536) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨13,20⟩ ⟨184,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨9,12⟩ ⟨200,8⟩ ⟨1,-2⟩ 5) (.leaf ⟨5,5⟩ ⟨80,-16⟩ ⟨0,-1⟩ 3))) (.splitY3 (.leaf ⟨3,5⟩ ⟨64,8⟩ ⟨0,0⟩ 2) (.leaf ⟨3,5⟩ ⟨80,8⟩ ⟨0,-1⟩ 3))) (.splitY2 (.leaf ⟨8,10⟩ ⟨144,8⟩ ⟨1,-1⟩ 4) (.leaf ⟨7,10⟩ ⟨144,16⟩ ⟨0,0⟩ 3)))
private theorem c_27 : checkTwoVarTree true (622592) (704512) (32768) (16384) (-229376) (884736) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨13,20⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.leaf ⟨3,5⟩ ⟨60,4⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,1⟩ ⟨14,0⟩ ⟨0,0⟩ 4))
private theorem c_28 : checkTwoVarTree true (622592) (704512) (32768) (16384) (-163840) (884736) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX3 t_27 t_28
private theorem c_29 : checkTwoVarTree true (622592) (704512) (32768) (16384) (-196608) (884736) (65536) (32768) t_29 = true := combine_splitX3 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitY3 t_26 t_29
private theorem c_30 : checkTwoVarTree true (622592) (704512) (32768) (16384) (-196608) (851968) (65536) (65536) t_30 = true := combine_splitY3 (by decide) c_26 c_29
private def t_31 : TwoVarTree := .splitY2 t_25 t_30
private theorem c_31 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-196608) (851968) (65536) (65536) t_31 = true := combine_splitY2 (by decide) c_25 c_30
private def t_32 : TwoVarTree := .splitX2 t_18 t_31
private theorem c_32 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-196608) (851968) (65536) (65536) t_32 = true := combine_splitX2 (by decide) c_18 c_31
private def t_33 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_33 : checkTwoVarTree true (557056) (671744) (32768) (16384) (-65536) (819200) (65536) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY2 .skip (.splitY3 (.leaf ⟨128,0⟩ ⟨53,-117⟩ ⟨0,0⟩ 2) .skip))
private theorem c_34 : checkTwoVarTree true (540672) (671744) (16384) (16384) (-98304) (884736) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨17,27⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 .skip (.leaf ⟨9,10⟩ ⟨120,-16⟩ ⟨-1,-2⟩ 3)) (.splitX2 .skip (.leaf ⟨11,14⟩ ⟨132,-8⟩ ⟨2,-5⟩ 3)))) (.splitY3 (.leaf ⟨16,0⟩ ⟨49,-73⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨13,8⟩ ⟨136,-50⟩ ⟨0,-5⟩ 3) (.leaf ⟨3,5⟩ ⟨56,4⟩ ⟨0,-1⟩ 2)) (.splitX2 (.leaf ⟨8,10⟩ ⟨116,-6⟩ ⟨0,-3⟩ 3) (.leaf ⟨11,8⟩ ⟨112,-30⟩ ⟨0,-2⟩ 3)))))
private theorem c_35 : checkTwoVarTree true (573440) (671744) (16384) (16384) (-98304) (884736) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX2 t_34 t_35
private theorem c_36 : checkTwoVarTree true (557056) (671744) (32768) (16384) (-98304) (884736) (32768) (32768) t_36 = true := combine_splitX2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := (.splitY2 .skip (.splitY3 (.leaf ⟨19,35⟩ ⟨144,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨19,33⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitX2 .skip (.leaf ⟨10,17⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))))
private theorem c_37 : checkTwoVarTree true (540672) (671744) (16384) (16384) (-32768) (884736) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨23,34⟩ ⟨152,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨11,12⟩ ⟨106,-18⟩ ⟨1,-3⟩ 3)) (.splitX2 .skip (.leaf ⟨11,12⟩ ⟨98,-18⟩ ⟨1,-3⟩ 3)))) (.splitY3 (.leaf ⟨13,20⟩ ⟨96,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨11,10⟩ ⟨112,-30⟩ ⟨0,-4⟩ 3) (.leaf ⟨13,19⟩ ⟨142,-4⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨13,10⟩ ⟨112,-40⟩ ⟨0,-3⟩ 4) (.leaf ⟨13,19⟩ ⟨160,0⟩ ⟨0,0⟩ 3)))))
private theorem c_38 : checkTwoVarTree true (573440) (671744) (16384) (16384) (-32768) (884736) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (557056) (671744) (32768) (16384) (-32768) (884736) (32768) (32768) t_39 = true := combine_splitX2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitX3 t_36 t_39
private theorem c_40 : checkTwoVarTree true (557056) (671744) (32768) (16384) (-65536) (884736) (65536) (32768) t_40 = true := combine_splitX3 (by decide) c_36 c_39
private def t_41 : TwoVarTree := .splitY3 t_33 t_40
private theorem c_41 : checkTwoVarTree true (557056) (671744) (32768) (16384) (-65536) (851968) (65536) (65536) t_41 = true := combine_splitY3 (by decide) c_33 c_40
private def t_42 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨53,-116⟩ ⟨0,0⟩ 2)
private theorem c_42 : checkTwoVarTree true (557056) (704512) (32768) (16384) (-65536) (819200) (65536) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY3 (.leaf ⟨9,18⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨10,10⟩ ⟨144,-24⟩ ⟨1,-6⟩ 4)) (.splitX2 (.splitY2 .skip (.leaf ⟨16,35⟩ ⟨150,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨11,10⟩ ⟨144,-38⟩ ⟨-1,-3⟩ 4))))
private theorem c_43 : checkTwoVarTree true (540672) (696320) (16384) (8192) (-98304) (884736) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY3 (.leaf ⟨12,19⟩ ⟨176,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨10,11⟩ ⟨160,-36⟩ ⟨-1,-3⟩ 6) (.leaf ⟨10,10⟩ ⟨152,-28⟩ ⟨1,-6⟩ 3)) (.splitX2 (.leaf ⟨9,20⟩ ⟨180,8⟩ ⟨1,-4⟩ 4) (.leaf ⟨7,10⟩ ⟨136,-8⟩ ⟨1,-4⟩ 3))))
private theorem c_44 : checkTwoVarTree true (540672) (712704) (16384) (8192) (-98304) (884736) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitY2 t_43 t_44
private theorem c_45 : checkTwoVarTree true (540672) (704512) (16384) (16384) (-98304) (884736) (32768) (32768) t_45 = true := combine_splitY2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨12,21⟩ ⟨160,16⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨11,10⟩ ⟨136,-30⟩ ⟨0,-3⟩ 4) (.leaf ⟨11,10⟩ ⟨128,-30⟩ ⟨0,-2⟩ 5))) (.leaf ⟨12,21⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_46 : checkTwoVarTree true (573440) (704512) (16384) (16384) (-98304) (884736) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX2 t_45 t_46
private theorem c_47 : checkTwoVarTree true (557056) (704512) (32768) (16384) (-98304) (884736) (32768) (32768) t_47 = true := combine_splitX2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitY3 (.leaf ⟨10,21⟩ ⟨104,8⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨17,35⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨5,5⟩ ⟨66,-13⟩ ⟨0,-2⟩ 4)) (.splitX2 (.leaf ⟨17,35⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨11,20⟩ ⟨124,-4⟩ ⟨0,0⟩ 4))))
private theorem c_48 : checkTwoVarTree true (540672) (696320) (16384) (8192) (-32768) (884736) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY3 (.leaf ⟨13,21⟩ ⟨160,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨9,21⟩ ⟨130,0⟩ ⟨0,0⟩ 4) (.leaf ⟨10,21⟩ ⟨168,8⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨3,7⟩ ⟨48,0⟩ ⟨0,0⟩ 4) (.leaf ⟨10,21⟩ ⟨192,24⟩ ⟨0,0⟩ 3))))
private theorem c_49 : checkTwoVarTree true (540672) (712704) (16384) (8192) (-32768) (884736) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY2 t_48 t_49
private theorem c_50 : checkTwoVarTree true (540672) (704512) (16384) (16384) (-32768) (884736) (32768) (32768) t_50 = true := combine_splitY2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨9,11⟩ ⟨80,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨3,5⟩ ⟨32,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨3,5⟩ ⟨52,6⟩ ⟨0,0⟩ 7))
private theorem c_51 : checkTwoVarTree true (573440) (704512) (16384) (16384) (-32768) (884736) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX2 t_50 t_51
private theorem c_52 : checkTwoVarTree true (557056) (704512) (32768) (16384) (-32768) (884736) (32768) (32768) t_52 = true := combine_splitX2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitX3 t_47 t_52
private theorem c_53 : checkTwoVarTree true (557056) (704512) (32768) (16384) (-65536) (884736) (65536) (32768) t_53 = true := combine_splitX3 (by decide) c_47 c_52
private def t_54 : TwoVarTree := .splitY3 t_42 t_53
private theorem c_54 : checkTwoVarTree true (557056) (704512) (32768) (16384) (-65536) (851968) (65536) (65536) t_54 = true := combine_splitY3 (by decide) c_42 c_53
private def t_55 : TwoVarTree := .splitY2 t_41 t_54
private theorem c_55 : checkTwoVarTree true (557056) (688128) (32768) (32768) (-65536) (851968) (65536) (65536) t_55 = true := combine_splitY2 (by decide) c_41 c_54
private def t_56 : TwoVarTree := (.leaf ⟨34,51⟩ ⟨88,0⟩ ⟨0,0⟩ 2)
private theorem c_56 : checkTwoVarTree true (622592) (671744) (32768) (16384) (-65536) (819200) (65536) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨3,5⟩ ⟨32,4⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨6,10⟩ ⟨96,8⟩ ⟨1,-2⟩ 3) (.leaf ⟨9,10⟩ ⟨104,-8⟩ ⟨1,-3⟩ 3))) (.splitY3 (.leaf ⟨19,21⟩ ⟨160,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨9,10⟩ ⟨114,-8⟩ ⟨1,-2⟩ 7))) (.splitY2 (.leaf ⟨7,10⟩ ⟨88,12⟩ ⟨0,0⟩ 3) (.leaf ⟨1,1⟩ ⟨11,0⟩ ⟨0,0⟩ 2)))
private theorem c_57 : checkTwoVarTree true (622592) (671744) (32768) (16384) (-98304) (884736) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨28,0⟩ ⟨65,-87⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨9,10⟩ ⟨96,-8⟩ ⟨1,-3⟩ 3) (.leaf ⟨3,5⟩ ⟨40,6⟩ ⟨0,0⟩ 6))) (.leaf ⟨7,10⟩ ⟨90,8⟩ ⟨0,0⟩ 5)) (.leaf ⟨9,10⟩ ⟨86,0⟩ ⟨0,0⟩ 3))
private theorem c_58 : checkTwoVarTree true (622592) (671744) (32768) (16384) (-32768) (884736) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX3 t_57 t_58
private theorem c_59 : checkTwoVarTree true (622592) (671744) (32768) (16384) (-65536) (884736) (65536) (32768) t_59 = true := combine_splitX3 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .splitY3 t_56 t_59
private theorem c_60 : checkTwoVarTree true (622592) (671744) (32768) (16384) (-65536) (851968) (65536) (65536) t_60 = true := combine_splitY3 (by decide) c_56 c_59
private def t_61 : TwoVarTree := (.splitY3 (.leaf ⟨56,0⟩ ⟨119,-159⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨7,10⟩ ⟨112,16⟩ ⟨0,0⟩ 5) (.leaf ⟨9,11⟩ ⟨136,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨5,5⟩ ⟨59,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨9,10⟩ ⟨108,0⟩ ⟨0,0⟩ 4) (.leaf ⟨5,5⟩ ⟨51,0⟩ ⟨0,0⟩ 2))))
private theorem c_61 : checkTwoVarTree true (622592) (704512) (32768) (16384) (-65536) (851968) (65536) (65536) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitY2 t_60 t_61
private theorem c_62 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-65536) (851968) (65536) (65536) t_62 = true := combine_splitY2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .splitX2 t_55 t_62
private theorem c_63 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-65536) (851968) (65536) (65536) t_63 = true := combine_splitX2 (by decide) c_55 c_62
private def t_64 : TwoVarTree := .splitX3 t_32 t_63
private theorem c_64 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-131072) (851968) (131072) (65536) t_64 = true := combine_splitX3 (by decide) c_32 c_63
private def t_65 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨6,11⟩ ⟨104,4⟩ ⟨0,0⟩ 7) (.leaf ⟨9,11⟩ ⟨128,-8⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨48,-119⟩ ⟨0,0⟩ 2))
private theorem c_65 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-196608) (819200) (65536) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨8,5⟩ ⟨128,-56⟩ ⟨0,-3⟩ 3) (.leaf ⟨8,11⟩ ⟨176,-16⟩ ⟨0,-3⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨5,11⟩ ⟨122,0⟩ ⟨2,-3⟩ 8) (.leaf ⟨6,11⟩ ⟨158,4⟩ ⟨2,-3⟩ 3)) (.splitX2 (.leaf ⟨10,11⟩ ⟨188,-48⟩ ⟨0,-4⟩ 4) (.leaf ⟨8,21⟩ ⟨184,0⟩ ⟨1,-2⟩ 3))))
private theorem c_66 : checkTwoVarTree true (540672) (729088) (16384) (8192) (-229376) (884736) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitY3 (.leaf ⟨4,6⟩ ⟨112,-4⟩ ⟨0,-1⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨4,7⟩ ⟨152,0⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨60,-16⟩ ⟨0,-1⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨168,-16⟩ ⟨0,-3⟩ 3) (.leaf ⟨3,5⟩ ⟨104,0⟩ ⟨0,-1⟩ 3))))
private theorem c_67 : checkTwoVarTree true (540672) (745472) (16384) (8192) (-229376) (884736) (32768) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY2 t_66 t_67
private theorem c_68 : checkTwoVarTree true (540672) (737280) (16384) (16384) (-229376) (884736) (32768) (32768) t_68 = true := combine_splitY2 (by decide) c_66 c_67
private def t_69 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨9,11⟩ ⟨176,-16⟩ ⟨1,-2⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨9,9⟩ ⟨208,-24⟩ ⟨2,-4⟩ 2) (.leaf ⟨0,0⟩ ⟨168,0⟩ ⟨1,-2⟩ 3)) (.leaf ⟨10,21⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨3,5⟩ ⟨80,8⟩ ⟨0,0⟩ 2) (.leaf ⟨5,9⟩ ⟨200,24⟩ ⟨1,-2⟩ 5)))
private theorem c_69 : checkTwoVarTree true (573440) (737280) (16384) (16384) (-229376) (884736) (32768) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitX2 t_68 t_69
private theorem c_70 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-229376) (884736) (32768) (32768) t_70 = true := combine_splitX2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨12,21⟩ ⟨184,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨7,13⟩ ⟨180,0⟩ ⟨2,-5⟩ 3) (.leaf ⟨4,5⟩ ⟨84,-4⟩ ⟨0,-1⟩ 3)) (.splitX2 (.leaf ⟨8,11⟩ ⟨168,-16⟩ ⟨0,-3⟩ 3) (.leaf ⟨8,11⟩ ⟨176,-6⟩ ⟨1,-3⟩ 3)))) (.splitY3 (.leaf ⟨6,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-3⟩ 4) (.leaf ⟨9,10⟩ ⟨200,-30⟩ ⟨0,-2⟩ 5))))
private theorem c_71 : checkTwoVarTree true (540672) (737280) (16384) (16384) (-163840) (884736) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY2 (.leaf ⟨11,21⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨3,5⟩ ⟨80,4⟩ ⟨0,0⟩ 4))
private theorem c_72 : checkTwoVarTree true (573440) (737280) (16384) (16384) (-163840) (884736) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-163840) (884736) (32768) (32768) t_73 = true := combine_splitX2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitX3 t_70 t_73
private theorem c_74 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-196608) (884736) (65536) (32768) t_74 = true := combine_splitX3 (by decide) c_70 c_73
private def t_75 : TwoVarTree := .splitY3 t_65 t_74
private theorem c_75 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-196608) (851968) (65536) (65536) t_75 = true := combine_splitY3 (by decide) c_65 c_74
private def t_76 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨43,-120⟩ ⟨0,0⟩ 2) (.leaf ⟨2,3⟩ ⟨32,0⟩ ⟨0,0⟩ 2))
private theorem c_76 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-196608) (819200) (65536) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨5,11⟩ ⟨142,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨7,6⟩ ⟨200,-34⟩ ⟨1,-5⟩ 3) (.leaf ⟨7,6⟩ ⟨200,-34⟩ ⟨0,-3⟩ 3))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-3⟩ 6)) (.splitY2 (.leaf ⟨6,11⟩ ⟨144,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨32,-1⟩ ⟨0,0⟩ 3)))
private theorem c_77 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-229376) (884736) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨2,3⟩ ⟨44,0⟩ ⟨0,0⟩ 2) (.leaf ⟨5,11⟩ ⟨132,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨5,9⟩ ⟨200,24⟩ ⟨0,0⟩ 3)) (.leaf ⟨7,8⟩ ⟨200,-20⟩ ⟨0,0⟩ 4))
private theorem c_78 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-163840) (884736) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitX3 t_77 t_78
private theorem c_79 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-196608) (884736) (65536) (32768) t_79 = true := combine_splitX3 (by decide) c_77 c_78
private def t_80 : TwoVarTree := .splitY3 t_76 t_79
private theorem c_80 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-196608) (851968) (65536) (65536) t_80 = true := combine_splitY3 (by decide) c_76 c_79
private def t_81 : TwoVarTree := .splitY2 t_75 t_80
private theorem c_81 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-196608) (851968) (65536) (65536) t_81 = true := combine_splitY2 (by decide) c_75 c_80
private def t_82 : TwoVarTree := (.splitY3 (.leaf ⟨9,11⟩ ⟨104,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨8,4⟩ ⟨116,-52⟩ ⟨0,-1⟩ 4) (.leaf ⟨6,11⟩ ⟨184,32⟩ ⟨0,0⟩ 3)) (.leaf ⟨10,11⟩ ⟨184,-8⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨9,11⟩ ⟨176,0⟩ ⟨0,0⟩ 4) (.leaf ⟨10,11⟩ ⟨160,0⟩ ⟨0,0⟩ 2))))
private theorem c_82 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-196608) (851968) (65536) (65536) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitY3 (.leaf ⟨3,4⟩ ⟨48,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨7,4⟩ ⟨176,-56⟩ ⟨0,0⟩ 3) (.leaf ⟨10,9⟩ ⟨200,-16⟩ ⟨0,0⟩ 2)) (.leaf ⟨9,11⟩ ⟨176,0⟩ ⟨0,0⟩ 7)))
private theorem c_83 : checkTwoVarTree true (622592) (770048) (32768) (16384) (-196608) (851968) (65536) (65536) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitY2 t_82 t_83
private theorem c_84 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-196608) (851968) (65536) (65536) t_84 = true := combine_splitY2 (by decide) c_82 c_83
private def t_85 : TwoVarTree := .splitX2 t_81 t_84
private theorem c_85 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-196608) (851968) (65536) (65536) t_85 = true := combine_splitX2 (by decide) c_81 c_84
private def t_86 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨51,-118⟩ ⟨0,0⟩ 2)
private theorem c_86 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-65536) (819200) (65536) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨3,5⟩ ⟨48,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨9,22⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨6,5⟩ ⟨82,-24⟩ ⟨0,-3⟩ 3) (.leaf ⟨3,5⟩ ⟨56,0⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨8,11⟩ ⟨128,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨13,11⟩ ⟨196,-60⟩ ⟨0,-1⟩ 8))) (.splitY2 (.leaf ⟨5,11⟩ ⟨128,32⟩ ⟨0,0⟩ 4) (.leaf ⟨9,11⟩ ⟨168,-8⟩ ⟨0,0⟩ 3)))
private theorem c_87 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-98304) (884736) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨8,11⟩ ⟨104,-4⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨3,5⟩ ⟨54,0⟩ ⟨0,0⟩ 8) (.leaf ⟨3,5⟩ ⟨64,8⟩ ⟨0,0⟩ 7))) (.leaf ⟨6,11⟩ ⟨144,16⟩ ⟨0,0⟩ 4)) (.leaf ⟨9,11⟩ ⟨144,0⟩ ⟨0,0⟩ 4))
private theorem c_88 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-32768) (884736) (32768) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitX3 t_87 t_88
private theorem c_89 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-65536) (884736) (65536) (32768) t_89 = true := combine_splitX3 (by decide) c_87 c_88
private def t_90 : TwoVarTree := .splitY3 t_86 t_89
private theorem c_90 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-65536) (851968) (65536) (65536) t_90 = true := combine_splitY3 (by decide) c_86 c_89
private def t_91 : TwoVarTree := (.splitY3 (.leaf ⟨2,3⟩ ⟨24,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨2,3⟩ ⟨32,0⟩ ⟨0,0⟩ 4) (.leaf ⟨9,11⟩ ⟨176,-16⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨8,11⟩ ⟨168,0⟩ ⟨0,0⟩ 3) (.leaf ⟨9,11⟩ ⟨160,-8⟩ ⟨0,0⟩ 2))))
private theorem c_91 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-65536) (851968) (65536) (65536) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitY2 t_90 t_91
private theorem c_92 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-65536) (851968) (65536) (65536) t_92 = true := combine_splitY2 (by decide) c_90 c_91
private def t_93 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨19,23⟩ ⟨144,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨9,11⟩ ⟨144,0⟩ ⟨0,0⟩ 2) (.leaf ⟨10,11⟩ ⟨136,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨9,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨10,11⟩ ⟨116,0⟩ ⟨0,0⟩ 1)))) (.splitY3 (.leaf ⟨9,12⟩ ⟨92,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨9,11⟩ ⟨160,0⟩ ⟨0,0⟩ 2) (.leaf ⟨9,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))
private theorem c_93 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-65536) (851968) (65536) (65536) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX2 t_92 t_93
private theorem c_94 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-65536) (851968) (65536) (65536) t_94 = true := combine_splitX2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitX3 t_85 t_94
private theorem c_95 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-131072) (851968) (131072) (65536) t_95 = true := combine_splitX3 (by decide) c_85 c_94
private def t_96 : TwoVarTree := .splitY2 t_64 t_95
private theorem c_96 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-131072) (851968) (131072) (65536) t_96 = true := combine_splitY2 (by decide) c_64 c_95
private def t_97 : TwoVarTree := (.splitY3 (.leaf ⟨21,23⟩ ⟨136,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨10,10⟩ ⟨134,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,1⟩ ⟨12,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨5,5⟩ ⟨56,0⟩ ⟨0,0⟩ 3) (.leaf ⟨5,5⟩ ⟨49,0⟩ ⟨0,0⟩ 2))))
private theorem c_97 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-196608) (851968) (65536) (65536) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitY3 (.leaf ⟨5,5⟩ ⟨36,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨5,5⟩ ⟨72,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨11,10⟩ ⟨144,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨5,5⟩ ⟨64,0⟩ ⟨0,0⟩ 4)))
private theorem c_98 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-196608) (851968) (65536) (65536) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitY2 t_97 t_98
private theorem c_99 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-196608) (851968) (65536) (65536) t_99 = true := combine_splitY2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨23,21⟩ ⟨108,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨11,10⟩ ⟨108,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,10⟩ ⟨88,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_100 : checkTwoVarTree true (753664) (688128) (32768) (32768) (-196608) (851968) (65536) (65536) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitX2 t_99 t_100
private theorem c_101 : checkTwoVarTree true (720896) (688128) (65536) (32768) (-196608) (851968) (65536) (65536) t_101 = true := combine_splitX2 (by decide) c_99 c_100
private def t_102 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨38,37⟩ ⟨144,-8⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨5,5⟩ ⟨47,0⟩ ⟨0,0⟩ 2) (.leaf ⟨5,5⟩ ⟨41,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨5,5⟩ ⟨40,-1⟩ ⟨0,0⟩ 2) (.leaf ⟨5,5⟩ ⟨36,0⟩ ⟨0,0⟩ 1)))) (.splitY3 (.leaf ⟨21,22⟩ ⟨102,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨5,5⟩ ⟨48,0⟩ ⟨0,0⟩ 2) (.leaf ⟨5,5⟩ ⟨42,0⟩ ⟨0,0⟩ 2))))
private theorem c_102 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-65536) (851968) (65536) (65536) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := (.splitY2 (.leaf ⟨23,21⟩ ⟨132,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,10⟩ ⟨80,0⟩ ⟨0,0⟩ 2))
private theorem c_103 : checkTwoVarTree true (753664) (688128) (32768) (32768) (-65536) (851968) (65536) (65536) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitX2 t_102 t_103
private theorem c_104 : checkTwoVarTree true (720896) (688128) (65536) (32768) (-65536) (851968) (65536) (65536) t_104 = true := combine_splitX2 (by decide) c_102 c_103
private def t_105 : TwoVarTree := .splitX3 t_101 t_104
private theorem c_105 : checkTwoVarTree true (720896) (688128) (65536) (32768) (-131072) (851968) (131072) (65536) t_105 = true := combine_splitX3 (by decide) c_101 c_104
private def t_106 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨10,11⟩ ⟨112,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨10,11⟩ ⟨160,0⟩ ⟨0,0⟩ 2) (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨10,11⟩ ⟨176,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 6))
private theorem c_106 : checkTwoVarTree true (720896) (753664) (65536) (32768) (-196608) (851968) (65536) (65536) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨21,23⟩ ⟨128,0⟩ ⟨0,0⟩ 1) (.leaf ⟨10,11⟩ ⟨112,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨11,11⟩ ⟨200,0⟩ ⟨0,0⟩ 2))
private theorem c_107 : checkTwoVarTree true (720896) (753664) (65536) (32768) (-65536) (851968) (65536) (65536) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := .splitX3 t_106 t_107
private theorem c_108 : checkTwoVarTree true (720896) (753664) (65536) (32768) (-131072) (851968) (131072) (65536) t_108 = true := combine_splitX3 (by decide) c_106 c_107
private def t_109 : TwoVarTree := .splitY2 t_105 t_108
private theorem c_109 : checkTwoVarTree true (720896) (720896) (65536) (65536) (-131072) (851968) (131072) (65536) t_109 = true := combine_splitY2 (by decide) c_105 c_108
private def t_110 : TwoVarTree := .splitX2 t_96 t_109
private theorem c_110 : checkTwoVarTree true (655360) (720896) (131072) (65536) (-131072) (851968) (131072) (65536) t_110 = true := combine_splitX2 (by decide) c_96 c_109

def s3_tree_306 : TwoVarTree := t_110
theorem s3_cert_306 : checkTwoVarTree true (655360) (720896) (131072) (65536) (-131072) (851968) (131072) (65536) s3_tree_306 = true := c_110

end DualSmale
