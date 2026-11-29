import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (65536) (819200) (65536) (32768) (-851968) (294912) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_1 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-851968) (294912) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip)) (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨-5,-13⟩ ⟨0,0⟩ 2))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_2 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-851968) (294912) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (65536) (884736) (65536) (32768) (-851968) (294912) (65536) (32768) t_3 = true := combine_splitX2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitY2 t_0 t_3
private theorem c_4 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-851968) (294912) (65536) (32768) t_4 = true := combine_splitY2 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨8,-47⟩ ⟨0,0⟩ 3)) .skip))))))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_5 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-851968) (360448) (65536) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-851968) (327680) (65536) (65536) t_6 = true := combine_splitY3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))))
private theorem c_7 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-851968) (294912) (65536) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_8 : checkTwoVarTree true (163840) (868352) (32768) (16384) (-851968) (294912) (65536) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.leaf ⟨64,0⟩ ⟨-2,-7⟩ ⟨0,0⟩ 1)) (.splitX3 .skip (.leaf ⟨34,89⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_9 : checkTwoVarTree true (147456) (901120) (16384) (16384) (-884736) (294912) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨26,125⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨33,-124⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨-7,-28⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨31,-124⟩ ⟨0,0⟩ 8)) (.splitY2 .skip (.splitY3 (.leaf ⟨5,22⟩ ⟨32,0⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨35,-123⟩ ⟨0,0⟩ 5)))) (.leaf ⟨128,0⟩ ⟨35,-123⟩ ⟨0,0⟩ 2))))
private theorem c_10 : checkTwoVarTree true (180224) (901120) (16384) (16384) (-884736) (294912) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (163840) (901120) (32768) (16384) (-884736) (294912) (32768) (32768) t_11 = true := combine_splitX2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_12 : checkTwoVarTree true (163840) (901120) (32768) (16384) (-819200) (294912) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX3 t_11 t_12
private theorem c_13 : checkTwoVarTree true (163840) (901120) (32768) (16384) (-851968) (294912) (65536) (32768) t_13 = true := combine_splitX3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitY2 t_8 t_13
private theorem c_14 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-851968) (294912) (65536) (32768) t_14 = true := combine_splitY2 (by decide) c_8 c_13
private def t_15 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨-5,-28⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨-5,-29⟩ ⟨0,0⟩ 1)))) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨-7,-52⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨64,0⟩ ⟨-3,-24⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨-7,-53⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨26,125⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))))
private theorem c_15 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-884736) (294912) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_16 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-819200) (294912) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX3 t_15 t_16
private theorem c_17 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-851968) (294912) (65536) (32768) t_17 = true := combine_splitX3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨39,-122⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨42,-121⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨-6,-29⟩ ⟨0,0⟩ 1)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨42,-121⟩ ⟨0,0⟩ 3)))
private theorem c_18 : checkTwoVarTree true (212992) (892928) (16384) (8192) (-884736) (294912) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨64,0⟩ ⟨20,-61⟩ ⟨0,0⟩ 4) (.leaf ⟨0,3⟩ ⟨218,16⟩ ⟨1,-2⟩ 4)) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨14,41⟩ ⟨64,0⟩ ⟨0,0⟩ 6) .skip) (.leaf ⟨28,85⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,4⟩ ⟨160,-16⟩ ⟨1,-2⟩ 5)) (.leaf ⟨1,1⟩ ⟨214,12⟩ ⟨1,-2⟩ 4)))
private theorem c_19 : checkTwoVarTree true (212992) (909312) (16384) (8192) (-884736) (294912) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (212992) (901120) (16384) (16384) (-884736) (294912) (32768) (32768) t_20 = true := combine_splitY2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitY3 (.leaf ⟨11,63⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨12,127⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨28,125⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨-7,-50⟩ ⟨0,0⟩ 1)))
private theorem c_21 : checkTwoVarTree true (245760) (892928) (16384) (8192) (-884736) (294912) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨-7,-46⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨156,-16⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,3⟩ ⟨154,-4⟩ ⟨1,-2⟩ 3)) (.leaf ⟨1,3⟩ ⟨138,-4⟩ ⟨1,-2⟩ 6)) (.leaf ⟨0,1⟩ ⟨180,32⟩ ⟨1,-1⟩ 3)))
private theorem c_22 : checkTwoVarTree true (245760) (909312) (16384) (8192) (-884736) (294912) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (245760) (901120) (16384) (16384) (-884736) (294912) (32768) (32768) t_23 = true := combine_splitY2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitX2 t_20 t_23
private theorem c_24 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-884736) (294912) (32768) (32768) t_24 = true := combine_splitX2 (by decide) c_20 c_23
private def t_25 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨0,53⟩ ⟨64,0⟩ ⟨0,0⟩ 3))
private theorem c_25 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-819200) (294912) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-851968) (294912) (65536) (32768) t_26 = true := combine_splitX3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitY2 t_17 t_26
private theorem c_27 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-851968) (294912) (65536) (32768) t_27 = true := combine_splitY2 (by decide) c_17 c_26
private def t_28 : TwoVarTree := .splitX2 t_14 t_27
private theorem c_28 : checkTwoVarTree true (196608) (884736) (65536) (32768) (-851968) (294912) (65536) (32768) t_28 = true := combine_splitX2 (by decide) c_14 c_27
private def t_29 : TwoVarTree := .splitY2 t_7 t_28
private theorem c_29 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-851968) (294912) (65536) (32768) t_29 = true := combine_splitY2 (by decide) c_7 c_28
private def t_30 : TwoVarTree := .skip
private theorem c_30 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-884736) (360448) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6))))
private theorem c_31 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-884736) (344064) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨5,15⟩ ⟨32,0⟩ ⟨0,0⟩ 3)) .skip)) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨29,-123⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨64,0⟩ ⟨15,-62⟩ ⟨0,0⟩ 4)))))) (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨33,-124⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨1,1⟩ ⟨146,42⟩ ⟨1,-2⟩ 3) (.leaf ⟨128,0⟩ ⟨33,-124⟩ ⟨0,0⟩ 6))) (.leaf ⟨21,88⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))))
private theorem c_32 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-884736) (376832) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY3 t_31 t_32
private theorem c_33 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-884736) (360448) (32768) (32768) t_33 = true := combine_splitY3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,5⟩ ⟨180,-8⟩ ⟨1,-2⟩ 3)))) .skip) (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨154,0⟩ ⟨1,-2⟩ 3)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨142,16⟩ ⟨1,-2⟩ 4))) (.splitY2 (.leaf ⟨1,4⟩ ⟨150,-16⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,2⟩ ⟨134,0⟩ ⟨1,-2⟩ 4))))))
private theorem c_34 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-901120) (344064) (16384) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨42,-121⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨41,-121⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨-7,-47⟩ ⟨0,0⟩ 3)))
private theorem c_35 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-868352) (344064) (16384) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX3 t_34 t_35
private theorem c_36 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-884736) (344064) (32768) (16384) t_36 = true := combine_splitX3 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .skip
private theorem c_37 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-901120) (376832) (16384) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .skip
private theorem c_38 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-868352) (376832) (16384) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨29,82⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip)) (.splitY2 .skip (.splitY3 (.leaf ⟨37,81⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip))) (.splitX2 (.splitY2 (.leaf ⟨15,42⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,3⟩ ⟨202,20⟩ ⟨1,-3⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨1,7⟩ ⟨148,-16⟩ ⟨0,-4⟩ 4) (.splitX3 .skip (.leaf ⟨26,57⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,1⟩ ⟨156,-16⟩ ⟨0,-3⟩ 4))))
private theorem c_39 : checkTwoVarTree true (212992) (901120) (16384) (16384) (-868352) (376832) (16384) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨1,1⟩ ⟨158,0⟩ ⟨1,-2⟩ 4) (.splitX3 .skip (.leaf ⟨2,3⟩ ⟨154,-22⟩ ⟨0,-4⟩ 6))) (.leaf ⟨21,85⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitX2 (.splitY2 (.leaf ⟨3,6⟩ ⟨218,-68⟩ ⟨0,-4⟩ 3) (.leaf ⟨0,3⟩ ⟨162,-16⟩ ⟨0,-4⟩ 4)) (.leaf ⟨0,2⟩ ⟨98,38⟩ ⟨3,-4⟩ 3)))
private theorem c_40 : checkTwoVarTree true (245760) (901120) (16384) (16384) (-868352) (376832) (16384) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitX2 t_39 t_40
private theorem c_41 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-868352) (376832) (16384) (16384) t_41 = true := combine_splitX2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .splitY2 t_38 t_41
private theorem c_42 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-868352) (376832) (16384) (16384) t_42 = true := combine_splitY2 (by decide) c_38 c_41
private def t_43 : TwoVarTree := .splitX3 t_37 t_42
private theorem c_43 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-884736) (376832) (32768) (16384) t_43 = true := combine_splitX3 (by decide) c_37 c_42
private def t_44 : TwoVarTree := .splitY3 t_36 t_43
private theorem c_44 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-884736) (360448) (32768) (32768) t_44 = true := combine_splitY3 (by decide) c_36 c_43
private def t_45 : TwoVarTree := .splitX2 t_33 t_44
private theorem c_45 : checkTwoVarTree true (196608) (884736) (65536) (32768) (-884736) (360448) (32768) (32768) t_45 = true := combine_splitX2 (by decide) c_33 c_44
private def t_46 : TwoVarTree := .splitY2 t_30 t_45
private theorem c_46 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-884736) (360448) (32768) (32768) t_46 = true := combine_splitY2 (by decide) c_30 c_45
private def t_47 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_47 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-819200) (360448) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX3 t_46 t_47
private theorem c_48 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-851968) (360448) (65536) (32768) t_48 = true := combine_splitX3 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitY3 t_29 t_48
private theorem c_49 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-851968) (327680) (65536) (65536) t_49 = true := combine_splitY3 (by decide) c_29 c_48
private def t_50 : TwoVarTree := .splitX2 t_6 t_49
private theorem c_50 : checkTwoVarTree true (131072) (851968) (131072) (65536) (-851968) (327680) (65536) (65536) t_50 = true := combine_splitX2 (by decide) c_6 c_49

def s3_tree_202 : TwoVarTree := t_50
theorem s3_cert_202 : checkTwoVarTree true (131072) (851968) (131072) (65536) (-851968) (327680) (65536) (65536) s3_tree_202 = true := c_50

end DualSmale
