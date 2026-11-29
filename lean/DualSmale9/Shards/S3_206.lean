import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-884736) (425984) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (65536) (819200) (65536) (32768) (-819200) (425984) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_2 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-819200) (425984) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨128,0⟩ ⟨-5,-12⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨128,0⟩ ⟨-4,-13⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7)))) (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨-5,-12⟩ ⟨0,0⟩ 2)) (.splitY2 .skip (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))) .skip))) (.leaf ⟨128,0⟩ ⟨-5,-13⟩ ⟨0,0⟩ 5)))
private theorem c_3 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-819200) (425984) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (65536) (884736) (65536) (32768) (-819200) (425984) (32768) (32768) t_4 = true := combine_splitX2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitY2 t_1 t_4
private theorem c_5 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-819200) (425984) (32768) (32768) t_5 = true := combine_splitY2 (by decide) c_1 c_4
private def t_6 : TwoVarTree := .splitX3 t_0 t_5
private theorem c_6 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-851968) (425984) (65536) (32768) t_6 = true := combine_splitX3 (by decide) c_0 c_5
private def t_7 : TwoVarTree := .skip
private theorem c_7 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-884736) (491520) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .skip
private theorem c_8 : checkTwoVarTree true (65536) (819200) (65536) (32768) (-819200) (491520) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨128,0⟩ ⟨0,-13⟩ ⟨0,0⟩ 5) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip))) (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨64,0⟩ ⟨1,-14⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨64,0⟩ ⟨1,-14⟩ ⟨0,0⟩ 2))) (.leaf ⟨128,0⟩ ⟨-5,-12⟩ ⟨0,0⟩ 5)))))) .skip)
private theorem c_9 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-819200) (491520) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .skip
private theorem c_10 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-835584) (475136) (16384) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .skip
private theorem c_11 : checkTwoVarTree true (98304) (868352) (32768) (16384) (-802816) (475136) (16384) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨128,0⟩ ⟨-5,-12⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨-5,-12⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨-5,-12⟩ ⟨0,0⟩ 2)))))
private theorem c_12 : checkTwoVarTree true (81920) (901120) (16384) (16384) (-802816) (475136) (16384) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip))) (.splitX2 (.leaf ⟨1,1⟩ ⟨160,16⟩ ⟨-1,-7⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨2,-11⟩ 4)) (.leaf ⟨11,38⟩ ⟨128,0⟩ ⟨0,0⟩ 8)) (.leaf ⟨11,39⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-12⟩ 5))))))
private theorem c_13 : checkTwoVarTree true (114688) (901120) (16384) (16384) (-802816) (475136) (16384) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (98304) (901120) (32768) (16384) (-802816) (475136) (16384) (16384) t_14 = true := combine_splitX2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitY2 t_11 t_14
private theorem c_15 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-802816) (475136) (16384) (16384) t_15 = true := combine_splitY2 (by decide) c_11 c_14
private def t_16 : TwoVarTree := .splitX3 t_10 t_15
private theorem c_16 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-819200) (475136) (32768) (16384) t_16 = true := combine_splitX3 (by decide) c_10 c_15
private def t_17 : TwoVarTree := .skip
private theorem c_17 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-819200) (507904) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitY3 t_16 t_17
private theorem c_18 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-819200) (491520) (32768) (32768) t_18 = true := combine_splitY3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitX2 t_9 t_18
private theorem c_19 : checkTwoVarTree true (65536) (884736) (65536) (32768) (-819200) (491520) (32768) (32768) t_19 = true := combine_splitX2 (by decide) c_9 c_18
private def t_20 : TwoVarTree := .splitY2 t_8 t_19
private theorem c_20 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-819200) (491520) (32768) (32768) t_20 = true := combine_splitY2 (by decide) c_8 c_19
private def t_21 : TwoVarTree := .splitX3 t_7 t_20
private theorem c_21 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-851968) (491520) (65536) (32768) t_21 = true := combine_splitX3 (by decide) c_7 c_20
private def t_22 : TwoVarTree := .splitY3 t_6 t_21
private theorem c_22 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-851968) (458752) (65536) (65536) t_22 = true := combine_splitY3 (by decide) c_6 c_21
private def t_23 : TwoVarTree := .skip
private theorem c_23 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-884736) (425984) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.leaf ⟨-1,5⟩ ⟨214,48⟩ ⟨1,-4⟩ 3))))) .skip)))) .skip)
private theorem c_24 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-884736) (425984) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨20,59⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨25,58⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨25,58⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨21,86⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,4⟩ ⟨144,-16⟩ ⟨0,-4⟩ 5) .skip) (.leaf ⟨3,4⟩ ⟨202,-78⟩ ⟨0,-3⟩ 3)) (.leaf ⟨1,1⟩ ⟨166,16⟩ ⟨1,-2⟩ 4)))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨120,34⟩ ⟨1,-4⟩ 4))))) .skip)))))
private theorem c_25 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-884736) (425984) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (196608) (884736) (65536) (32768) (-884736) (425984) (32768) (32768) t_26 = true := combine_splitX2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitY2 t_23 t_26
private theorem c_27 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-884736) (425984) (32768) (32768) t_27 = true := combine_splitY2 (by decide) c_23 c_26
private def t_28 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨128,0⟩ ⟨-4,-29⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 .skip (.splitY3 (.leaf ⟨128,0⟩ ⟨-5,-51⟩ ⟨0,0⟩ 3) .skip)))))
private theorem c_28 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-819200) (425984) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨-4,-13⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨-6,-29⟩ ⟨0,0⟩ 2))))
private theorem c_29 : checkTwoVarTree true (163840) (868352) (32768) (16384) (-819200) (425984) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_30 : checkTwoVarTree true (147456) (892928) (16384) (8192) (-819200) (425984) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨31,-124⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨20,59⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip)) (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨31,-124⟩ ⟨0,0⟩ 5) .skip) (.splitY3 (.leaf ⟨128,0⟩ ⟨31,-124⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨15,36⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))) (.leaf ⟨128,0⟩ ⟨31,-124⟩ ⟨0,0⟩ 3)))
private theorem c_31 : checkTwoVarTree true (147456) (909312) (16384) (8192) (-819200) (425984) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (147456) (901120) (16384) (16384) (-819200) (425984) (32768) (32768) t_32 = true := combine_splitY2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨34,-121⟩ ⟨0,0⟩ 3) (.leaf ⟨23,86⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨3,12⟩ ⟨16,0⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨11,46⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))
private theorem c_33 : checkTwoVarTree true (180224) (892928) (16384) (8192) (-819200) (425984) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨36,-123⟩ ⟨0,0⟩ 5) (.leaf ⟨0,1⟩ ⟨154,56⟩ ⟨0,-3⟩ 5)) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨35,-123⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨-1,5⟩ ⟨218,74⟩ ⟨1,-5⟩ 3) (.leaf ⟨1,1⟩ ⟨154,38⟩ ⟨0,-5⟩ 5))) (.splitY2 (.splitY3 (.leaf ⟨16,59⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨4,15⟩ ⟨32,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨128,0⟩ ⟨37,-123⟩ ⟨0,0⟩ 2)))
private theorem c_34 : checkTwoVarTree true (180224) (909312) (16384) (8192) (-819200) (425984) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (180224) (901120) (16384) (16384) (-819200) (425984) (32768) (32768) t_35 = true := combine_splitY2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitX2 t_32 t_35
private theorem c_36 : checkTwoVarTree true (163840) (901120) (32768) (16384) (-819200) (425984) (32768) (32768) t_36 = true := combine_splitX2 (by decide) c_32 c_35
private def t_37 : TwoVarTree := .splitY2 t_29 t_36
private theorem c_37 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-819200) (425984) (32768) (32768) t_37 = true := combine_splitY2 (by decide) c_29 c_36
private def t_38 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨128,0⟩ ⟨-5,-28⟩ ⟨0,0⟩ 7) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨-5,-50⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨8,31⟩ ⟨32,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨29,125⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨23,89⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))))
private theorem c_38 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-819200) (425984) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨31,84⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨39,83⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨13,30⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitY3 (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨11,29⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) (.splitY2 .skip (.splitX3 .skip (.leaf ⟨16,0⟩ ⟨-1,-6⟩ ⟨0,0⟩ 2)))) .skip) (.splitX2 (.leaf ⟨11,29⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨-8,-49⟩ ⟨0,0⟩ 2))))
private theorem c_39 : checkTwoVarTree true (212992) (892928) (16384) (8192) (-819200) (425984) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨11,30⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨26,59⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-5⟩ 4))
private theorem c_40 : checkTwoVarTree true (212992) (909312) (16384) (8192) (-819200) (409600) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨21,58⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨200,24⟩ ⟨-1,-8⟩ 5))) (.leaf ⟨21,59⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨26,57⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨156,76⟩ ⟨3,-8⟩ 3))) (.splitY3 (.leaf ⟨4,9⟩ ⟨32,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨210,16⟩ ⟨-1,-8⟩ 5)) (.leaf ⟨1,2⟩ ⟨218,12⟩ ⟨-2,-9⟩ 4)))))
private theorem c_41 : checkTwoVarTree true (212992) (909312) (16384) (8192) (-835584) (442368) (16384) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.leaf ⟨16,37⟩ ⟨128,0⟩ ⟨0,0⟩ 7)
private theorem c_42 : checkTwoVarTree true (212992) (909312) (16384) (8192) (-802816) (442368) (16384) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX3 t_41 t_42
private theorem c_43 : checkTwoVarTree true (212992) (909312) (16384) (8192) (-819200) (442368) (32768) (16384) t_43 = true := combine_splitX3 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitY3 t_40 t_43
private theorem c_44 : checkTwoVarTree true (212992) (909312) (16384) (8192) (-819200) (425984) (32768) (32768) t_44 = true := combine_splitY3 (by decide) c_40 c_43
private def t_45 : TwoVarTree := .splitY2 t_39 t_44
private theorem c_45 : checkTwoVarTree true (212992) (901120) (16384) (16384) (-819200) (425984) (32768) (32768) t_45 = true := combine_splitY2 (by decide) c_39 c_44
private def t_46 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨-6,-47⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨64,0⟩ ⟨-3,-23⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨64,0⟩ ⟨-3,-23⟩ ⟨0,0⟩ 3) (.leaf ⟨1,1⟩ ⟨184,56⟩ ⟨2,-7⟩ 4))) (.leaf ⟨23,88⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,4⟩ ⟨210,76⟩ ⟨1,-3⟩ 3) (.leaf ⟨3,66⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))
private theorem c_46 : checkTwoVarTree true (245760) (892928) (16384) (8192) (-819200) (425984) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨206,86⟩ ⟨2,-3⟩ 3) (.leaf ⟨0,1⟩ ⟨138,0⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨124,48⟩ ⟨1,-4⟩ 6) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨138,60⟩ ⟨1,-4⟩ 3))) (.leaf ⟨0,1⟩ ⟨128,52⟩ ⟨1,-4⟩ 5)) (.leaf ⟨2,65⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨214,90⟩ ⟨1,-2⟩ 3)))
private theorem c_47 : checkTwoVarTree true (245760) (909312) (16384) (8192) (-819200) (425984) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (245760) (901120) (16384) (16384) (-819200) (425984) (32768) (32768) t_48 = true := combine_splitY2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitX2 t_45 t_48
private theorem c_49 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-819200) (425984) (32768) (32768) t_49 = true := combine_splitX2 (by decide) c_45 c_48
private def t_50 : TwoVarTree := .splitY2 t_38 t_49
private theorem c_50 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-819200) (425984) (32768) (32768) t_50 = true := combine_splitY2 (by decide) c_38 c_49
private def t_51 : TwoVarTree := .splitX2 t_37 t_50
private theorem c_51 : checkTwoVarTree true (196608) (884736) (65536) (32768) (-819200) (425984) (32768) (32768) t_51 = true := combine_splitX2 (by decide) c_37 c_50
private def t_52 : TwoVarTree := .splitY2 t_28 t_51
private theorem c_52 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-819200) (425984) (32768) (32768) t_52 = true := combine_splitY2 (by decide) c_28 c_51
private def t_53 : TwoVarTree := .splitX3 t_27 t_52
private theorem c_53 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-851968) (425984) (65536) (32768) t_53 = true := combine_splitX3 (by decide) c_27 c_52
private def t_54 : TwoVarTree := .skip
private theorem c_54 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-884736) (491520) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .skip
private theorem c_55 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-819200) (491520) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .skip
private theorem c_56 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-835584) (475136) (16384) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .skip
private theorem c_57 : checkTwoVarTree true (163840) (868352) (32768) (16384) (-802816) (475136) (16384) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨21,57⟩ ⟨128,0⟩ ⟨0,0⟩ 5) .skip)) (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨33,-124⟩ ⟨0,0⟩ 4))) (.splitX2 (.splitY2 (.leaf ⟨21,58⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitY3 (.leaf ⟨13,37⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨13,36⟩ ⟨128,0⟩ ⟨0,0⟩ 5))) (.splitY2 (.leaf ⟨128,0⟩ ⟨33,-124⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨180,28⟩ ⟨0,-3⟩ 3))))
private theorem c_58 : checkTwoVarTree true (147456) (901120) (16384) (16384) (-802816) (475136) (16384) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨36,-123⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨128,0⟩ ⟨36,-123⟩ ⟨0,0⟩ 7)) (.leaf ⟨25,87⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨15,63⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_59 : checkTwoVarTree true (180224) (901120) (16384) (16384) (-802816) (475136) (16384) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX2 t_58 t_59
private theorem c_60 : checkTwoVarTree true (163840) (901120) (32768) (16384) (-802816) (475136) (16384) (16384) t_60 = true := combine_splitX2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitY2 t_57 t_60
private theorem c_61 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-802816) (475136) (16384) (16384) t_61 = true := combine_splitY2 (by decide) c_57 c_60
private def t_62 : TwoVarTree := .splitX3 t_56 t_61
private theorem c_62 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-819200) (475136) (32768) (16384) t_62 = true := combine_splitX3 (by decide) c_56 c_61
private def t_63 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨13,37⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitY2 .skip (.splitX3 .skip (.leaf ⟨1,3⟩ ⟨218,54⟩ ⟨1,-2⟩ 2))))) .skip) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨1,1⟩ ⟨204,62⟩ ⟨-1,-11⟩ 3) .skip)) (.splitY2 (.splitY3 (.leaf ⟨17,60⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨10,37⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨200,72⟩ ⟨3,-2⟩ 2)))))))))
private theorem c_63 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-819200) (507904) (32768) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitY3 t_62 t_63
private theorem c_64 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-819200) (491520) (32768) (32768) t_64 = true := combine_splitY3 (by decide) c_62 c_63
private def t_65 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨218,40⟩ ⟨-1,-9⟩ 4))) (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨126,-8⟩ ⟨-1,-4⟩ 5)))) .skip) (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨0,5⟩ ⟨148,32⟩ ⟨1,-1⟩ 3) (.splitX3 .skip (.leaf ⟨9,33⟩ ⟨84,-16⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitY3 (.leaf ⟨4,15⟩ ⟨32,0⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨3,64⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))))
private theorem c_65 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-835584) (475136) (16384) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨-7,-48⟩ ⟨0,0⟩ 3))) (.splitY2 .skip (.splitX2 (.leaf ⟨8,43⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨-8,-79⟩ ⟨0,0⟩ 6))))
private theorem c_66 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-802816) (475136) (16384) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨32,83⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨22,57⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨128,0⟩ ⟨-7,-46⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,1⟩ ⟨170,74⟩ ⟨3,-9⟩ 3) (.leaf ⟨0,1⟩ ⟨176,76⟩ ⟨2,-9⟩ 3)))
private theorem c_67 : checkTwoVarTree true (212992) (901120) (16384) (16384) (-802816) (475136) (16384) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨-6,-47⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨0,1⟩ ⟨180,84⟩ ⟨2,-9⟩ 5) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-9⟩ 3)) (.leaf ⟨0,1⟩ ⟨188,86⟩ ⟨1,-9⟩ 4)))) (.leaf ⟨1,1⟩ ⟨196,62⟩ ⟨1,-4⟩ 4)) (.splitX2 (.leaf ⟨-2,9⟩ ⟨188,44⟩ ⟨1,-1⟩ 2) (.leaf ⟨-2,3⟩ ⟨212,82⟩ ⟨1,-2⟩ 3)))
private theorem c_68 : checkTwoVarTree true (245760) (901120) (16384) (16384) (-802816) (475136) (16384) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitX2 t_67 t_68
private theorem c_69 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-802816) (475136) (16384) (16384) t_69 = true := combine_splitX2 (by decide) c_67 c_68
private def t_70 : TwoVarTree := .splitY2 t_66 t_69
private theorem c_70 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-802816) (475136) (16384) (16384) t_70 = true := combine_splitY2 (by decide) c_66 c_69
private def t_71 : TwoVarTree := .splitX3 t_65 t_70
private theorem c_71 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-819200) (475136) (32768) (16384) t_71 = true := combine_splitX3 (by decide) c_65 c_70
private def t_72 : TwoVarTree := .skip
private theorem c_72 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-835584) (507904) (16384) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .skip
private theorem c_73 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-802816) (507904) (16384) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.leaf ⟨-2,3⟩ ⟨148,90⟩ ⟨2,-1⟩ 2)))) .skip) (.splitX2 (.leaf ⟨1,1⟩ ⟨192,58⟩ ⟨2,-9⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨134,64⟩ ⟨2,-9⟩ 3) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨100,60⟩ ⟨1,-1⟩ 2))) (.leaf ⟨0,1⟩ ⟨136,72⟩ ⟨2,-9⟩ 4))))
private theorem c_74 : checkTwoVarTree true (212992) (901120) (16384) (16384) (-802816) (507904) (16384) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-10⟩ 4)) .skip)) (.splitY2 (.splitY3 (.leaf ⟨17,58⟩ ⟨128,0⟩ ⟨0,0⟩ 5) .skip) (.leaf ⟨17,59⟩ ⟨128,0⟩ ⟨0,0⟩ 5))) (.splitX2 (.leaf ⟨0,5⟩ ⟨148,32⟩ ⟨1,-1⟩ 3) (.leaf ⟨2,11⟩ ⟨116,-36⟩ ⟨0,-1⟩ 3)))
private theorem c_75 : checkTwoVarTree true (245760) (901120) (16384) (16384) (-802816) (507904) (16384) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX2 t_74 t_75
private theorem c_76 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-802816) (507904) (16384) (16384) t_76 = true := combine_splitX2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .splitY2 t_73 t_76
private theorem c_77 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-802816) (507904) (16384) (16384) t_77 = true := combine_splitY2 (by decide) c_73 c_76
private def t_78 : TwoVarTree := .splitX3 t_72 t_77
private theorem c_78 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-819200) (507904) (32768) (16384) t_78 = true := combine_splitX3 (by decide) c_72 c_77
private def t_79 : TwoVarTree := .splitY3 t_71 t_78
private theorem c_79 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-819200) (491520) (32768) (32768) t_79 = true := combine_splitY3 (by decide) c_71 c_78
private def t_80 : TwoVarTree := .splitX2 t_64 t_79
private theorem c_80 : checkTwoVarTree true (196608) (884736) (65536) (32768) (-819200) (491520) (32768) (32768) t_80 = true := combine_splitX2 (by decide) c_64 c_79
private def t_81 : TwoVarTree := .splitY2 t_55 t_80
private theorem c_81 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-819200) (491520) (32768) (32768) t_81 = true := combine_splitY2 (by decide) c_55 c_80
private def t_82 : TwoVarTree := .splitX3 t_54 t_81
private theorem c_82 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-851968) (491520) (65536) (32768) t_82 = true := combine_splitX3 (by decide) c_54 c_81
private def t_83 : TwoVarTree := .splitY3 t_53 t_82
private theorem c_83 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-851968) (458752) (65536) (65536) t_83 = true := combine_splitY3 (by decide) c_53 c_82
private def t_84 : TwoVarTree := .splitX2 t_22 t_83
private theorem c_84 : checkTwoVarTree true (131072) (851968) (131072) (65536) (-851968) (458752) (65536) (65536) t_84 = true := combine_splitX2 (by decide) c_22 c_83

def s3_tree_206 : TwoVarTree := t_84
theorem s3_cert_206 : checkTwoVarTree true (131072) (851968) (131072) (65536) (-851968) (458752) (65536) (65536) s3_tree_206 = true := c_84

end DualSmale
