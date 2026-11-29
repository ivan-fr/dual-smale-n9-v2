import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (-786432) (655360) (262144) (131072) (131072) (655360) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (-983040) (589824) (65536) (65536) (393216) (655360) (131072) (131072) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .skip
private theorem c_2 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (393216) (589824) (131072) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_3 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (327680) (720896) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_4 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (458752) (688128) (65536) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.leaf ⟨64,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 4)
private theorem c_5 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (425984) (753664) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_6 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (491520) (737280) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨35,-123⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨9,-128⟩ 3)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨37,-123⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨12,-127⟩ 3)))
private theorem c_7 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (491520) (770048) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨36,-123⟩ 2) (.leaf ⟨12,43⟩ ⟨0,0⟩ ⟨64,0⟩ 5))) .skip) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨37,-122⟩ 3) (.splitY3 (.leaf ⟨96,-16⟩ ⟨0,0⟩ ⟨11,-167⟩ 3) (.leaf ⟨16,59⟩ ⟨0,0⟩ ⟨120,-16⟩ 4))))
private theorem c_8 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (491520) (770048) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (491520) (770048) (32768) (16384) t_9 = true := combine_splitY2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitY3 t_6 t_9
private theorem c_10 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (491520) (753664) (32768) (32768) t_10 = true := combine_splitY3 (by decide) c_6 c_9
private def t_11 : TwoVarTree := .splitX3 t_5 t_10
private theorem c_11 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (458752) (753664) (65536) (32768) t_11 = true := combine_splitX3 (by decide) c_5 c_10
private def t_12 : TwoVarTree := .splitY3 t_4 t_11
private theorem c_12 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (458752) (720896) (65536) (65536) t_12 = true := combine_splitY3 (by decide) c_4 c_11
private def t_13 : TwoVarTree := .splitX3 t_3 t_12
private theorem c_13 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (393216) (720896) (131072) (65536) t_13 = true := combine_splitX3 (by decide) c_3 c_12
private def t_14 : TwoVarTree := .splitY3 t_2 t_13
private theorem c_14 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (393216) (655360) (131072) (131072) t_14 = true := combine_splitY3 (by decide) c_2 c_13
private def t_15 : TwoVarTree := .splitX2 t_1 t_14
private theorem c_15 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (393216) (655360) (131072) (131072) t_15 = true := combine_splitX2 (by decide) c_1 c_14
private def t_16 : TwoVarTree := .skip
private theorem c_16 : checkTwoVarTree true (-983040) (720896) (65536) (65536) (393216) (655360) (131072) (131072) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .skip
private theorem c_17 : checkTwoVarTree true (-851968) (688128) (65536) (32768) (393216) (589824) (131072) (65536) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_18 : checkTwoVarTree true (-851968) (688128) (65536) (32768) (327680) (720896) (65536) (65536) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .skip
private theorem c_19 : checkTwoVarTree true (-884736) (688128) (32768) (32768) (458752) (720896) (65536) (65536) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_20 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (458752) (688128) (65536) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-5,31⟩ 3))) .skip)))
private theorem c_21 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (425984) (753664) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨32,83⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) .skip))) (.splitX3 (.splitY2 (.leaf ⟨11,88⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨10,89⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨17,58⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨15,60⟩ ⟨0,0⟩ ⟨128,0⟩ 4))))
private theorem c_22 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (491520) (753664) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX3 t_21 t_22
private theorem c_23 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (458752) (753664) (65536) (32768) t_23 = true := combine_splitX3 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitY3 t_20 t_23
private theorem c_24 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (458752) (720896) (65536) (65536) t_24 = true := combine_splitY3 (by decide) c_20 c_23
private def t_25 : TwoVarTree := .splitX2 t_19 t_24
private theorem c_25 : checkTwoVarTree true (-851968) (688128) (65536) (32768) (458752) (720896) (65536) (65536) t_25 = true := combine_splitX2 (by decide) c_19 c_24
private def t_26 : TwoVarTree := .splitX3 t_18 t_25
private theorem c_26 : checkTwoVarTree true (-851968) (688128) (65536) (32768) (393216) (720896) (131072) (65536) t_26 = true := combine_splitX3 (by decide) c_18 c_25
private def t_27 : TwoVarTree := .splitY3 t_17 t_26
private theorem c_27 : checkTwoVarTree true (-851968) (688128) (65536) (32768) (393216) (655360) (131072) (131072) t_27 = true := combine_splitY3 (by decide) c_17 c_26
private def t_28 : TwoVarTree := .skip
private theorem c_28 : checkTwoVarTree true (-851968) (753664) (65536) (32768) (393216) (655360) (131072) (131072) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitY2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (393216) (655360) (131072) (131072) t_29 = true := combine_splitY2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitX2 t_16 t_29
private theorem c_30 : checkTwoVarTree true (-917504) (720896) (131072) (65536) (393216) (655360) (131072) (131072) t_30 = true := combine_splitX2 (by decide) c_16 c_29
private def t_31 : TwoVarTree := .splitY2 t_15 t_30
private theorem c_31 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (393216) (655360) (131072) (131072) t_31 = true := combine_splitY2 (by decide) c_15 c_30
private def t_32 : TwoVarTree := .skip
private theorem c_32 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (393216) (589824) (131072) (65536) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨204,24⟩ ⟨0,0⟩ ⟨0,-1⟩ 4))
private theorem c_33 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (327680) (720896) (65536) (65536) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨200,20⟩ ⟨0,0⟩ ⟨1,-2⟩ 4))
private theorem c_34 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (458752) (688128) (65536) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_35 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (425984) (753664) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_36 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (491520) (737280) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨19,-61⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨14,-127⟩ 3)) (.splitX3 (.leaf ⟨23,126⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨17,-127⟩ 3)))
private theorem c_37 : checkTwoVarTree true (-720896) (557056) (65536) (32768) (491520) (770048) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨1,-16⟩ 2) (.splitY3 (.leaf ⟨13,72⟩ ⟨0,0⟩ ⟨128,4⟩ 3) (.leaf ⟨17,59⟩ ⟨0,0⟩ ⟨126,-8⟩ 5))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨11,-128⟩ 2) (.splitY3 (.leaf ⟨15,72⟩ ⟨0,0⟩ ⟨132,2⟩ 3) (.leaf ⟨9,30⟩ ⟨0,0⟩ ⟨64,-8⟩ 5))))
private theorem c_38 : checkTwoVarTree true (-720896) (622592) (65536) (32768) (491520) (770048) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (491520) (770048) (32768) (16384) t_39 = true := combine_splitY2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitY3 t_36 t_39
private theorem c_40 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (491520) (753664) (32768) (32768) t_40 = true := combine_splitY3 (by decide) c_36 c_39
private def t_41 : TwoVarTree := .splitX3 t_35 t_40
private theorem c_41 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (458752) (753664) (65536) (32768) t_41 = true := combine_splitX3 (by decide) c_35 c_40
private def t_42 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,-127⟩ 2) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨21,-126⟩ 2) (.leaf ⟨19,60⟩ ⟨0,0⟩ ⟨128,-24⟩ 5))) .skip))))
private theorem c_42 : checkTwoVarTree true (-589824) (589824) (65536) (65536) (458752) (753664) (65536) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX2 t_41 t_42
private theorem c_43 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (458752) (753664) (65536) (32768) t_43 = true := combine_splitX2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨25,-125⟩ 2) (.leaf ⟨5,44⟩ ⟨0,0⟩ ⟨64,0⟩ 4)) (.leaf ⟨3,11⟩ ⟨0,0⟩ ⟨16,0⟩ 7)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))
private theorem c_44 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (425984) (753664) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨184,8⟩ ⟨-1,3⟩ 4) (.leaf ⟨17,84⟩ ⟨0,0⟩ ⟨128,16⟩ 6)) (.leaf ⟨19,84⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) (.leaf ⟨32,85⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨41,-121⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨21,-126⟩ 2))))
private theorem c_45 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (491520) (737280) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨13,89⟩ ⟨0,0⟩ ⟨128,0⟩ 8) (.splitY3 (.leaf ⟨9,29⟩ ⟨0,0⟩ ⟨64,0⟩ 5) (.leaf ⟨17,60⟩ ⟨0,0⟩ ⟨128,0⟩ 3))) (.splitX3 (.leaf ⟨15,90⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitY3 (.leaf ⟨20,59⟩ ⟨0,0⟩ ⟨128,-20⟩ 4) (.leaf ⟨18,61⟩ ⟨0,0⟩ ⟨128,0⟩ 3))))
private theorem c_46 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (491520) (770048) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨9,60⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨7,62⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitY3 (.leaf ⟨18,59⟩ ⟨0,0⟩ ⟨144,-24⟩ 6) (.leaf ⟨6,7⟩ ⟨1,-2⟩ ⟨218,-54⟩ 7)))
private theorem c_47 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (491520) (770048) (32768) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨13,60⟩ ⟨0,0⟩ ⟨136,0⟩ 4) (.leaf ⟨5,9⟩ ⟨1,-3⟩ ⟨212,-16⟩ 3)) (.splitY3 (.leaf ⟨19,60⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨10,11⟩ ⟨0,-1⟩ ⟨124,-56⟩ 4) (.leaf ⟨11,21⟩ ⟨0,-1⟩ ⟨152,-44⟩ 4)) (.splitX2 (.leaf ⟨10,21⟩ ⟨0,-1⟩ ⟨144,-44⟩ 4) (.leaf ⟨10,21⟩ ⟨0,-1⟩ ⟨152,-44⟩ 4)))))
private theorem c_48 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (491520) (770048) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX2 t_47 t_48
private theorem c_49 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (491520) (770048) (32768) (16384) t_49 = true := combine_splitX2 (by decide) c_47 c_48
private def t_50 : TwoVarTree := .splitY2 t_46 t_49
private theorem c_50 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (491520) (770048) (32768) (16384) t_50 = true := combine_splitY2 (by decide) c_46 c_49
private def t_51 : TwoVarTree := .splitY3 t_45 t_50
private theorem c_51 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (491520) (753664) (32768) (32768) t_51 = true := combine_splitY3 (by decide) c_45 c_50
private def t_52 : TwoVarTree := .splitX3 t_44 t_51
private theorem c_52 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (458752) (753664) (65536) (32768) t_52 = true := combine_splitX3 (by decide) c_44 c_51
private def t_53 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨8,45⟩ ⟨0,0⟩ ⟨64,0⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨9,-128⟩ 3)))))
private theorem c_53 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (425984) (753664) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨11,-30⟩ 2) (.leaf ⟨13,89⟩ ⟨0,0⟩ ⟨128,0⟩ 6))) (.splitX2 (.splitX3 (.leaf ⟨22,85⟩ ⟨0,0⟩ ⟨128,0⟩ 8) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨23,-126⟩ 3)) (.splitX3 (.leaf ⟨12,43⟩ ⟨0,0⟩ ⟨64,0⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨26,-125⟩ 3))))
private theorem c_54 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (491520) (737280) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,-127⟩ 4) (.splitY3 (.leaf ⟨21,59⟩ ⟨0,0⟩ ⟨136,-14⟩ 5) (.leaf ⟨19,61⟩ ⟨0,0⟩ ⟨128,0⟩ 3))) (.splitX3 (.splitY3 (.leaf ⟨7,25⟩ ⟨0,0⟩ ⟨50,-2⟩ 3) (.leaf ⟨6,31⟩ ⟨0,0⟩ ⟨72,-4⟩ 7)) (.splitY3 (.leaf ⟨2,59⟩ ⟨0,0⟩ ⟨128,20⟩ 5) (.leaf ⟨20,61⟩ ⟨0,0⟩ ⟨128,0⟩ 3))))
private theorem c_55 : checkTwoVarTree true (-589824) (688128) (65536) (32768) (491520) (770048) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨3,15⟩ ⟨0,0⟩ ⟨35,0⟩ 5) (.leaf ⟨10,63⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitY3 (.leaf ⟨5,15⟩ ⟨0,0⟩ ⟨32,0⟩ 3) (.splitY2 (.leaf ⟨2,13⟩ ⟨1,-2⟩ ⟨214,62⟩ 4) (.leaf ⟨11,17⟩ ⟨0,-1⟩ ⟨156,-56⟩ 8))))
private theorem c_56 : checkTwoVarTree true (-622592) (753664) (32768) (32768) (491520) (770048) (32768) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨10,20⟩ ⟨1,-3⟩ ⟨212,-24⟩ 2) (.leaf ⟨7,10⟩ ⟨1,-2⟩ ⟨212,-8⟩ 4)) (.splitY3 (.leaf ⟨21,61⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨6,13⟩ ⟨0,-3⟩ ⟨212,12⟩ 3)))
private theorem c_57 : checkTwoVarTree true (-557056) (753664) (32768) (32768) (491520) (770048) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX2 t_56 t_57
private theorem c_58 : checkTwoVarTree true (-589824) (753664) (65536) (32768) (491520) (770048) (32768) (16384) t_58 = true := combine_splitX2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitY2 t_55 t_58
private theorem c_59 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (491520) (770048) (32768) (16384) t_59 = true := combine_splitY2 (by decide) c_55 c_58
private def t_60 : TwoVarTree := .splitY3 t_54 t_59
private theorem c_60 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (491520) (753664) (32768) (32768) t_60 = true := combine_splitY3 (by decide) c_54 c_59
private def t_61 : TwoVarTree := .splitX3 t_53 t_60
private theorem c_61 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (458752) (753664) (65536) (32768) t_61 = true := combine_splitX3 (by decide) c_53 c_60
private def t_62 : TwoVarTree := .splitX2 t_52 t_61
private theorem c_62 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (458752) (753664) (65536) (32768) t_62 = true := combine_splitX2 (by decide) c_52 c_61
private def t_63 : TwoVarTree := .splitY2 t_43 t_62
private theorem c_63 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (458752) (753664) (65536) (32768) t_63 = true := combine_splitY2 (by decide) c_43 c_62
private def t_64 : TwoVarTree := .splitY3 t_34 t_63
private theorem c_64 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (458752) (720896) (65536) (65536) t_64 = true := combine_splitY3 (by decide) c_34 c_63
private def t_65 : TwoVarTree := .splitX3 t_33 t_64
private theorem c_65 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (393216) (720896) (131072) (65536) t_65 = true := combine_splitX3 (by decide) c_33 c_64
private def t_66 : TwoVarTree := .splitY3 t_32 t_65
private theorem c_66 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (393216) (655360) (131072) (131072) t_66 = true := combine_splitY3 (by decide) c_32 c_65
private def t_67 : TwoVarTree := .splitX2 t_31 t_66
private theorem c_67 : checkTwoVarTree true (-786432) (655360) (262144) (131072) (393216) (655360) (131072) (131072) t_67 = true := combine_splitX2 (by decide) c_31 c_66
private def t_68 : TwoVarTree := .splitX3 t_0 t_67
private theorem c_68 : checkTwoVarTree true (-786432) (655360) (262144) (131072) (262144) (655360) (262144) (131072) t_68 = true := combine_splitX3 (by decide) c_0 c_67
private def t_69 : TwoVarTree := .skip
private theorem c_69 : checkTwoVarTree true (-917504) (917504) (131072) (131072) (262144) (655360) (262144) (131072) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .skip
private theorem c_70 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (131072) (655360) (131072) (131072) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .skip
private theorem c_71 : checkTwoVarTree true (-720896) (819200) (65536) (32768) (393216) (589824) (131072) (65536) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_72 : checkTwoVarTree true (-720896) (819200) (65536) (32768) (327680) (720896) (65536) (65536) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .skip
private theorem c_73 : checkTwoVarTree true (-753664) (819200) (32768) (32768) (458752) (720896) (65536) (65536) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)
private theorem c_74 : checkTwoVarTree true (-688128) (819200) (32768) (32768) (458752) (688128) (65536) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨11,90⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨3,-128⟩ 3))) .skip)
private theorem c_75 : checkTwoVarTree true (-688128) (819200) (32768) (32768) (425984) (753664) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨10,43⟩ ⟨0,0⟩ ⟨64,0⟩ 5) (.splitY3 (.leaf ⟨22,57⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨11,31⟩ ⟨6,-31⟩ ⟨216,24⟩ 5))) (.splitX3 (.splitY3 (.leaf ⟨10,61⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY2 (.leaf ⟨5,6⟩ ⟨1,-3⟩ ⟨212,-32⟩ 3) .skip)) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨3,6⟩ ⟨1,-2⟩ ⟨204,4⟩ 6) (.leaf ⟨7,12⟩ ⟨1,-4⟩ ⟨218,-10⟩ 2)) .skip) (.leaf ⟨5,7⟩ ⟨2,-5⟩ ⟨154,6⟩ 2))))
private theorem c_76 : checkTwoVarTree true (-688128) (819200) (32768) (32768) (491520) (753664) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitX3 t_75 t_76
private theorem c_77 : checkTwoVarTree true (-688128) (819200) (32768) (32768) (458752) (753664) (65536) (32768) t_77 = true := combine_splitX3 (by decide) c_75 c_76
private def t_78 : TwoVarTree := .splitY3 t_74 t_77
private theorem c_78 : checkTwoVarTree true (-688128) (819200) (32768) (32768) (458752) (720896) (65536) (65536) t_78 = true := combine_splitY3 (by decide) c_74 c_77
private def t_79 : TwoVarTree := .splitX2 t_73 t_78
private theorem c_79 : checkTwoVarTree true (-720896) (819200) (65536) (32768) (458752) (720896) (65536) (65536) t_79 = true := combine_splitX2 (by decide) c_73 c_78
private def t_80 : TwoVarTree := .splitX3 t_72 t_79
private theorem c_80 : checkTwoVarTree true (-720896) (819200) (65536) (32768) (393216) (720896) (131072) (65536) t_80 = true := combine_splitX3 (by decide) c_72 c_79
private def t_81 : TwoVarTree := .splitY3 t_71 t_80
private theorem c_81 : checkTwoVarTree true (-720896) (819200) (65536) (32768) (393216) (655360) (131072) (131072) t_81 = true := combine_splitY3 (by decide) c_71 c_80
private def t_82 : TwoVarTree := .skip
private theorem c_82 : checkTwoVarTree true (-720896) (884736) (65536) (32768) (393216) (655360) (131072) (131072) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitY2 t_81 t_82
private theorem c_83 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (393216) (655360) (131072) (131072) t_83 = true := combine_splitY2 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .skip
private theorem c_84 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (393216) (589824) (131072) (65536) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 .skip (.splitX3 (.leaf ⟨-5,15⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨-5,10⟩ ⟨144,-48⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-5,9⟩ ⟨114,-36⟩ ⟨0,0⟩ 5))))))))
private theorem c_85 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (327680) (720896) (65536) (65536) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_86 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (458752) (688128) (65536) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨28,-125⟩ 2) (.splitY3 (.leaf ⟨9,22⟩ ⟨3,-10⟩ ⟨148,-8⟩ 3) (.leaf ⟨6,11⟩ ⟨1,-3⟩ ⟨212,-44⟩ 3))) (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨15,-62⟩ 2) (.splitY3 (.leaf ⟨15,38⟩ ⟨6,-14⟩ ⟨212,-8⟩ 4) (.leaf ⟨6,8⟩ ⟨1,-3⟩ ⟨212,-36⟩ 4)))))
private theorem c_87 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (425984) (753664) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitX3 (.leaf ⟨26,41⟩ ⟨8,-68⟩ ⟨76,-16⟩ 2) (.leaf ⟨17,52⟩ ⟨22,-52⟩ ⟨192,16⟩ 3)))) .skip)
private theorem c_88 : checkTwoVarTree true (-622592) (884736) (32768) (32768) (425984) (753664) (32768) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨1,-64⟩ 2) (.splitY3 (.leaf ⟨96,-16⟩ ⟨-60,-37⟩ ⟨25,-152⟩ 4) (.leaf ⟨5,11⟩ ⟨4,-8⟩ ⟨148,4⟩ 2))))
private theorem c_89 : checkTwoVarTree true (-557056) (868352) (32768) (16384) (425984) (753664) (32768) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨-14,16⟩ ⟨184,-20⟩ ⟨2,7⟩ 3) (.splitX3 (.splitY2 (.leaf ⟨-13,8⟩ ⟨38,8⟩ ⟨1,11⟩ 2) .skip) (.leaf ⟨16,33⟩ ⟨13,-45⟩ ⟨54,0⟩ 2))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨-118,85⟩ ⟨152,24⟩ ⟨23,69⟩ 5) (.leaf ⟨11,37⟩ ⟨14,-29⟩ ⟨176,0⟩ 4))))
private theorem c_90 : checkTwoVarTree true (-557056) (901120) (32768) (16384) (425984) (753664) (32768) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitY2 t_89 t_90
private theorem c_91 : checkTwoVarTree true (-557056) (884736) (32768) (32768) (425984) (753664) (32768) (32768) t_91 = true := combine_splitY2 (by decide) c_89 c_90
private def t_92 : TwoVarTree := .splitX2 t_88 t_91
private theorem c_92 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (425984) (753664) (32768) (32768) t_92 = true := combine_splitX2 (by decide) c_88 c_91
private def t_93 : TwoVarTree := .splitY2 t_87 t_92
private theorem c_93 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (425984) (753664) (32768) (32768) t_93 = true := combine_splitY2 (by decide) c_87 c_92
private def t_94 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨21,87⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY3 (.leaf ⟨15,27⟩ ⟨1,-5⟩ ⟨212,-16⟩ 2) (.leaf ⟨5,16⟩ ⟨3,-5⟩ ⟨208,48⟩ 2))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨19,-127⟩ 2) (.splitY3 (.leaf ⟨10,25⟩ ⟨3,-6⟩ ⟨154,8⟩ 3) (.splitY2 (.leaf ⟨5,12⟩ ⟨0,-4⟩ ⟨208,28⟩ 5) (.leaf ⟨7,10⟩ ⟨1,-2⟩ ⟨212,-24⟩ 4)))))
private theorem c_94 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (491520) (737280) (32768) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨17,-127⟩ 2)) (.splitY3 (.leaf ⟨23,58⟩ ⟨15,-62⟩ ⟨128,16⟩ 3) (.leaf ⟨13,20⟩ ⟨3,-22⟩ ⟨204,-4⟩ 2))) .skip) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨19,-127⟩ 5) (.splitY3 (.leaf ⟨12,29⟩ ⟨0,0⟩ ⟨64,0⟩ 3) (.leaf ⟨5,9⟩ ⟨2,-5⟩ ⟨204,16⟩ 2))))
private theorem c_95 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (491520) (737280) (32768) (16384) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitY2 t_94 t_95
private theorem c_96 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (491520) (737280) (32768) (16384) t_96 = true := combine_splitY2 (by decide) c_94 c_95
private def t_97 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨7,18⟩ ⟨1,-7⟩ ⟨214,6⟩ 2) (.leaf ⟨5,5⟩ ⟨-1,-4⟩ ⟨212,-54⟩ 6)) (.splitY3 (.leaf ⟨7,12⟩ ⟨1,-3⟩ ⟨216,-22⟩ 3) (.leaf ⟨4,13⟩ ⟨3,-5⟩ ⟨214,52⟩ 2))) (.splitX3 (.splitY3 (.leaf ⟨6,6⟩ ⟨0,-3⟩ ⟨148,-36⟩ 3) (.leaf ⟨4,10⟩ ⟨2,-3⟩ ⟨204,24⟩ 2)) (.splitY3 (.leaf ⟨13,15⟩ ⟨0,-8⟩ ⟨170,-32⟩ 4) (.leaf ⟨3,6⟩ ⟨0,-3⟩ ⟨154,0⟩ 3))))
private theorem c_97 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (491520) (770048) (32768) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨7,10⟩ ⟨1,-12⟩ ⟨200,-20⟩ 2) .skip) (.leaf ⟨7,14⟩ ⟨5,-17⟩ ⟨204,0⟩ 3)) (.splitY3 (.splitY2 (.leaf ⟨3,6⟩ ⟨2,-3⟩ ⟨148,20⟩ 2) .skip) (.leaf ⟨6,12⟩ ⟨5,-15⟩ ⟨212,36⟩ 3))) (.splitX3 (.splitY3 (.leaf ⟨7,14⟩ ⟨5,-9⟩ ⟨212,8⟩ 3) (.leaf ⟨8,13⟩ ⟨5,-11⟩ ⟨218,-2⟩ 4)) (.splitY3 (.leaf ⟨7,12⟩ ⟨2,-9⟩ ⟨212,-4⟩ 3) (.leafQ3 3))))
private theorem c_98 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (491520) (770048) (32768) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitY2 t_97 t_98
private theorem c_99 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (491520) (770048) (32768) (16384) t_99 = true := combine_splitY2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := .splitY3 t_96 t_99
private theorem c_100 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (491520) (753664) (32768) (32768) t_100 = true := combine_splitY3 (by decide) c_96 c_99
private def t_101 : TwoVarTree := .splitX3 t_93 t_100
private theorem c_101 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (458752) (753664) (65536) (32768) t_101 = true := combine_splitX3 (by decide) c_93 c_100
private def t_102 : TwoVarTree := .splitY3 t_86 t_101
private theorem c_102 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (458752) (720896) (65536) (65536) t_102 = true := combine_splitY3 (by decide) c_86 c_101
private def t_103 : TwoVarTree := .splitX3 t_85 t_102
private theorem c_103 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (393216) (720896) (131072) (65536) t_103 = true := combine_splitX3 (by decide) c_85 c_102
private def t_104 : TwoVarTree := .splitY3 t_84 t_103
private theorem c_104 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (393216) (655360) (131072) (131072) t_104 = true := combine_splitY3 (by decide) c_84 c_103
private def t_105 : TwoVarTree := .splitX2 t_83 t_104
private theorem c_105 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (393216) (655360) (131072) (131072) t_105 = true := combine_splitX2 (by decide) c_83 c_104
private def t_106 : TwoVarTree := .splitX3 t_70 t_105
private theorem c_106 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (262144) (655360) (262144) (131072) t_106 = true := combine_splitX3 (by decide) c_70 c_105
private def t_107 : TwoVarTree := .skip
private theorem c_107 : checkTwoVarTree true (-655360) (983040) (131072) (65536) (262144) (655360) (262144) (131072) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := .splitY2 t_106 t_107
private theorem c_108 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (262144) (655360) (262144) (131072) t_108 = true := combine_splitY2 (by decide) c_106 c_107
private def t_109 : TwoVarTree := .splitX2 t_69 t_108
private theorem c_109 : checkTwoVarTree true (-786432) (917504) (262144) (131072) (262144) (655360) (262144) (131072) t_109 = true := combine_splitX2 (by decide) c_69 c_108
private def t_110 : TwoVarTree := .splitY2 t_68 t_109
private theorem c_110 : checkTwoVarTree true (-786432) (786432) (262144) (262144) (262144) (655360) (262144) (131072) t_110 = true := combine_splitY2 (by decide) c_68 c_109

def s3_tree_117 : TwoVarTree := t_110
theorem s3_cert_117 : checkTwoVarTree true (-786432) (786432) (262144) (262144) (262144) (655360) (262144) (131072) s3_tree_117 = true := c_110

end DualSmale
