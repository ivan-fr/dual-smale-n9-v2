import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree false (-917504) (917504) (131072) (131072) (262144) (-786432) (262144) (262144) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,1⟩ 3) (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip)) (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 2)) .skip))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip)
private theorem c_1 : checkTwoVarTree false (-720896) (851968) (65536) (65536) (131072) (-917504) (131072) (131072) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨188,32⟩ ⟨1,1⟩ ⟨0,0⟩ 6) (.leaf ⟨128,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)))
private theorem c_2 : checkTwoVarTree false (-589824) (819200) (65536) (32768) (65536) (-983040) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨186,-4⟩ ⟨1,1⟩ ⟨0,0⟩ 4) (.leaf ⟨176,-8⟩ ⟨1,1⟩ ⟨0,0⟩ 7)) (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 4)) (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨214,24⟩ ⟨1,1⟩ ⟨0,0⟩ 4) (.leaf ⟨190,36⟩ ⟨1,1⟩ ⟨0,0⟩ 3)) (.leaf ⟨212,20⟩ ⟨1,1⟩ ⟨0,0⟩ 7)) (.leaf ⟨160,-80⟩ ⟨1,0⟩ ⟨0,1⟩ 2)))
private theorem c_3 : checkTwoVarTree false (-589824) (819200) (65536) (32768) (196608) (-983040) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX3 t_2 t_3
private theorem c_4 : checkTwoVarTree false (-589824) (819200) (65536) (32768) (131072) (-983040) (131072) (65536) t_4 = true := combine_splitX3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 2) (.leaf ⟨182,40⟩ ⟨1,1⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨182,40⟩ ⟨1,1⟩ ⟨0,0⟩ 4) (.leaf ⟨146,-52⟩ ⟨1,0⟩ ⟨0,2⟩ 2)) (.leaf ⟨176,48⟩ ⟨1,1⟩ ⟨0,0⟩ 4))))
private theorem c_5 : checkTwoVarTree false (-589824) (884736) (65536) (32768) (131072) (-983040) (131072) (65536) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY2 t_4 t_5
private theorem c_6 : checkTwoVarTree false (-589824) (851968) (65536) (65536) (131072) (-983040) (131072) (65536) t_6 = true := combine_splitY2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_7 : checkTwoVarTree false (-589824) (851968) (65536) (65536) (131072) (-851968) (131072) (65536) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY3 t_6 t_7
private theorem c_8 : checkTwoVarTree false (-589824) (851968) (65536) (65536) (131072) (-917504) (131072) (131072) t_8 = true := combine_splitY3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitX2 t_1 t_8
private theorem c_9 : checkTwoVarTree false (-655360) (851968) (131072) (65536) (131072) (-917504) (131072) (131072) t_9 = true := combine_splitX2 (by decide) c_1 c_8
private def t_10 : TwoVarTree := .skip
private theorem c_10 : checkTwoVarTree false (-753664) (819200) (32768) (32768) (327680) (-983040) (65536) (65536) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 5) (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,-24⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨110,-18⟩ ⟨-1,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-8,93⟩ 3))) (.splitY3 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨128,4⟩ ⟨-1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨120,-22⟩ ⟨-1,0⟩ 5))))))
private theorem c_11 : checkTwoVarTree false (-688128) (802816) (32768) (16384) (327680) (-1015808) (65536) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 3) (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨160,-10⟩ ⟨-1,0⟩ 4) .skip) (.leaf ⟨148,-4⟩ ⟨1,1⟩ ⟨0,0⟩ 5)))
private theorem c_12 : checkTwoVarTree false (-688128) (802816) (32768) (16384) (327680) (-950272) (65536) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY3 t_11 t_12
private theorem c_13 : checkTwoVarTree false (-688128) (802816) (32768) (16384) (327680) (-983040) (65536) (65536) t_13 = true := combine_splitY3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .skip
private theorem c_14 : checkTwoVarTree false (-688128) (835584) (32768) (16384) (327680) (-983040) (65536) (65536) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY2 t_13 t_14
private theorem c_15 : checkTwoVarTree false (-688128) (819200) (32768) (32768) (327680) (-983040) (65536) (65536) t_15 = true := combine_splitY2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitX2 t_10 t_15
private theorem c_16 : checkTwoVarTree false (-720896) (819200) (65536) (32768) (327680) (-983040) (65536) (65536) t_16 = true := combine_splitX2 (by decide) c_10 c_15
private def t_17 : TwoVarTree := .skip
private theorem c_17 : checkTwoVarTree false (-753664) (819200) (32768) (32768) (458752) (-983040) (65536) (65536) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .skip
private theorem c_18 : checkTwoVarTree false (-688128) (802816) (32768) (16384) (458752) (-1015808) (65536) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3)
private theorem c_19 : checkTwoVarTree false (-704512) (802816) (16384) (16384) (425984) (-950272) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨110,-36⟩ ⟨-1,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨110,12⟩ ⟨-1,-1⟩ 3)) (.leaf ⟨128,-10⟩ ⟨0,0⟩ ⟨3,95⟩ 6)) (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 3))
private theorem c_20 : checkTwoVarTree false (-671744) (794624) (16384) (8192) (425984) (-950272) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨120,-42⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨108,-24⟩ ⟨-1,0⟩ 3)) (.leaf ⟨128,-16⟩ ⟨0,0⟩ ⟨3,95⟩ 5)) (.splitX3 (.leaf ⟨0,0⟩ ⟨124,-38⟩ ⟨-1,0⟩ 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨112,-2⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨102,-24⟩ ⟨-1,0⟩ 3))))
private theorem c_21 : checkTwoVarTree false (-671744) (811008) (16384) (8192) (425984) (-950272) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY2 t_20 t_21
private theorem c_22 : checkTwoVarTree false (-671744) (802816) (16384) (16384) (425984) (-950272) (32768) (32768) t_22 = true := combine_splitY2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitX2 t_19 t_22
private theorem c_23 : checkTwoVarTree false (-688128) (802816) (32768) (16384) (425984) (-950272) (32768) (32768) t_23 = true := combine_splitX2 (by decide) c_19 c_22
private def t_24 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨120,-48⟩ ⟨-1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨108,-50⟩ ⟨-1,0⟩ 5))) .skip) (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨7,63⟩ 3) (.leaf ⟨142,0⟩ ⟨0,0⟩ ⟨15,95⟩ 7))) (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 4))))
private theorem c_24 : checkTwoVarTree false (-688128) (802816) (32768) (16384) (491520) (-950272) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX3 t_23 t_24
private theorem c_25 : checkTwoVarTree false (-688128) (802816) (32768) (16384) (458752) (-950272) (65536) (32768) t_25 = true := combine_splitX3 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitY3 t_18 t_25
private theorem c_26 : checkTwoVarTree false (-688128) (802816) (32768) (16384) (458752) (-983040) (65536) (65536) t_26 = true := combine_splitY3 (by decide) c_18 c_25
private def t_27 : TwoVarTree := .skip
private theorem c_27 : checkTwoVarTree false (-688128) (835584) (32768) (16384) (458752) (-983040) (65536) (65536) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitY2 t_26 t_27
private theorem c_28 : checkTwoVarTree false (-688128) (819200) (32768) (32768) (458752) (-983040) (65536) (65536) t_28 = true := combine_splitY2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitX2 t_17 t_28
private theorem c_29 : checkTwoVarTree false (-720896) (819200) (65536) (32768) (458752) (-983040) (65536) (65536) t_29 = true := combine_splitX2 (by decide) c_17 c_28
private def t_30 : TwoVarTree := .splitX3 t_16 t_29
private theorem c_30 : checkTwoVarTree false (-720896) (819200) (65536) (32768) (393216) (-983040) (131072) (65536) t_30 = true := combine_splitX3 (by decide) c_16 c_29
private def t_31 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_31 : checkTwoVarTree false (-720896) (819200) (65536) (32768) (327680) (-851968) (65536) (65536) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .skip
private theorem c_32 : checkTwoVarTree false (-753664) (819200) (32768) (32768) (458752) (-851968) (65536) (65536) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 2)
private theorem c_33 : checkTwoVarTree false (-688128) (802816) (32768) (16384) (425984) (-884736) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨108,-56⟩ ⟨-1,0⟩ 6)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3)) .skip)
private theorem c_34 : checkTwoVarTree false (-704512) (802816) (16384) (16384) (491520) (-884736) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨5,41⟩ 3) (.splitX2 (.leaf ⟨-1,1⟩ ⟨104,8⟩ ⟨-1,-1⟩ 3) (.splitY2 (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 7) (.leaf ⟨0,0⟩ ⟨124,4⟩ ⟨-1,-1⟩ 5)))) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨120,0⟩ ⟨0,0⟩ ⟨8,43⟩ 3))) (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 4))
private theorem c_35 : checkTwoVarTree false (-671744) (802816) (16384) (16384) (491520) (-884736) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX2 t_34 t_35
private theorem c_36 : checkTwoVarTree false (-688128) (802816) (32768) (16384) (491520) (-884736) (32768) (32768) t_36 = true := combine_splitX2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .splitX3 t_33 t_36
private theorem c_37 : checkTwoVarTree false (-688128) (802816) (32768) (16384) (458752) (-884736) (65536) (32768) t_37 = true := combine_splitX3 (by decide) c_33 c_36
private def t_38 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_38 : checkTwoVarTree false (-688128) (802816) (32768) (16384) (458752) (-819200) (65536) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY3 t_37 t_38
private theorem c_39 : checkTwoVarTree false (-688128) (802816) (32768) (16384) (458752) (-851968) (65536) (65536) t_39 = true := combine_splitY3 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .skip
private theorem c_40 : checkTwoVarTree false (-688128) (835584) (32768) (16384) (458752) (-851968) (65536) (65536) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY2 t_39 t_40
private theorem c_41 : checkTwoVarTree false (-688128) (819200) (32768) (32768) (458752) (-851968) (65536) (65536) t_41 = true := combine_splitY2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .splitX2 t_32 t_41
private theorem c_42 : checkTwoVarTree false (-720896) (819200) (65536) (32768) (458752) (-851968) (65536) (65536) t_42 = true := combine_splitX2 (by decide) c_32 c_41
private def t_43 : TwoVarTree := .splitX3 t_31 t_42
private theorem c_43 : checkTwoVarTree false (-720896) (819200) (65536) (32768) (393216) (-851968) (131072) (65536) t_43 = true := combine_splitX3 (by decide) c_31 c_42
private def t_44 : TwoVarTree := .splitY3 t_30 t_43
private theorem c_44 : checkTwoVarTree false (-720896) (819200) (65536) (32768) (393216) (-917504) (131072) (131072) t_44 = true := combine_splitY3 (by decide) c_30 c_43
private def t_45 : TwoVarTree := .skip
private theorem c_45 : checkTwoVarTree false (-720896) (884736) (65536) (32768) (393216) (-917504) (131072) (131072) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY2 t_44 t_45
private theorem c_46 : checkTwoVarTree false (-720896) (851968) (65536) (65536) (393216) (-917504) (131072) (131072) t_46 = true := combine_splitY2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨154,-8⟩ ⟨1,1⟩ ⟨0,0⟩ 7) (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 4))) (.splitY3 .skip (.splitX2 (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 6) .skip)))
private theorem c_47 : checkTwoVarTree false (-622592) (802816) (32768) (16384) (327680) (-1015808) (65536) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitX3 (.leaf ⟨216,14⟩ ⟨1,1⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 5) (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨164,16⟩ ⟨1,1⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 3)) (.leaf ⟨160,16⟩ ⟨1,1⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 3))))
private theorem c_48 : checkTwoVarTree false (-622592) (802816) (32768) (16384) (327680) (-950272) (65536) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitY3 t_47 t_48
private theorem c_49 : checkTwoVarTree false (-622592) (802816) (32768) (16384) (327680) (-983040) (65536) (65536) t_49 = true := combine_splitY3 (by decide) c_47 c_48
private def t_50 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨180,-10⟩ ⟨1,1⟩ ⟨0,0⟩ 4) (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 3)) (.splitY3 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-9,94⟩ 4)))) (.splitY2 (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 3)) (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 3))))) (.splitX3 (.leaf ⟨206,24⟩ ⟨1,1⟩ ⟨0,0⟩ 2) (.leaf ⟨162,16⟩ ⟨1,1⟩ ⟨0,0⟩ 5)))
private theorem c_50 : checkTwoVarTree false (-622592) (835584) (32768) (16384) (327680) (-983040) (65536) (65536) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY2 t_49 t_50
private theorem c_51 : checkTwoVarTree false (-622592) (819200) (32768) (32768) (327680) (-983040) (65536) (65536) t_51 = true := combine_splitY2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨188,14⟩ ⟨1,1⟩ ⟨0,0⟩ 3) (.leaf ⟨200,28⟩ ⟨1,1⟩ ⟨0,0⟩ 3))) (.splitY3 .skip (.splitX3 (.splitY2 .skip (.leaf ⟨168,32⟩ ⟨1,1⟩ ⟨0,0⟩ 3)) .skip))) (.splitX3 (.leaf ⟨218,58⟩ ⟨1,1⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨168,32⟩ ⟨1,1⟩ ⟨0,0⟩ 3) .skip) .skip) (.splitX3 (.leaf ⟨25,-2⟩ ⟨0,0⟩ ⟨0,8⟩ 3) (.leaf ⟨120,-4⟩ ⟨0,0⟩ ⟨-1,44⟩ 3))) (.leaf ⟨192,40⟩ ⟨1,1⟩ ⟨0,0⟩ 3))))
private theorem c_52 : checkTwoVarTree false (-557056) (819200) (32768) (32768) (327680) (-983040) (65536) (65536) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX2 t_51 t_52
private theorem c_53 : checkTwoVarTree false (-589824) (819200) (65536) (32768) (327680) (-983040) (65536) (65536) t_53 = true := combine_splitX2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .skip
private theorem c_54 : checkTwoVarTree false (-589824) (819200) (65536) (32768) (458752) (-1015808) (65536) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,64⟩ 4) (.splitX2 (.splitY2 .skip (.leaf ⟨34,-3⟩ ⟨0,0⟩ ⟨1,24⟩ 6)) .skip)) (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨112,-10⟩ ⟨0,0⟩ ⟨4,65⟩ 4) (.leaf ⟨34,-2⟩ ⟨0,0⟩ ⟨1,17⟩ 3))) (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 5)) (.leaf ⟨180,16⟩ ⟨1,1⟩ ⟨0,0⟩ 3)))
private theorem c_55 : checkTwoVarTree false (-622592) (802816) (32768) (16384) (425984) (-950272) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,64⟩ 3) (.leaf ⟨72,-5⟩ ⟨0,0⟩ ⟨2,48⟩ 5)) (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨0,21⟩ 3) (.splitY3 (.leaf ⟨120,-8⟩ ⟨0,0⟩ ⟨3,65⟩ 3) (.leaf ⟨144,-22⟩ ⟨0,0⟩ ⟨4,69⟩ 3)))) (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 4)))
private theorem c_56 : checkTwoVarTree false (-622592) (835584) (32768) (16384) (425984) (-950272) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitY2 t_55 t_56
private theorem c_57 : checkTwoVarTree false (-622592) (819200) (32768) (32768) (425984) (-950272) (32768) (32768) t_57 = true := combine_splitY2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.leaf ⟨188,32⟩ ⟨1,1⟩ ⟨0,0⟩ 3)) .skip) (.splitX3 (.leaf ⟨206,48⟩ ⟨1,1⟩ ⟨0,0⟩ 3) (.splitY2 .skip (.leaf ⟨174,48⟩ ⟨1,1⟩ ⟨0,0⟩ 3))))
private theorem c_58 : checkTwoVarTree false (-557056) (819200) (32768) (32768) (425984) (-950272) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX2 t_57 t_58
private theorem c_59 : checkTwoVarTree false (-589824) (819200) (65536) (32768) (425984) (-950272) (32768) (32768) t_59 = true := combine_splitX2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitX2 (.splitY3 .skip (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨7,64⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨7,64⟩ 5)) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨7,64⟩ 5) (.leaf ⟨188,12⟩ ⟨1,1⟩ ⟨0,0⟩ 3))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨10,63⟩ 3))) (.splitY3 .skip (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨190,32⟩ ⟨1,1⟩ ⟨0,0⟩ 3) .skip)) .skip)))
private theorem c_60 : checkTwoVarTree false (-589824) (819200) (65536) (32768) (491520) (-950272) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitX3 t_59 t_60
private theorem c_61 : checkTwoVarTree false (-589824) (819200) (65536) (32768) (458752) (-950272) (65536) (32768) t_61 = true := combine_splitX3 (by decide) c_59 c_60
private def t_62 : TwoVarTree := .splitY3 t_54 t_61
private theorem c_62 : checkTwoVarTree false (-589824) (819200) (65536) (32768) (458752) (-983040) (65536) (65536) t_62 = true := combine_splitY3 (by decide) c_54 c_61
private def t_63 : TwoVarTree := .splitX3 t_53 t_62
private theorem c_63 : checkTwoVarTree false (-589824) (819200) (65536) (32768) (393216) (-983040) (131072) (65536) t_63 = true := combine_splitX3 (by decide) c_53 c_62
private def t_64 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 4) .skip) (.splitY3 (.splitY2 (.splitX3 (.leaf ⟨172,32⟩ ⟨1,1⟩ ⟨0,0⟩ 3) (.splitY3 .skip (.splitX2 (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 3) (.leaf ⟨196,32⟩ ⟨1,1⟩ ⟨0,0⟩ 2)))) (.leaf ⟨172,32⟩ ⟨1,1⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨212,42⟩ ⟨1,1⟩ ⟨0,0⟩ 3) (.leaf ⟨208,48⟩ ⟨1,1⟩ ⟨0,0⟩ 3))))
private theorem c_64 : checkTwoVarTree false (-589824) (884736) (65536) (32768) (327680) (-983040) (65536) (65536) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.splitY2 (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 4)) .skip)))) .skip)
private theorem c_65 : checkTwoVarTree false (-622592) (884736) (32768) (32768) (458752) (-983040) (65536) (65536) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .skip
private theorem c_66 : checkTwoVarTree false (-557056) (884736) (32768) (32768) (458752) (-1015808) (65536) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,65⟩ 4) (.leaf ⟨174,48⟩ ⟨1,1⟩ ⟨0,0⟩ 2)) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨1,32⟩ 3)) (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨0,21⟩ 3) (.splitX2 (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 6) (.leaf ⟨182,56⟩ ⟨1,1⟩ ⟨0,0⟩ 2)))) (.splitX2 (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 4)))
private theorem c_67 : checkTwoVarTree false (-557056) (884736) (32768) (32768) (425984) (-950272) (32768) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY3 .skip (.splitX3 (.leaf ⟨174,48⟩ ⟨1,1⟩ ⟨0,0⟩ 3) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨5,32⟩ 5)))
private theorem c_68 : checkTwoVarTree false (-557056) (884736) (32768) (32768) (491520) (-950272) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitX3 t_67 t_68
private theorem c_69 : checkTwoVarTree false (-557056) (884736) (32768) (32768) (458752) (-950272) (65536) (32768) t_69 = true := combine_splitX3 (by decide) c_67 c_68
private def t_70 : TwoVarTree := .splitY3 t_66 t_69
private theorem c_70 : checkTwoVarTree false (-557056) (884736) (32768) (32768) (458752) (-983040) (65536) (65536) t_70 = true := combine_splitY3 (by decide) c_66 c_69
private def t_71 : TwoVarTree := .splitX2 t_65 t_70
private theorem c_71 : checkTwoVarTree false (-589824) (884736) (65536) (32768) (458752) (-983040) (65536) (65536) t_71 = true := combine_splitX2 (by decide) c_65 c_70
private def t_72 : TwoVarTree := .splitX3 t_64 t_71
private theorem c_72 : checkTwoVarTree false (-589824) (884736) (65536) (32768) (393216) (-983040) (131072) (65536) t_72 = true := combine_splitX3 (by decide) c_64 c_71
private def t_73 : TwoVarTree := .splitY2 t_63 t_72
private theorem c_73 : checkTwoVarTree false (-589824) (851968) (65536) (65536) (393216) (-983040) (131072) (65536) t_73 = true := combine_splitY2 (by decide) c_63 c_72
private def t_74 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)
private theorem c_74 : checkTwoVarTree false (-589824) (851968) (65536) (65536) (327680) (-851968) (65536) (65536) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨2,25⟩ 4) (.leaf ⟨186,-22⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) (.splitX2 (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 2) (.leaf ⟨172,-46⟩ ⟨1,0⟩ ⟨1,5⟩ 2)))
private theorem c_75 : checkTwoVarTree false (-589824) (851968) (65536) (65536) (425984) (-884736) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨5,41⟩ 3) (.splitY3 (.leaf ⟨60,-5⟩ ⟨0,0⟩ ⟨6,32⟩ 3) (.leaf ⟨144,-10⟩ ⟨0,0⟩ ⟨13,67⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))
private theorem c_76 : checkTwoVarTree false (-638976) (794624) (16384) (8192) (491520) (-884736) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨5,41⟩ 3) (.splitX2 (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 5) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨12,65⟩ 3) (.leaf ⟨144,-20⟩ ⟨0,0⟩ ⟨12,67⟩ 3)))) (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 3))
private theorem c_77 : checkTwoVarTree false (-638976) (811008) (16384) (8192) (491520) (-884736) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY2 t_76 t_77
private theorem c_78 : checkTwoVarTree false (-638976) (802816) (16384) (16384) (491520) (-884736) (32768) (32768) t_78 = true := combine_splitY2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨190,32⟩ ⟨1,1⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨128,-4⟩ ⟨0,0⟩ ⟨12,65⟩ 4) (.leaf ⟨94,-2⟩ ⟨0,0⟩ ⟨8,41⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))
private theorem c_79 : checkTwoVarTree false (-606208) (802816) (16384) (16384) (491520) (-884736) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitX2 t_78 t_79
private theorem c_80 : checkTwoVarTree false (-622592) (802816) (32768) (16384) (491520) (-884736) (32768) (32768) t_80 = true := combine_splitX2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨5,41⟩ 3) (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 8)) (.splitX3 (.leaf ⟨0,0⟩ ⟨112,2⟩ ⟨-1,0⟩ 5) (.leaf ⟨30,-4⟩ ⟨0,0⟩ ⟨2,11⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨5,42⟩ 3) (.splitX2 .skip (.leaf ⟨-1,1⟩ ⟨108,-18⟩ ⟨-1,-1⟩ 3))) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨2,11⟩ 3))))
private theorem c_81 : checkTwoVarTree false (-638976) (835584) (16384) (16384) (491520) (-884736) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.leaf ⟨190,32⟩ ⟨1,1⟩ ⟨0,0⟩ 3)
private theorem c_82 : checkTwoVarTree false (-606208) (835584) (16384) (16384) (491520) (-884736) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitX2 t_81 t_82
private theorem c_83 : checkTwoVarTree false (-622592) (835584) (32768) (16384) (491520) (-884736) (32768) (32768) t_83 = true := combine_splitX2 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitY2 t_80 t_83
private theorem c_84 : checkTwoVarTree false (-622592) (819200) (32768) (32768) (491520) (-884736) (32768) (32768) t_84 = true := combine_splitY2 (by decide) c_80 c_83
private def t_85 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨3,21⟩ 4) (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨7,40⟩ 8))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨4,25⟩ 4))
private theorem c_85 : checkTwoVarTree false (-557056) (819200) (32768) (32768) (491520) (-884736) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX2 t_84 t_85
private theorem c_86 : checkTwoVarTree false (-589824) (819200) (65536) (32768) (491520) (-884736) (32768) (32768) t_86 = true := combine_splitX2 (by decide) c_84 c_85
private def t_87 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 .skip (.splitY2 (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 5) .skip)) .skip) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨5,42⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨7,40⟩ 5)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨4,25⟩ 3)))
private theorem c_87 : checkTwoVarTree false (-589824) (884736) (65536) (32768) (491520) (-884736) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitY2 t_86 t_87
private theorem c_88 : checkTwoVarTree false (-589824) (851968) (65536) (65536) (491520) (-884736) (32768) (32768) t_88 = true := combine_splitY2 (by decide) c_86 c_87
private def t_89 : TwoVarTree := .splitX3 t_75 t_88
private theorem c_89 : checkTwoVarTree false (-589824) (851968) (65536) (65536) (458752) (-884736) (65536) (32768) t_89 = true := combine_splitX3 (by decide) c_75 c_88
private def t_90 : TwoVarTree := (.leaf ⟨178,-16⟩ ⟨1,0⟩ ⟨0,0⟩ 3)
private theorem c_90 : checkTwoVarTree false (-589824) (851968) (65536) (65536) (458752) (-819200) (65536) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitY3 t_89 t_90
private theorem c_91 : checkTwoVarTree false (-589824) (851968) (65536) (65536) (458752) (-851968) (65536) (65536) t_91 = true := combine_splitY3 (by decide) c_89 c_90
private def t_92 : TwoVarTree := .splitX3 t_74 t_91
private theorem c_92 : checkTwoVarTree false (-589824) (851968) (65536) (65536) (393216) (-851968) (131072) (65536) t_92 = true := combine_splitX3 (by decide) c_74 c_91
private def t_93 : TwoVarTree := .splitY3 t_73 t_92
private theorem c_93 : checkTwoVarTree false (-589824) (851968) (65536) (65536) (393216) (-917504) (131072) (131072) t_93 = true := combine_splitY3 (by decide) c_73 c_92
private def t_94 : TwoVarTree := .splitX2 t_46 t_93
private theorem c_94 : checkTwoVarTree false (-655360) (851968) (131072) (65536) (393216) (-917504) (131072) (131072) t_94 = true := combine_splitX2 (by decide) c_46 c_93
private def t_95 : TwoVarTree := .splitX3 t_9 t_94
private theorem c_95 : checkTwoVarTree false (-655360) (851968) (131072) (65536) (262144) (-917504) (262144) (131072) t_95 = true := combine_splitX3 (by decide) c_9 c_94
private def t_96 : TwoVarTree := (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_96 : checkTwoVarTree false (-655360) (851968) (131072) (65536) (262144) (-655360) (262144) (131072) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitY3 t_95 t_96
private theorem c_97 : checkTwoVarTree false (-655360) (851968) (131072) (65536) (262144) (-786432) (262144) (262144) t_97 = true := combine_splitY3 (by decide) c_95 c_96
private def t_98 : TwoVarTree := .skip
private theorem c_98 : checkTwoVarTree false (-655360) (983040) (131072) (65536) (262144) (-786432) (262144) (262144) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitY2 t_97 t_98
private theorem c_99 : checkTwoVarTree false (-655360) (917504) (131072) (131072) (262144) (-786432) (262144) (262144) t_99 = true := combine_splitY2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := .splitX2 t_0 t_99
private theorem c_100 : checkTwoVarTree false (-786432) (917504) (262144) (131072) (262144) (-786432) (262144) (262144) t_100 = true := combine_splitX2 (by decide) c_0 c_99

def s2_tree_67 : TwoVarTree := t_100
theorem s2_cert_67 : checkTwoVarTree false (-786432) (917504) (262144) (131072) (262144) (-786432) (262144) (262144) s2_tree_67 = true := c_100

end DualSmale
