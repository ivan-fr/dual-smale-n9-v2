import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitY3 .skip (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 .skip (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 .skip (.leaf ⟨19,6⟩ ⟨0,0⟩ ⟨0,4⟩ 3)) .skip)) .skip)) .skip)) .skip)) .skip)
private theorem c_0 : checkTwoVarTree false (-262144) (655360) (262144) (131072) (655360) (-917504) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (655360) (-983040) (131072) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨164,-48⟩ ⟨1,0⟩ ⟨3,3⟩ 3) .skip)) .skip) .skip) (.splitX2 (.splitX3 (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨7,24⟩ 3) (.leaf ⟨210,-4⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨150,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨142,-4⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitY3 .skip (.splitX3 (.leaf ⟨162,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) .skip))) (.splitX3 (.leaf ⟨186,16⟩ ⟨1,0⟩ ⟨0,0⟩ 4) .skip)))
private theorem c_2 : checkTwoVarTree false (-458752) (819200) (65536) (32768) (589824) (-851968) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨172,-80⟩ ⟨1,0⟩ ⟨16,14⟩ 3) (.splitX3 (.leaf ⟨144,-16⟩ ⟨1,0⟩ ⟨4,12⟩ 3) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨3,10⟩ 4))) (.splitY3 .skip (.splitX3 (.leaf ⟨48,0⟩ ⟨0,0⟩ ⟨7,19⟩ 4) .skip))) (.splitX3 (.leaf ⟨136,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.splitY3 (.splitX3 (.leaf ⟨128,-6⟩ ⟨0,0⟩ ⟨15,40⟩ 6) (.leaf ⟨108,-4⟩ ⟨0,0⟩ ⟨17,38⟩ 4)) (.leaf ⟨162,-16⟩ ⟨1,0⟩ ⟨6,7⟩ 3))))
private theorem c_3 : checkTwoVarTree false (-491520) (884736) (32768) (32768) (589824) (-851968) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.leaf ⟨140,-4⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) .skip) (.leaf ⟨128,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5))
private theorem c_4 : checkTwoVarTree false (-425984) (884736) (32768) (32768) (589824) (-851968) (65536) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX2 t_3 t_4
private theorem c_5 : checkTwoVarTree false (-458752) (884736) (65536) (32768) (589824) (-851968) (65536) (65536) t_5 = true := combine_splitX2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitY2 t_2 t_5
private theorem c_6 : checkTwoVarTree false (-458752) (851968) (65536) (65536) (589824) (-851968) (65536) (65536) t_6 = true := combine_splitY2 (by decide) c_2 c_5
private def t_7 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitY2 .skip (.leaf ⟨218,80⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitY2 .skip (.splitX2 (.leaf ⟨214,36⟩ ⟨1,0⟩ ⟨8,13⟩ 4) .skip))))
private theorem c_7 : checkTwoVarTree false (-327680) (851968) (65536) (65536) (589824) (-851968) (65536) (65536) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX2 t_6 t_7
private theorem c_8 : checkTwoVarTree false (-393216) (851968) (131072) (65536) (589824) (-851968) (65536) (65536) t_8 = true := combine_splitX2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨96,-8⟩ ⟨1,0⟩ ⟨3,4⟩ 5) (.leaf ⟨164,-36⟩ ⟨1,0⟩ ⟨9,20⟩ 2)) (.leaf ⟨114,-8⟩ ⟨1,0⟩ ⟨2,4⟩ 3)) .skip) (.splitY2 (.leaf ⟨152,-32⟩ ⟨1,0⟩ ⟨12,22⟩ 4) .skip)) (.splitX3 (.leaf ⟨142,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨158,-16⟩ ⟨1,0⟩ ⟨9,12⟩ 3)))
private theorem c_9 : checkTwoVarTree false (-491520) (950272) (32768) (32768) (589824) (-851968) (65536) (65536) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨144,0⟩ ⟨1,0⟩ ⟨8,13⟩ 6) (.leaf ⟨140,-2⟩ ⟨1,0⟩ ⟨5,11⟩ 3))) (.leaf ⟨140,16⟩ ⟨1,0⟩ ⟨0,0⟩ 4))
private theorem c_10 : checkTwoVarTree false (-425984) (950272) (32768) (32768) (589824) (-851968) (65536) (65536) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX2 t_9 t_10
private theorem c_11 : checkTwoVarTree false (-458752) (950272) (65536) (32768) (589824) (-851968) (65536) (65536) t_11 = true := combine_splitX2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .skip
private theorem c_12 : checkTwoVarTree false (-458752) (1015808) (65536) (32768) (589824) (-851968) (65536) (65536) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY2 t_11 t_12
private theorem c_13 : checkTwoVarTree false (-458752) (983040) (65536) (65536) (589824) (-851968) (65536) (65536) t_13 = true := combine_splitY2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨188,16⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨128,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨128,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6) (.leaf ⟨216,42⟩ ⟨1,0⟩ ⟨2,2⟩ 4)))
private theorem c_14 : checkTwoVarTree false (-327680) (983040) (65536) (65536) (589824) (-851968) (65536) (65536) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX2 t_13 t_14
private theorem c_15 : checkTwoVarTree false (-393216) (983040) (131072) (65536) (589824) (-851968) (65536) (65536) t_15 = true := combine_splitX2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitY2 t_8 t_15
private theorem c_16 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (589824) (-851968) (65536) (65536) t_16 = true := combine_splitY2 (by decide) c_8 c_15
private def t_17 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 .skip (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 .skip (.leaf ⟨162,-8⟩ ⟨1,0⟩ ⟨13,14⟩ 5)) (.splitY3 .skip (.leaf ⟨196,16⟩ ⟨1,0⟩ ⟨14,23⟩ 3)))) .skip)) .skip) (.splitX2 (.splitY3 .skip (.splitX3 (.splitY2 (.splitX2 (.splitY3 .skip (.leaf ⟨144,0⟩ ⟨1,0⟩ ⟨9,12⟩ 3)) (.leaf ⟨184,0⟩ ⟨1,0⟩ ⟨11,15⟩ 3)) .skip) .skip)) (.splitY3 .skip (.splitX3 (.splitY2 (.leaf ⟨218,22⟩ ⟨1,0⟩ ⟨17,23⟩ 3) (.leaf ⟨210,40⟩ ⟨1,0⟩ ⟨9,19⟩ 3)) .skip))))
private theorem c_17 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (720896) (-851968) (65536) (65536) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX3 t_16 t_17
private theorem c_18 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (655360) (-851968) (131072) (65536) t_18 = true := combine_splitX3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitY3 t_1 t_18
private theorem c_19 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (655360) (-917504) (131072) (131072) t_19 = true := combine_splitY3 (by decide) c_1 c_18
private def t_20 : TwoVarTree := .skip
private theorem c_20 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (655360) (-983040) (131072) (65536) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX2 (.splitY3 .skip (.splitX3 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) .skip)) .skip)
private theorem c_21 : checkTwoVarTree false (-131072) (851968) (131072) (65536) (589824) (-851968) (65536) (65536) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY3 (.splitX2 (.leaf ⟨218,80⟩ ⟨1,0⟩ ⟨3,16⟩ 4) (.leaf ⟨218,50⟩ ⟨1,0⟩ ⟨7,19⟩ 4)) (.splitX3 (.leaf ⟨216,32⟩ ⟨1,-1⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨192,0⟩ ⟨1,-1⟩ ⟨0,0⟩ 4) (.leaf ⟨196,40⟩ ⟨1,-1⟩ ⟨0,0⟩ 3))))
private theorem c_22 : checkTwoVarTree false (-196608) (950272) (65536) (32768) (589824) (-851968) (65536) (65536) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨128,-8⟩ ⟨1,-1⟩ ⟨0,0⟩ 4) (.leaf ⟨204,60⟩ ⟨1,0⟩ ⟨3,12⟩ 2)) (.leaf ⟨218,50⟩ ⟨1,0⟩ ⟨4,8⟩ 2)) (.leaf ⟨172,16⟩ ⟨1,-1⟩ ⟨0,0⟩ 7))
private theorem c_23 : checkTwoVarTree false (-196608) (1015808) (65536) (32768) (589824) (-851968) (65536) (65536) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY2 t_22 t_23
private theorem c_24 : checkTwoVarTree false (-196608) (983040) (65536) (65536) (589824) (-851968) (65536) (65536) t_24 = true := combine_splitY2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨218,64⟩ ⟨1,-1⟩ ⟨0,0⟩ 6) (.leaf ⟨218,90⟩ ⟨1,-1⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨1,-1⟩ ⟨0,0⟩ 3))
private theorem c_25 : checkTwoVarTree false (-65536) (983040) (65536) (65536) (589824) (-851968) (65536) (65536) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX2 t_24 t_25
private theorem c_26 : checkTwoVarTree false (-131072) (983040) (131072) (65536) (589824) (-851968) (65536) (65536) t_26 = true := combine_splitX2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitY2 t_21 t_26
private theorem c_27 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (589824) (-851968) (65536) (65536) t_27 = true := combine_splitY2 (by decide) c_21 c_26
private def t_28 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨218,52⟩ ⟨1,0⟩ ⟨11,22⟩ 3) .skip)) (.splitY3 .skip (.splitX3 (.leaf ⟨218,66⟩ ⟨1,-1⟩ ⟨7,17⟩ 3) .skip))))
private theorem c_28 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (720896) (-851968) (65536) (65536) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX3 t_27 t_28
private theorem c_29 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (655360) (-851968) (131072) (65536) t_29 = true := combine_splitX3 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitY3 t_20 t_29
private theorem c_30 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (655360) (-917504) (131072) (131072) t_30 = true := combine_splitY3 (by decide) c_20 c_29
private def t_31 : TwoVarTree := .splitX2 t_19 t_30
private theorem c_31 : checkTwoVarTree false (-262144) (917504) (262144) (131072) (655360) (-917504) (131072) (131072) t_31 = true := combine_splitX2 (by decide) c_19 c_30
private def t_32 : TwoVarTree := .splitY2 t_0 t_31
private theorem c_32 : checkTwoVarTree false (-262144) (786432) (262144) (262144) (655360) (-917504) (131072) (131072) t_32 = true := combine_splitY2 (by decide) c_0 c_31
private def t_33 : TwoVarTree := .skip
private theorem c_33 : checkTwoVarTree false (-262144) (786432) (262144) (262144) (917504) (-917504) (131072) (131072) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX3 t_32 t_33
private theorem c_34 : checkTwoVarTree false (-262144) (786432) (262144) (262144) (786432) (-917504) (262144) (131072) t_34 = true := combine_splitX3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨136,64⟩ ⟨0,0⟩ ⟨0,15⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))) (.splitY2 .skip (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨8,11⟩ 2) .skip)) .skip))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))) .skip)
private theorem c_35 : checkTwoVarTree false (-262144) (655360) (262144) (131072) (655360) (-655360) (131072) (131072) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨3,6⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_36 : checkTwoVarTree false (-393216) (851968) (131072) (65536) (589824) (-720896) (65536) (65536) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨178,0⟩ ⟨1,0⟩ ⟨10,11⟩ 4) .skip) (.leaf ⟨190,16⟩ ⟨1,0⟩ ⟨11,15⟩ 4)) .skip) (.splitX2 (.leaf ⟨188,0⟩ ⟨1,0⟩ ⟨13,14⟩ 5) (.leaf ⟨202,40⟩ ⟨1,0⟩ ⟨9,19⟩ 4))) (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨198,0⟩ ⟨1,0⟩ ⟨28,32⟩ 3) (.leaf ⟨204,16⟩ ⟨1,0⟩ ⟨21,28⟩ 2)) (.leaf ⟨216,50⟩ ⟨1,0⟩ ⟨19,37⟩ 5))))
private theorem c_37 : checkTwoVarTree false (-458752) (851968) (65536) (65536) (720896) (-753664) (65536) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitX3 (.leaf ⟨30,0⟩ ⟨0,0⟩ ⟨2,3⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7)))
private theorem c_38 : checkTwoVarTree false (-458752) (851968) (65536) (65536) (720896) (-688128) (65536) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY3 t_37 t_38
private theorem c_39 : checkTwoVarTree false (-458752) (851968) (65536) (65536) (720896) (-720896) (65536) (65536) t_39 = true := combine_splitY3 (by decide) c_37 c_38
private def t_40 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨218,84⟩ ⟨1,0⟩ ⟨7,21⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 8))) .skip) (.splitX3 (.leaf ⟨128,56⟩ ⟨0,0⟩ ⟨1,14⟩ 2) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨4,5⟩ 4)))
private theorem c_40 : checkTwoVarTree false (-327680) (851968) (65536) (65536) (720896) (-720896) (65536) (65536) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitX2 t_39 t_40
private theorem c_41 : checkTwoVarTree false (-393216) (851968) (131072) (65536) (720896) (-720896) (65536) (65536) t_41 = true := combine_splitX2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .splitX3 t_36 t_41
private theorem c_42 : checkTwoVarTree false (-393216) (851968) (131072) (65536) (655360) (-720896) (131072) (65536) t_42 = true := combine_splitX3 (by decide) c_36 c_41
private def t_43 : TwoVarTree := (.splitX3 (.leaf ⟨218,90⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.splitY3 (.splitX3 (.leaf ⟨174,16⟩ ⟨1,0⟩ ⟨0,0⟩ 7) (.leaf ⟨128,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨212,56⟩ ⟨1,0⟩ ⟨0,0⟩ 7)))
private theorem c_43 : checkTwoVarTree false (-458752) (983040) (65536) (65536) (655360) (-720896) (131072) (65536) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨218,26⟩ ⟨1,-1⟩ ⟨0,0⟩ 4)) (.splitY3 (.splitX3 (.leaf ⟨218,90⟩ ⟨1,0⟩ ⟨4,11⟩ 4) (.leaf ⟨218,24⟩ ⟨1,0⟩ ⟨19,25⟩ 5)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨214,0⟩ ⟨1,-1⟩ ⟨0,0⟩ 7))))
private theorem c_44 : checkTwoVarTree false (-327680) (983040) (65536) (65536) (655360) (-720896) (131072) (65536) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitX2 t_43 t_44
private theorem c_45 : checkTwoVarTree false (-393216) (983040) (131072) (65536) (655360) (-720896) (131072) (65536) t_45 = true := combine_splitX2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitY2 t_42 t_45
private theorem c_46 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (655360) (-720896) (131072) (65536) t_46 = true := combine_splitY2 (by decide) c_42 c_45
private def t_47 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY2 (.leaf ⟨192,-72⟩ ⟨0,0⟩ ⟨1,1⟩ 3) (.leaf ⟨204,80⟩ ⟨0,0⟩ ⟨2,3⟩ 3)))
private theorem c_47 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (655360) (-589824) (131072) (65536) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY3 t_46 t_47
private theorem c_48 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (655360) (-655360) (131072) (131072) t_48 = true := combine_splitY3 (by decide) c_46 c_47
private def t_49 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6)) (.splitX2 (.leaf ⟨212,90⟩ ⟨1,-1⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_49 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (589824) (-720896) (65536) (65536) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨176,80⟩ ⟨0,0⟩ ⟨1,14⟩ 2) .skip)) (.splitY3 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip)))
private theorem c_50 : checkTwoVarTree false (-131072) (851968) (131072) (65536) (720896) (-720896) (65536) (65536) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨218,28⟩ ⟨1,-1⟩ ⟨8,11⟩ 4) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨128,0⟩ ⟨1,-1⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7) (.leaf ⟨148,0⟩ ⟨0,-1⟩ ⟨0,0⟩ 5)) (.leaf ⟨218,16⟩ ⟨0,-1⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨128,0⟩ ⟨1,-1⟩ ⟨0,0⟩ 2) (.leaf ⟨212,4⟩ ⟨0,-1⟩ ⟨0,0⟩ 4))))
private theorem c_51 : checkTwoVarTree false (-131072) (983040) (131072) (65536) (720896) (-720896) (65536) (65536) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitY2 t_50 t_51
private theorem c_52 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (720896) (-720896) (65536) (65536) t_52 = true := combine_splitY2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitX3 t_49 t_52
private theorem c_53 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (655360) (-720896) (131072) (65536) t_53 = true := combine_splitX3 (by decide) c_49 c_52
private def t_54 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨146,-42⟩ ⟨0,0⟩ ⟨1,1⟩ 3) (.leaf ⟨210,74⟩ ⟨0,0⟩ ⟨0,1⟩ 2)))
private theorem c_54 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (655360) (-589824) (131072) (65536) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY3 t_53 t_54
private theorem c_55 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (655360) (-655360) (131072) (131072) t_55 = true := combine_splitY3 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitX2 t_48 t_55
private theorem c_56 : checkTwoVarTree false (-262144) (917504) (262144) (131072) (655360) (-655360) (131072) (131072) t_56 = true := combine_splitX2 (by decide) c_48 c_55
private def t_57 : TwoVarTree := .splitY2 t_35 t_56
private theorem c_57 : checkTwoVarTree false (-262144) (786432) (262144) (262144) (655360) (-655360) (131072) (131072) t_57 = true := combine_splitY2 (by decide) c_35 c_56
private def t_58 : TwoVarTree := (.splitX2 (.splitY3 .skip (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨11,9⟩ 3)) .skip)) .skip)) .skip)
private theorem c_58 : checkTwoVarTree false (-262144) (655360) (262144) (131072) (917504) (-655360) (131072) (131072) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.splitY3 .skip (.splitX3 (.splitY2 .skip (.leaf ⟨144,12⟩ ⟨0,0⟩ ⟨23,37⟩ 5)) .skip)) .skip) (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨218,46⟩ ⟨1,0⟩ ⟨21,28⟩ 3) .skip)) (.splitY3 .skip (.splitX3 (.leaf ⟨124,-12⟩ ⟨0,0⟩ ⟨17,19⟩ 3) .skip)))) .skip)
private theorem c_59 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (917504) (-720896) (131072) (65536) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨76,0⟩ ⟨0,0⟩ ⟨9,9⟩ 3) (.leaf ⟨96,0⟩ ⟨0,0⟩ ⟨17,19⟩ 2)) (.leaf ⟨176,16⟩ ⟨0,0⟩ ⟨11,9⟩ 3)) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨10,9⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_60 : checkTwoVarTree false (-393216) (851968) (131072) (65536) (851968) (-589824) (65536) (65536) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨9,9⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨9,9⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_61 : checkTwoVarTree false (-393216) (983040) (131072) (65536) (851968) (-589824) (65536) (65536) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitY2 t_60 t_61
private theorem c_62 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (851968) (-589824) (65536) (65536) t_62 = true := combine_splitY2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .skip
private theorem c_63 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (983040) (-589824) (65536) (65536) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitX3 t_62 t_63
private theorem c_64 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (917504) (-589824) (131072) (65536) t_64 = true := combine_splitX3 (by decide) c_62 c_63
private def t_65 : TwoVarTree := .splitY3 t_59 t_64
private theorem c_65 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (917504) (-655360) (131072) (131072) t_65 = true := combine_splitY3 (by decide) c_59 c_64
private def t_66 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨78,-4⟩ ⟨0,0⟩ ⟨8,9⟩ 3) .skip)) (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨9,9⟩ 4)))) .skip) (.splitX3 (.splitY2 (.splitX2 (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip) (.splitX2 (.splitY3 (.leaf ⟨176,-6⟩ ⟨0,0⟩ ⟨10,9⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))) .skip))
private theorem c_66 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (917504) (-655360) (131072) (131072) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitX2 t_65 t_66
private theorem c_67 : checkTwoVarTree false (-262144) (917504) (262144) (131072) (917504) (-655360) (131072) (131072) t_67 = true := combine_splitX2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitY2 t_58 t_67
private theorem c_68 : checkTwoVarTree false (-262144) (786432) (262144) (262144) (917504) (-655360) (131072) (131072) t_68 = true := combine_splitY2 (by decide) c_58 c_67
private def t_69 : TwoVarTree := .splitX3 t_57 t_68
private theorem c_69 : checkTwoVarTree false (-262144) (786432) (262144) (262144) (786432) (-655360) (262144) (131072) t_69 = true := combine_splitX3 (by decide) c_57 c_68
private def t_70 : TwoVarTree := .splitY3 t_34 t_69
private theorem c_70 : checkTwoVarTree false (-262144) (786432) (262144) (262144) (786432) (-786432) (262144) (262144) t_70 = true := combine_splitY3 (by decide) c_34 c_69

def s2_tree_73 : TwoVarTree := t_70
theorem s2_cert_73 : checkTwoVarTree false (-262144) (786432) (262144) (262144) (786432) (-786432) (262144) (262144) s2_tree_73 = true := c_70

end DualSmale
