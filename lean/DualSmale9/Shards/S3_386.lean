import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨91,94⟩ ⟨0,0⟩ ⟨128,-2⟩ 2) .skip))) .skip) .skip)
private theorem c_0 : checkTwoVarTree true (589824) (589824) (65536) (65536) (720896) (688128) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨104,-12⟩ ⟨0,0⟩ ⟨31,-41⟩ 2) .skip) (.splitX3 (.leaf ⟨142,-8⟩ ⟨11,-10⟩ ⟨18,-23⟩ 2) (.leaf ⟨116,-8⟩ ⟨0,0⟩ ⟨33,-37⟩ 3)))
private theorem c_1 : checkTwoVarTree true (720896) (557056) (65536) (32768) (688128) (671744) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨107,130⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY3 (.leaf ⟨109,128⟩ ⟨0,0⟩ ⟨128,8⟩ 2) (.leaf ⟨128,-8⟩ ⟨0,0⟩ ⟨81,-91⟩ 3))) (.splitX3 (.leaf ⟨74,0⟩ ⟨33,-29⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨144,-4⟩ ⟨63,-56⟩ ⟨0,0⟩ 4) (.leaf ⟨92,89⟩ ⟨0,0⟩ ⟨128,0⟩ 2))))
private theorem c_2 : checkTwoVarTree true (720896) (622592) (65536) (32768) (688128) (671744) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (720896) (589824) (65536) (65536) (688128) (671744) (32768) (16384) t_3 = true := combine_splitY2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitX2 .skip (.splitX3 (.leaf ⟨88,93⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY3 (.leaf ⟨132,-8⟩ ⟨0,0⟩ ⟨53,-60⟩ 5) .skip)))
private theorem c_4 : checkTwoVarTree true (720896) (557056) (65536) (32768) (688128) (704512) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨136,2⟩ ⟨0,0⟩ ⟨93,-102⟩ 2) (.leaf ⟨62,85⟩ ⟨0,0⟩ ⟨128,12⟩ 7)) (.splitY3 (.leaf ⟨65,64⟩ ⟨0,0⟩ ⟨128,0⟩ 2) .skip))
private theorem c_5 : checkTwoVarTree true (688128) (622592) (32768) (32768) (688128) (704512) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨105,120⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY2 (.leaf ⟨104,97⟩ ⟨0,0⟩ ⟨128,-8⟩ 2) (.splitX2 (.leaf ⟨78,81⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.leaf ⟨99,86⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.splitY2 (.leaf ⟨107,114⟩ ⟨0,0⟩ ⟨128,4⟩ 3) (.leaf ⟨91,90⟩ ⟨0,0⟩ ⟨128,0⟩ 8)) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨71,-107⟩ 5) (.leaf ⟨65,65⟩ ⟨0,0⟩ ⟨128,0⟩ 3))))
private theorem c_6 : checkTwoVarTree true (753664) (622592) (32768) (32768) (688128) (704512) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (720896) (622592) (65536) (32768) (688128) (704512) (32768) (16384) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitY2 t_4 t_7
private theorem c_8 : checkTwoVarTree true (720896) (589824) (65536) (65536) (688128) (704512) (32768) (16384) t_8 = true := combine_splitY2 (by decide) c_4 c_7
private def t_9 : TwoVarTree := .splitY3 t_3 t_8
private theorem c_9 : checkTwoVarTree true (720896) (589824) (65536) (65536) (688128) (688128) (32768) (32768) t_9 = true := combine_splitY3 (by decide) c_3 c_8
private def t_10 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨143,134⟩ ⟨0,0⟩ ⟨80,0⟩ 3) .skip) .skip)) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨95,86⟩ ⟨0,0⟩ ⟨128,0⟩ 3) .skip) .skip) (.splitX3 (.splitY3 (.leaf ⟨95,86⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.splitY2 (.leaf ⟨94,87⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.leaf ⟨94,87⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.splitY3 (.leaf ⟨97,84⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.splitY2 .skip (.splitX2 .skip (.leafQ3 4)))))))
private theorem c_10 : checkTwoVarTree true (720896) (589824) (65536) (65536) (753664) (671744) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨77,-102⟩ 4) (.leaf ⟨67,64⟩ ⟨0,0⟩ ⟨128,0⟩ 7)) (.splitY2 .skip (.splitX2 .skip (.leafQ3 3)))) (.splitY3 (.splitY2 .skip (.leaf ⟨35,32⟩ ⟨0,0⟩ ⟨64,0⟩ 4)) .skip))))
private theorem c_11 : checkTwoVarTree true (720896) (589824) (65536) (65536) (753664) (704512) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY3 t_10 t_11
private theorem c_12 : checkTwoVarTree true (720896) (589824) (65536) (65536) (753664) (688128) (32768) (32768) t_12 = true := combine_splitY3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitX3 t_9 t_12
private theorem c_13 : checkTwoVarTree true (720896) (589824) (65536) (65536) (720896) (688128) (65536) (32768) t_13 = true := combine_splitX3 (by decide) c_9 c_12
private def t_14 : TwoVarTree := .splitX2 t_0 t_13
private theorem c_14 : checkTwoVarTree true (655360) (589824) (131072) (65536) (720896) (688128) (65536) (32768) t_14 = true := combine_splitX2 (by decide) c_0 c_13
private def t_15 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨62,69⟩ ⟨0,0⟩ ⟨128,0⟩ 2) .skip) .skip) (.splitX3 (.splitY3 (.leaf ⟨78,81⟩ ⟨0,0⟩ ⟨128,-6⟩ 2) (.leaf ⟨31,33⟩ ⟨0,0⟩ ⟨64,0⟩ 2)) (.splitY3 (.leaf ⟨65,75⟩ ⟨0,0⟩ ⟨128,4⟩ 3) (.splitY2 .skip (.leaf ⟨39,43⟩ ⟨0,0⟩ ⟨96,4⟩ 2)))))
private theorem c_15 : checkTwoVarTree true (589824) (688128) (65536) (32768) (688128) (671744) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨37,36⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨37,37⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitY3 (.leaf ⟨39,36⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY2 .skip (.leaf ⟨39,37⟩ ⟨0,0⟩ ⟨128,0⟩ 3))))
private theorem c_16 : checkTwoVarTree true (557056) (753664) (32768) (32768) (688128) (671744) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨136,-18⟩ ⟨73,-126⟩ ⟨38,-52⟩ 5) (.splitY2 (.leaf ⟨53,53⟩ ⟨0,0⟩ ⟨128,-4⟩ 2) (.leaf ⟨17,29⟩ ⟨62,8⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitY2 (.leaf ⟨65,61⟩ ⟨15,-2⟩ ⟨128,-4⟩ 3) (.leaf ⟨55,56⟩ ⟨40,-4⟩ ⟨100,0⟩ 5)) (.splitY2 (.leaf ⟨41,45⟩ ⟨0,0⟩ ⟨112,8⟩ 4) (.leaf ⟨39,37⟩ ⟨0,0⟩ ⟨128,0⟩ 5))))
private theorem c_17 : checkTwoVarTree true (622592) (753664) (32768) (32768) (688128) (671744) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (589824) (753664) (65536) (32768) (688128) (671744) (32768) (16384) t_18 = true := combine_splitX2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitY2 t_15 t_18
private theorem c_19 : checkTwoVarTree true (589824) (720896) (65536) (65536) (688128) (671744) (32768) (16384) t_19 = true := combine_splitY2 (by decide) c_15 c_18
private def t_20 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨41,54⟩ ⟨0,0⟩ ⟨112,12⟩ 5) (.leaf ⟨37,39⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitY3 (.leaf ⟨39,38⟩ ⟨0,0⟩ ⟨128,0⟩ 8) .skip)))
private theorem c_20 : checkTwoVarTree true (589824) (688128) (65536) (32768) (688128) (704512) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨37,42⟩ ⟨0,0⟩ ⟨128,4⟩ 2) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2)))) (.splitY3 (.splitY2 .skip (.leafQ3 4)) .skip))
private theorem c_21 : checkTwoVarTree true (557056) (753664) (32768) (32768) (688128) (704512) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨37,54⟩ ⟨0,0⟩ ⟨128,20⟩ 3) (.leaf ⟨37,38⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY2 (.leaf ⟨37,39⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitX2 (.leafQ3 3) (.leaf ⟨35,42⟩ ⟨128,0⟩ ⟨0,0⟩ 1))))
private theorem c_22 : checkTwoVarTree true (622592) (753664) (32768) (32768) (671744) (704512) (16384) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨39,38⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitX2 (.leafQ3 3) (.leafQ3 4))) (.splitY2 (.splitX2 .skip (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_23 : checkTwoVarTree true (622592) (753664) (32768) (32768) (704512) (704512) (16384) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX3 t_22 t_23
private theorem c_24 : checkTwoVarTree true (622592) (753664) (32768) (32768) (688128) (704512) (32768) (16384) t_24 = true := combine_splitX3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitX2 t_21 t_24
private theorem c_25 : checkTwoVarTree true (589824) (753664) (65536) (32768) (688128) (704512) (32768) (16384) t_25 = true := combine_splitX2 (by decide) c_21 c_24
private def t_26 : TwoVarTree := .splitY2 t_20 t_25
private theorem c_26 : checkTwoVarTree true (589824) (720896) (65536) (65536) (688128) (704512) (32768) (16384) t_26 = true := combine_splitY2 (by decide) c_20 c_25
private def t_27 : TwoVarTree := .splitY3 t_19 t_26
private theorem c_27 : checkTwoVarTree true (589824) (720896) (65536) (65536) (688128) (688128) (32768) (32768) t_27 = true := combine_splitY3 (by decide) c_19 c_26
private def t_28 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨49,40⟩ ⟨0,0⟩ ⟨96,-8⟩ 3)) .skip) .skip))
private theorem c_28 : checkTwoVarTree true (589824) (688128) (65536) (32768) (753664) (671744) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨41,40⟩ ⟨0,0⟩ ⟨128,4⟩ 4)) .skip) .skip)
private theorem c_29 : checkTwoVarTree true (557056) (753664) (32768) (32768) (753664) (671744) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨41,36⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitX2 (.leafQ3 3) (.leafQ3 7))) (.splitY2 (.leaf ⟨41,37⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_30 : checkTwoVarTree true (622592) (753664) (32768) (32768) (737280) (671744) (16384) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 5) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 .skip (.leafQ3 3)))
private theorem c_31 : checkTwoVarTree true (622592) (753664) (32768) (32768) (770048) (671744) (16384) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX3 t_30 t_31
private theorem c_32 : checkTwoVarTree true (622592) (753664) (32768) (32768) (753664) (671744) (32768) (16384) t_32 = true := combine_splitX3 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitX2 t_29 t_32
private theorem c_33 : checkTwoVarTree true (589824) (753664) (65536) (32768) (753664) (671744) (32768) (16384) t_33 = true := combine_splitX2 (by decide) c_29 c_32
private def t_34 : TwoVarTree := .splitY2 t_28 t_33
private theorem c_34 : checkTwoVarTree true (589824) (720896) (65536) (65536) (753664) (671744) (32768) (16384) t_34 = true := combine_splitY2 (by decide) c_28 c_33
private def t_35 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 .skip (.leafQ3 3))) (.splitY3 (.leafQ3 6) .skip))))
private theorem c_35 : checkTwoVarTree true (589824) (720896) (65536) (65536) (753664) (704512) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitY3 t_34 t_35
private theorem c_36 : checkTwoVarTree true (589824) (720896) (65536) (65536) (753664) (688128) (32768) (32768) t_36 = true := combine_splitY3 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .splitX3 t_27 t_36
private theorem c_37 : checkTwoVarTree true (589824) (720896) (65536) (65536) (720896) (688128) (65536) (32768) t_37 = true := combine_splitX3 (by decide) c_27 c_36
private def t_38 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨62,-8⟩ ⟨35,-48⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨32,0⟩ ⟨24,-25⟩ ⟨0,0⟩ 2) (.leaf ⟨63,80⟩ ⟨128,16⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitY2 (.leaf ⟨93,88⟩ ⟨0,0⟩ ⟨128,-6⟩ 2) (.leaf ⟨79,96⟩ ⟨144,8⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨81,70⟩ ⟨0,0⟩ ⟨128,-8⟩ 3) (.leaf ⟨65,66⟩ ⟨0,0⟩ ⟨128,0⟩ 4))))
private theorem c_38 : checkTwoVarTree true (688128) (688128) (32768) (32768) (688128) (671744) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitX3 (.leaf ⟨95,86⟩ ⟨112,-2⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨128,-24⟩ ⟨65,-88⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨77,-103⟩ ⟨0,0⟩ 4)))
private theorem c_39 : checkTwoVarTree true (753664) (688128) (32768) (32768) (688128) (671744) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (720896) (688128) (65536) (32768) (688128) (671744) (32768) (16384) t_40 = true := combine_splitX2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨38,43⟩ ⟨82,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨63,73⟩ ⟨134,4⟩ ⟨0,0⟩ 4) (.splitY2 (.splitX2 (.leaf ⟨37,48⟩ ⟨96,4⟩ ⟨0,0⟩ 2) (.leaf ⟨39,40⟩ ⟨80,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨19,21⟩ ⟨48,0⟩ ⟨0,0⟩ 2)))) (.splitY2 (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2)))
private theorem c_41 : checkTwoVarTree true (720896) (753664) (65536) (32768) (688128) (671744) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (720896) (720896) (65536) (65536) (688128) (671744) (32768) (16384) t_42 = true := combine_splitY2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨31,38⟩ ⟨0,0⟩ ⟨64,4⟩ 2) (.leaf ⟨33,38⟩ ⟨12,0⟩ ⟨64,4⟩ 3)) (.splitY2 (.leaf ⟨62,73⟩ ⟨15,0⟩ ⟨128,0⟩ 5) (.splitX2 (.leaf ⟨37,39⟩ ⟨0,0⟩ ⟨96,0⟩ 2) (.leaf ⟨39,43⟩ ⟨92,0⟩ ⟨0,0⟩ 2))))
private theorem c_43 : checkTwoVarTree true (688128) (688128) (32768) (32768) (671744) (704512) (16384) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨65,64⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.splitX2 (.leafQ3 4) (.leaf ⟨47,43⟩ ⟨96,-4⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 4))))
private theorem c_44 : checkTwoVarTree true (688128) (688128) (32768) (32768) (704512) (704512) (16384) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitX3 t_43 t_44
private theorem c_45 : checkTwoVarTree true (688128) (688128) (32768) (32768) (688128) (704512) (32768) (16384) t_45 = true := combine_splitX3 (by decide) c_43 c_44
private def t_46 : TwoVarTree := (.splitY3 (.leaf ⟨23,21⟩ ⟨34,0⟩ ⟨0,0⟩ 2) (.leaf ⟨69,63⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_46 : checkTwoVarTree true (753664) (688128) (32768) (32768) (671744) (704512) (16384) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨69,61⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨46,43⟩ ⟨82,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leaf ⟨70,61⟩ ⟨118,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨41,41⟩ ⟨92,0⟩ ⟨0,0⟩ 2) (.leaf ⟨47,43⟩ ⟨96,0⟩ ⟨0,0⟩ 1))))
private theorem c_47 : checkTwoVarTree true (753664) (688128) (32768) (32768) (704512) (704512) (16384) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX3 t_46 t_47
private theorem c_48 : checkTwoVarTree true (753664) (688128) (32768) (32768) (688128) (704512) (32768) (16384) t_48 = true := combine_splitX3 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitX2 t_45 t_48
private theorem c_49 : checkTwoVarTree true (720896) (688128) (65536) (32768) (688128) (704512) (32768) (16384) t_49 = true := combine_splitX2 (by decide) c_45 c_48
private def t_50 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨42,49⟩ ⟨104,2⟩ ⟨0,0⟩ 2) (.leaf ⟨42,47⟩ ⟨112,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.splitX2 (.leaf ⟨37,44⟩ ⟨112,4⟩ ⟨0,0⟩ 2) (.leaf ⟨43,45⟩ ⟨110,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨42,47⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_50 : checkTwoVarTree true (688128) (753664) (32768) (32768) (671744) (704512) (16384) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨37,48⟩ ⟨112,8⟩ ⟨0,0⟩ 2) (.leaf ⟨13,14⟩ ⟨32,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨19,21⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨43,45⟩ ⟨122,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leafQ3 4) (.leaf ⟨39,42⟩ ⟨128,0⟩ ⟨0,0⟩ 1))))
private theorem c_51 : checkTwoVarTree true (688128) (753664) (32768) (32768) (704512) (704512) (16384) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX3 t_50 t_51
private theorem c_52 : checkTwoVarTree true (688128) (753664) (32768) (32768) (688128) (704512) (32768) (16384) t_52 = true := combine_splitX3 (by decide) c_50 c_51
private def t_53 : TwoVarTree := (.splitX3 (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitY3 (.splitY2 (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.splitX2 (.leaf ⟨45,45⟩ ⟨112,0⟩ ⟨0,0⟩ 1) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2))))
private theorem c_53 : checkTwoVarTree true (753664) (753664) (32768) (32768) (688128) (704512) (32768) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitX2 t_52 t_53
private theorem c_54 : checkTwoVarTree true (720896) (753664) (65536) (32768) (688128) (704512) (32768) (16384) t_54 = true := combine_splitX2 (by decide) c_52 c_53
private def t_55 : TwoVarTree := .splitY2 t_49 t_54
private theorem c_55 : checkTwoVarTree true (720896) (720896) (65536) (65536) (688128) (704512) (32768) (16384) t_55 = true := combine_splitY2 (by decide) c_49 c_54
private def t_56 : TwoVarTree := .splitY3 t_42 t_55
private theorem c_56 : checkTwoVarTree true (720896) (720896) (65536) (65536) (688128) (688128) (32768) (32768) t_56 = true := combine_splitY3 (by decide) c_42 c_55
private def t_57 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨68,61⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitY2 (.leaf ⟨34,31⟩ ⟨0,0⟩ ⟨64,0⟩ 4) (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 2))))) (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leafQ3 3))) (.splitY2 .skip (.splitX2 .skip (.leafQ3 2)))))
private theorem c_57 : checkTwoVarTree true (688128) (688128) (32768) (32768) (753664) (671744) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨96,85⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨136,-8⟩ ⟨95,-101⟩ ⟨0,0⟩ 5)) (.splitY2 (.splitX2 (.leaf ⟨34,31⟩ ⟨0,0⟩ ⟨64,0⟩ 2) (.leaf ⟨24,21⟩ ⟨32,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨69,64⟩ ⟨128,0⟩ ⟨0,0⟩ 6)))
private theorem c_58 : checkTwoVarTree true (753664) (688128) (32768) (32768) (737280) (671744) (16384) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨70,61⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.leaf ⟨24,21⟩ ⟨32,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨67,64⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨35,32⟩ ⟨56,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨35,31⟩ ⟨0,0⟩ ⟨64,0⟩ 4)) (.splitX2 (.leafQ3 3) (.leaf ⟨35,32⟩ ⟨64,0⟩ ⟨0,0⟩ 3))))
private theorem c_59 : checkTwoVarTree true (753664) (688128) (32768) (32768) (770048) (671744) (16384) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (753664) (688128) (32768) (32768) (753664) (671744) (32768) (16384) t_60 = true := combine_splitX3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitX2 t_57 t_60
private theorem c_61 : checkTwoVarTree true (720896) (688128) (65536) (32768) (753664) (671744) (32768) (16384) t_61 = true := combine_splitX2 (by decide) c_57 c_60
private def t_62 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨37,46⟩ ⟨88,4⟩ ⟨0,0⟩ 3) (.leaf ⟨65,67⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨41,47⟩ ⟨104,-2⟩ ⟨0,0⟩ 2) (.leaf ⟨39,42⟩ ⟨88,0⟩ ⟨0,0⟩ 1))) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨39,46⟩ ⟨96,4⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨41,47⟩ ⟨122,0⟩ ⟨0,0⟩ 2) (.leaf ⟨39,42⟩ ⟨112,0⟩ ⟨0,0⟩ 1))))
private theorem c_62 : checkTwoVarTree true (688128) (753664) (32768) (32768) (737280) (671744) (16384) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 5)) (.splitX2 (.leafQ3 3) (.leaf ⟨13,14⟩ ⟨32,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_63 : checkTwoVarTree true (688128) (753664) (32768) (32768) (770048) (671744) (16384) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitX3 t_62 t_63
private theorem c_64 : checkTwoVarTree true (688128) (753664) (32768) (32768) (753664) (671744) (32768) (16384) t_64 = true := combine_splitX3 (by decide) c_62 c_63
private def t_65 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨15,15⟩ ⟨32,0⟩ ⟨0,0⟩ 1) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2)))
private theorem c_65 : checkTwoVarTree true (753664) (753664) (32768) (32768) (737280) (671744) (16384) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨45,45⟩ ⟨88,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitX2 (.leaf ⟨45,45⟩ ⟨104,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2) .skip)))
private theorem c_66 : checkTwoVarTree true (753664) (753664) (32768) (32768) (770048) (671744) (16384) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitX3 t_65 t_66
private theorem c_67 : checkTwoVarTree true (753664) (753664) (32768) (32768) (753664) (671744) (32768) (16384) t_67 = true := combine_splitX3 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitX2 t_64 t_67
private theorem c_68 : checkTwoVarTree true (720896) (753664) (65536) (32768) (753664) (671744) (32768) (16384) t_68 = true := combine_splitX2 (by decide) c_64 c_67
private def t_69 : TwoVarTree := .splitY2 t_61 t_68
private theorem c_69 : checkTwoVarTree true (720896) (720896) (65536) (65536) (753664) (671744) (32768) (16384) t_69 = true := combine_splitY2 (by decide) c_61 c_68
private def t_70 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 .skip (.splitX2 .skip (.leafQ3 2)))) .skip)
private theorem c_70 : checkTwoVarTree true (688128) (688128) (32768) (32768) (753664) (704512) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 4) (.leaf ⟨70,61⟩ ⟨112,0⟩ ⟨0,0⟩ 6)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leaf ⟨35,32⟩ ⟨64,0⟩ ⟨0,0⟩ 2)))
private theorem c_71 : checkTwoVarTree true (753664) (688128) (32768) (32768) (737280) (696320) (16384) (8192) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 5)) (.splitX2 (.leafQ3 3) (.leaf ⟨14,13⟩ ⟨32,0⟩ ⟨0,0⟩ 2)))
private theorem c_72 : checkTwoVarTree true (753664) (688128) (32768) (32768) (737280) (712704) (16384) (8192) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY3 t_71 t_72
private theorem c_73 : checkTwoVarTree true (753664) (688128) (32768) (32768) (737280) (704512) (16384) (16384) t_73 = true := combine_splitY3 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 4))) (.splitY2 (.splitX2 .skip (.leafQ3 2)) (.leaf ⟨47,43⟩ ⟨1,0⟩ ⟨128,0⟩ 5)))
private theorem c_74 : checkTwoVarTree true (753664) (688128) (32768) (32768) (770048) (704512) (16384) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX3 t_73 t_74
private theorem c_75 : checkTwoVarTree true (753664) (688128) (32768) (32768) (753664) (704512) (32768) (16384) t_75 = true := combine_splitX3 (by decide) c_73 c_74
private def t_76 : TwoVarTree := .splitX2 t_70 t_75
private theorem c_76 : checkTwoVarTree true (720896) (688128) (65536) (32768) (753664) (704512) (32768) (16384) t_76 = true := combine_splitX2 (by decide) c_70 c_75
private def t_77 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 4)) (.splitX2 (.leafQ3 3) (.leaf ⟨43,47⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_77 : checkTwoVarTree true (688128) (753664) (32768) (32768) (737280) (704512) (16384) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 3) (.leafQ3 4)))
private theorem c_78 : checkTwoVarTree true (688128) (753664) (32768) (32768) (770048) (704512) (16384) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitX3 t_77 t_78
private theorem c_79 : checkTwoVarTree true (688128) (753664) (32768) (32768) (753664) (704512) (32768) (16384) t_79 = true := combine_splitX3 (by decide) c_77 c_78
private def t_80 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨5,5⟩ ⟨12,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX2 (.leafQ3 4) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2) .skip)))
private theorem c_80 : checkTwoVarTree true (753664) (753664) (32768) (32768) (737280) (704512) (16384) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leafQ3 4) .skip)) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 3) .skip)))
private theorem c_81 : checkTwoVarTree true (753664) (753664) (32768) (32768) (770048) (704512) (16384) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX3 t_80 t_81
private theorem c_82 : checkTwoVarTree true (753664) (753664) (32768) (32768) (753664) (704512) (32768) (16384) t_82 = true := combine_splitX3 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .splitX2 t_79 t_82
private theorem c_83 : checkTwoVarTree true (720896) (753664) (65536) (32768) (753664) (704512) (32768) (16384) t_83 = true := combine_splitX2 (by decide) c_79 c_82
private def t_84 : TwoVarTree := .splitY2 t_76 t_83
private theorem c_84 : checkTwoVarTree true (720896) (720896) (65536) (65536) (753664) (704512) (32768) (16384) t_84 = true := combine_splitY2 (by decide) c_76 c_83
private def t_85 : TwoVarTree := .splitY3 t_69 t_84
private theorem c_85 : checkTwoVarTree true (720896) (720896) (65536) (65536) (753664) (688128) (32768) (32768) t_85 = true := combine_splitY3 (by decide) c_69 c_84
private def t_86 : TwoVarTree := .splitX3 t_56 t_85
private theorem c_86 : checkTwoVarTree true (720896) (720896) (65536) (65536) (720896) (688128) (65536) (32768) t_86 = true := combine_splitX3 (by decide) c_56 c_85
private def t_87 : TwoVarTree := .splitX2 t_37 t_86
private theorem c_87 : checkTwoVarTree true (655360) (720896) (131072) (65536) (720896) (688128) (65536) (32768) t_87 = true := combine_splitX2 (by decide) c_37 c_86
private def t_88 : TwoVarTree := .splitY2 t_14 t_87
private theorem c_88 : checkTwoVarTree true (655360) (655360) (131072) (131072) (720896) (688128) (65536) (32768) t_88 = true := combine_splitY2 (by decide) c_14 c_87

def s3_tree_386 : TwoVarTree := t_88
theorem s3_cert_386 : checkTwoVarTree true (655360) (655360) (131072) (131072) (720896) (688128) (65536) (32768) s3_tree_386 = true := c_88

end DualSmale
