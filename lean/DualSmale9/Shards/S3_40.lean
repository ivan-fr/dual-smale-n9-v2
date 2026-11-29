import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨56,0⟩ ⟨0,0⟩ ⟨25,-59⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨56,-115⟩ 2)) (.splitX3 (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨50,-117⟩ 4) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨29,-57⟩ 2)))
private theorem c_0 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (688128) (671744) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨112,16⟩ ⟨0,0⟩ ⟨77,-118⟩ 3) (.leaf ⟨96,4⟩ ⟨0,0⟩ ⟨75,-130⟩ 5))) (.splitX2 .skip (.splitX3 (.leaf ⟨112,8⟩ ⟨0,0⟩ ⟨67,-134⟩ 4) (.leaf ⟨11,27⟩ ⟨0,0⟩ ⟨48,4⟩ 7)))) (.splitX3 (.leaf ⟨15,34⟩ ⟨0,0⟩ ⟨48,0⟩ 5) (.leaf ⟨23,40⟩ ⟨0,0⟩ ⟨64,0⟩ 4)))
private theorem c_1 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (688128) (671744) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (688128) (671744) (32768) (16384) t_2 = true := combine_splitY2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨46,-119⟩ 3) (.splitY3 (.leaf ⟨40,73⟩ ⟨0,0⟩ ⟨144,-12⟩ 3) (.leaf ⟨23,60⟩ ⟨0,0⟩ ⟨128,4⟩ 5))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨48,-119⟩ 3) (.splitY3 (.leaf ⟨42,73⟩ ⟨0,0⟩ ⟨144,-16⟩ 3) (.leaf ⟨13,30⟩ ⟨0,0⟩ ⟨64,0⟩ 5))))
private theorem c_3 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (688128) (704512) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨47,-119⟩ 4) (.splitY3 (.leaf ⟨31,58⟩ ⟨0,0⟩ ⟨128,-16⟩ 4) (.leaf ⟨21,61⟩ ⟨0,0⟩ ⟨142,22⟩ 6))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨49,-118⟩ 4) (.splitY3 (.leaf ⟨17,29⟩ ⟨0,0⟩ ⟨66,-6⟩ 4) (.leaf ⟨22,61⟩ ⟨0,0⟩ ⟨144,14⟩ 6))))
private theorem c_4 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (688128) (704512) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (688128) (704512) (32768) (16384) t_5 = true := combine_splitY2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitY3 t_2 t_5
private theorem c_6 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (688128) (688128) (32768) (32768) t_6 = true := combine_splitY3 (by decide) c_2 c_5
private def t_7 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨96,0⟩ ⟨0,0⟩ ⟨92,-143⟩ 3) (.leaf ⟨80,-14⟩ ⟨0,0⟩ ⟨60,-143⟩ 3)) (.splitY3 (.leaf ⟨29,53⟩ ⟨0,0⟩ ⟨136,8⟩ 3) (.leafQ3 3))) (.splitX3 (.splitY3 (.leaf ⟨37,76⟩ ⟨0,0⟩ ⟨148,16⟩ 3) (.leaf ⟨80,-12⟩ ⟨0,0⟩ ⟨59,-142⟩ 3)) (.splitY3 (.leaf ⟨15,34⟩ ⟨0,0⟩ ⟨82,10⟩ 3) (.leafQ3 4))))
private theorem c_7 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (753664) (671744) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨38,53⟩ ⟨0,0⟩ ⟨128,-10⟩ 3) (.leaf ⟨29,55⟩ ⟨0,0⟩ ⟨132,6⟩ 3)) (.leafQ3 4)) (.splitX3 (.splitY3 (.leaf ⟨39,53⟩ ⟨0,0⟩ ⟨128,-16⟩ 3) (.leaf ⟨18,55⟩ ⟨0,0⟩ ⟨120,26⟩ 3)) (.leafQ3 4)))
private theorem c_8 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (753664) (671744) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (753664) (671744) (32768) (16384) t_9 = true := combine_splitY2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨80,-4⟩ ⟨0,0⟩ ⟨72,-151⟩ 4) (.leaf ⟨17,60⟩ ⟨0,0⟩ ⟨144,20⟩ 5)) (.leafQ3 4)) (.splitX3 (.splitY3 (.leaf ⟨33,65⟩ ⟨0,0⟩ ⟨152,4⟩ 4) (.leaf ⟨15,30⟩ ⟨0,0⟩ ⟨78,-2⟩ 6)) (.leafQ3 5)))
private theorem c_10 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (753664) (704512) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨16,29⟩ ⟨0,0⟩ ⟨80,0⟩ 4) (.leafQ3 4)) (.leafQ3 3)) (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨17,58⟩ ⟨0,0⟩ ⟨134,22⟩ 3) (.leafQ3 4)) (.leafQ3 5)) (.leafQ3 3)))
private theorem c_11 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (753664) (704512) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (753664) (704512) (32768) (16384) t_12 = true := combine_splitY2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitY3 t_9 t_12
private theorem c_13 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (753664) (688128) (32768) (32768) t_13 = true := combine_splitY3 (by decide) c_9 c_12
private def t_14 : TwoVarTree := .splitX3 t_6 t_13
private theorem c_14 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (720896) (688128) (65536) (32768) t_14 = true := combine_splitX3 (by decide) c_6 c_13
private def t_15 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨51,101⟩ ⟨0,0⟩ ⟨128,-8⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨60,-113⟩ 2)) .skip) (.splitX2 (.splitX3 (.leaf ⟨48,101⟩ ⟨0,0⟩ ⟨144,-4⟩ 5) (.leaf ⟨47,80⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitX3 (.leaf ⟨27,42⟩ ⟨0,0⟩ ⟨64,-8⟩ 5) .skip)))
private theorem c_15 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (688128) (671744) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨25,-59⟩ 3) (.splitY3 (.leaf ⟨15,24⟩ ⟨0,0⟩ ⟨48,-4⟩ 3) .skip)) .skip) (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨51,-117⟩ 4) (.splitY3 (.leaf ⟨31,58⟩ ⟨0,0⟩ ⟨128,-8⟩ 4) (.leaf ⟨24,61⟩ ⟨0,0⟩ ⟨144,8⟩ 6))) .skip))
private theorem c_16 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (688128) (704512) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY3 t_15 t_16
private theorem c_17 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (688128) (688128) (32768) (32768) t_17 = true := combine_splitY3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨96,-2⟩ ⟨0,0⟩ ⟨95,-141⟩ 3) .skip) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨20,-2⟩ ⟨0,0⟩ ⟨19,-35⟩ 3) (.leaf ⟨17,55⟩ ⟨0,0⟩ ⟨120,24⟩ 3)) .skip) .skip)) (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 4)) .skip) .skip) .skip)))
private theorem c_18 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (753664) (688128) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (720896) (688128) (65536) (32768) t_19 = true := combine_splitX3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitX2 t_14 t_19
private theorem c_20 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (720896) (688128) (65536) (32768) t_20 = true := combine_splitX2 (by decide) c_14 c_19
private def t_21 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨52,-117⟩ 2) (.splitY3 (.leaf ⟨33,65⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨25,56⟩ ⟨0,0⟩ ⟨120,8⟩ 3)))) (.splitX2 .skip (.splitX3 (.leaf ⟨33,83⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY3 (.leaf ⟨16,27⟩ ⟨0,0⟩ ⟨62,-2⟩ 3) (.leaf ⟨29,57⟩ ⟨0,0⟩ ⟨144,0⟩ 4)))))
private theorem c_21 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (688128) (671744) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨21,29⟩ ⟨0,0⟩ ⟨64,-12⟩ 3) (.leaf ⟨32,55⟩ ⟨0,0⟩ ⟨128,-4⟩ 4)) (.splitY3 (.leaf ⟨26,59⟩ ⟨0,0⟩ ⟨144,0⟩ 4) (.splitY2 (.leaf ⟨23,46⟩ ⟨0,0⟩ ⟨124,-2⟩ 4) (.leaf ⟨19,22⟩ ⟨1,0⟩ ⟨200,8⟩ 7)))))
private theorem c_22 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (688128) (704512) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨17,27⟩ ⟨0,0⟩ ⟨64,-10⟩ 4) (.leaf ⟨2,7⟩ ⟨0,0⟩ ⟨16,4⟩ 6)) (.splitY3 (.splitY2 (.leaf ⟨19,25⟩ ⟨1,0⟩ ⟨204,8⟩ 5) (.leaf ⟨13,22⟩ ⟨1,0⟩ ⟨180,32⟩ 6)) (.leafQ3 5))))
private theorem c_23 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (688128) (704512) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (688128) (704512) (32768) (16384) t_24 = true := combine_splitY2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitY3 t_21 t_24
private theorem c_25 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (688128) (688128) (32768) (32768) t_25 = true := combine_splitY3 (by decide) c_21 c_24
private def t_26 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨23,54⟩ ⟨0,0⟩ ⟨128,22⟩ 3) (.leafQ3 4)) (.leafQ3 3))) (.splitX2 .skip (.splitX3 (.leafQ3 7) (.leafQ3 2))))
private theorem c_26 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (753664) (671744) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.leaf ⟨18,27⟩ ⟨1,0⟩ ⟨218,32⟩ 5))) (.splitX2 .skip (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_27 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (753664) (704512) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitY3 t_26 t_27
private theorem c_28 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (753664) (688128) (32768) (32768) t_28 = true := combine_splitY3 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitX3 t_25 t_28
private theorem c_29 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (720896) (688128) (65536) (32768) t_29 = true := combine_splitX3 (by decide) c_25 c_28
private def t_30 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨27,-58⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨61,-112⟩ 3)) (.splitX3 (.leaf ⟨37,81⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨63,-111⟩ 3)))
private theorem c_30 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (688128) (671744) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨35,83⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY3 (.leaf ⟨33,54⟩ ⟨0,0⟩ ⟨128,-4⟩ 3) (.leaf ⟨10,19⟩ ⟨0,0⟩ ⟨48,0⟩ 4))) (.splitX3 (.leaf ⟨37,83⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY3 (.leaf ⟨80,-4⟩ ⟨0,0⟩ ⟨80,-143⟩ 3) (.leaf ⟨29,57⟩ ⟨0,0⟩ ⟨144,4⟩ 3))))
private theorem c_31 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (688128) (671744) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (688128) (671744) (32768) (16384) t_32 = true := combine_splitY2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨18,59⟩ ⟨0,0⟩ ⟨128,0⟩ 8) (.leaf ⟨33,55⟩ ⟨0,0⟩ ⟨128,-12⟩ 4)) (.splitY3 (.leaf ⟨27,59⟩ ⟨0,0⟩ ⟨144,0⟩ 4) (.splitY2 (.leaf ⟨24,45⟩ ⟨0,0⟩ ⟨124,-4⟩ 5) (.leafQ3 8)))) (.splitX3 (.splitY3 (.leaf ⟨36,59⟩ ⟨0,0⟩ ⟨128,-8⟩ 4) (.leaf ⟨80,-6⟩ ⟨0,0⟩ ⟨67,-148⟩ 5)) .skip))
private theorem c_33 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (688128) (704512) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨35,54⟩ ⟨0,0⟩ ⟨128,-24⟩ 4) (.leaf ⟨15,56⟩ ⟨0,0⟩ ⟨128,28⟩ 5)) (.splitY3 (.splitY2 (.leaf ⟨29,44⟩ ⟨0,0⟩ ⟨128,-12⟩ 4) (.leaf ⟨14,32⟩ ⟨1,0⟩ ⟨218,58⟩ 5)) (.leaf ⟨19,25⟩ ⟨1,0⟩ ⟨218,28⟩ 4)))
private theorem c_34 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (688128) (704512) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨4,15⟩ ⟨0,0⟩ ⟨32,7⟩ 4) (.leaf ⟨17,37⟩ ⟨1,0⟩ ⟨218,58⟩ 5)) (.splitY3 (.leaf ⟨18,36⟩ ⟨1,0⟩ ⟨218,72⟩ 6) (.leaf ⟨18,31⟩ ⟨1,0⟩ ⟨218,58⟩ 3)))
private theorem c_35 : checkTwoVarTree true (-819200) (491520) (32768) (32768) (688128) (704512) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX2 t_34 t_35
private theorem c_36 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (688128) (704512) (32768) (16384) t_36 = true := combine_splitX2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .splitY2 t_33 t_36
private theorem c_37 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (688128) (704512) (32768) (16384) t_37 = true := combine_splitY2 (by decide) c_33 c_36
private def t_38 : TwoVarTree := .splitY3 t_32 t_37
private theorem c_38 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (688128) (688128) (32768) (32768) t_38 = true := combine_splitY3 (by decide) c_32 c_37
private def t_39 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨20,31⟩ ⟨0,0⟩ ⟨82,0⟩ 3) (.leafQ3 4)) (.leafQ3 3)) .skip) (.splitX2 (.splitX3 (.leafQ3 6) (.leafQ3 2)) (.splitX3 (.leafQ3 6) (.leafQ3 2))))
private theorem c_39 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (753664) (671744) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 2)) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) .skip)))
private theorem c_40 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (753664) (704512) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY3 t_39 t_40
private theorem c_41 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (753664) (688128) (32768) (32768) t_41 = true := combine_splitY3 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .splitX3 t_38 t_41
private theorem c_42 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (720896) (688128) (65536) (32768) t_42 = true := combine_splitX3 (by decide) c_38 c_41
private def t_43 : TwoVarTree := .splitX2 t_29 t_42
private theorem c_43 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (720896) (688128) (65536) (32768) t_43 = true := combine_splitX2 (by decide) c_29 c_42
private def t_44 : TwoVarTree := .splitY2 t_20 t_43
private theorem c_44 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (720896) (688128) (65536) (32768) t_44 = true := combine_splitY2 (by decide) c_20 c_43
private def t_45 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨48,1⟩ ⟨0,0⟩ ⟨38,-76⟩ 5) (.splitY2 (.leaf ⟨7,19⟩ ⟨0,0⟩ ⟨38,0⟩ 5) (.leaf ⟨27,58⟩ ⟨0,0⟩ ⟨128,-6⟩ 5))) (.splitY3 (.leaf ⟨9,14⟩ ⟨0,0⟩ ⟨32,0⟩ 5) (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨17,21⟩ ⟨1,0⟩ ⟨140,-4⟩ 3) (.leaf ⟨23,25⟩ ⟨1,0⟩ ⟨180,-24⟩ 3))) (.splitX2 .skip (.leaf ⟨24,19⟩ ⟨1,0⟩ ⟨188,-40⟩ 5)))))
private theorem c_45 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (688128) (737280) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨21,71⟩ ⟨0,0⟩ ⟨128,16⟩ 5) (.splitY2 (.leaf ⟨20,57⟩ ⟨0,0⟩ ⟨114,2⟩ 5) (.leaf ⟨13,29⟩ ⟨0,0⟩ ⟨64,0⟩ 8))) (.splitY3 (.leaf ⟨19,63⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨20,23⟩ ⟨1,0⟩ ⟨152,0⟩ 3) (.leaf ⟨20,28⟩ ⟨1,0⟩ ⟨176,-2⟩ 3)) .skip) (.splitX2 (.splitX3 (.leaf ⟨19,28⟩ ⟨1,0⟩ ⟨180,-2⟩ 3) (.leaf ⟨20,26⟩ ⟨1,0⟩ ⟨190,0⟩ 3)) .skip))))
private theorem c_46 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (688128) (737280) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX2 t_45 t_46
private theorem c_47 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (688128) (737280) (32768) (16384) t_47 = true := combine_splitX2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨7,14⟩ ⟨0,0⟩ ⟨30,-4⟩ 5) (.leaf ⟨25,59⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitY3 (.splitY2 (.leaf ⟨21,26⟩ ⟨1,0⟩ ⟨180,-30⟩ 6) (.splitX2 .skip (.leaf ⟨15,21⟩ ⟨1,0⟩ ⟨162,2⟩ 5))) (.splitY2 (.splitX2 .skip (.leaf ⟨15,21⟩ ⟨1,0⟩ ⟨162,0⟩ 7)) (.leafQ3 5))))
private theorem c_48 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (688128) (737280) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨33,56⟩ ⟨0,0⟩ ⟨128,-8⟩ 6) (.leaf ⟨26,59⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitY3 (.splitY2 (.leaf ⟨11,21⟩ ⟨0,0⟩ ⟨54,-4⟩ 5) (.splitX2 (.leaf ⟨13,26⟩ ⟨1,0⟩ ⟨168,16⟩ 6) (.leaf ⟨19,27⟩ ⟨1,0⟩ ⟨194,16⟩ 6))) (.splitY2 (.splitX2 (.leaf ⟨22,23⟩ ⟨1,0⟩ ⟨204,-16⟩ 4) (.leaf ⟨21,27⟩ ⟨1,0⟩ ⟨208,4⟩ 6)) (.leafQ3 5))))
private theorem c_49 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (688128) (737280) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX2 t_48 t_49
private theorem c_50 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (688128) (737280) (32768) (16384) t_50 = true := combine_splitX2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitY2 t_47 t_50
private theorem c_51 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (688128) (737280) (32768) (16384) t_51 = true := combine_splitY2 (by decide) c_47 c_50
private def t_52 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨11,30⟩ ⟨0,0⟩ ⟨64,0⟩ 8) (.leaf ⟨11,30⟩ ⟨0,0⟩ ⟨64,0⟩ 5)) (.splitY2 (.splitX2 .skip (.leaf ⟨10,31⟩ ⟨0,0⟩ ⟨64,0⟩ 4)) (.splitX2 .skip (.splitX3 (.leaf ⟨9,11⟩ ⟨1,0⟩ ⟨164,0⟩ 3) (.leaf ⟨9,13⟩ ⟨1,0⟩ ⟨182,0⟩ 3))))) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨19,37⟩ ⟨0,0⟩ ⟨108,-10⟩ 4)) (.leaf ⟨18,45⟩ ⟨0,0⟩ ⟨136,2⟩ 6)) (.leaf ⟨17,40⟩ ⟨0,0⟩ ⟨142,0⟩ 4)))
private theorem c_52 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (688128) (770048) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨15,60⟩ ⟨0,0⟩ ⟨128,20⟩ 8) .skip) (.leaf ⟨6,15⟩ ⟨0,0⟩ ⟨32,0⟩ 5)) (.splitY2 (.leaf ⟨21,62⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitX2 (.splitX3 (.leaf ⟨13,22⟩ ⟨1,0⟩ ⟨176,16⟩ 3) (.leaf ⟨8,19⟩ ⟨1,0⟩ ⟨186,16⟩ 3)) .skip))) (.splitY3 (.splitY2 (.leaf ⟨19,37⟩ ⟨0,0⟩ ⟨110,-6⟩ 7) (.splitX2 (.leafQ3 4) .skip)) (.leaf ⟨9,20⟩ ⟨0,0⟩ ⟨72,0⟩ 4)))
private theorem c_53 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (688128) (770048) (32768) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitX2 t_52 t_53
private theorem c_54 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (688128) (770048) (32768) (16384) t_54 = true := combine_splitX2 (by decide) c_52 c_53
private def t_55 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨22,61⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨8,15⟩ ⟨1,0⟩ ⟨160,16⟩ 3) (.leaf ⟨11,19⟩ ⟨1,0⟩ ⟨182,16⟩ 3))) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4)))) (.splitY3 (.splitY2 (.leaf ⟨13,23⟩ ⟨1,0⟩ ⟨194,0⟩ 5) (.leaf ⟨9,13⟩ ⟨1,0⟩ ⟨166,16⟩ 6)) (.leaf ⟨9,15⟩ ⟨1,0⟩ ⟨206,36⟩ 5)))
private theorem c_55 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (688128) (770048) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨24,61⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4)))
private theorem c_56 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (671744) (770048) (16384) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 5) (.leaf ⟨9,23⟩ ⟨1,0⟩ ⟨194,40⟩ 6)) (.leaf ⟨9,19⟩ ⟨1,0⟩ ⟨218,64⟩ 7))
private theorem c_57 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (704512) (770048) (16384) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX3 t_56 t_57
private theorem c_58 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (688128) (770048) (32768) (16384) t_58 = true := combine_splitX3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitX2 t_55 t_58
private theorem c_59 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (688128) (770048) (32768) (16384) t_59 = true := combine_splitX2 (by decide) c_55 c_58
private def t_60 : TwoVarTree := .splitY2 t_54 t_59
private theorem c_60 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (688128) (770048) (32768) (16384) t_60 = true := combine_splitY2 (by decide) c_54 c_59
private def t_61 : TwoVarTree := .splitY3 t_51 t_60
private theorem c_61 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (688128) (753664) (32768) (32768) t_61 = true := combine_splitY3 (by decide) c_51 c_60
private def t_62 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨8,19⟩ ⟨0,0⟩ ⟨56,0⟩ 5) (.leaf ⟨8,37⟩ ⟨0,0⟩ ⟨114,18⟩ 3)) (.leaf ⟨16,21⟩ ⟨0,0⟩ ⟨118,0⟩ 3)) (.splitX3 (.splitY3 (.leaf ⟨17,38⟩ ⟨0,0⟩ ⟨112,-4⟩ 5) (.leaf ⟨7,10⟩ ⟨0,0⟩ ⟨36,-8⟩ 3)) .skip))
private theorem c_62 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (753664) (737280) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 7) (.leaf ⟨10,19⟩ ⟨1,0⟩ ⟨218,68⟩ 4)) (.splitX3 (.splitY3 (.leafQ3 4) (.leaf ⟨12,25⟩ ⟨1,0⟩ ⟨210,54⟩ 5)) (.leaf ⟨19,25⟩ ⟨1,0⟩ ⟨218,30⟩ 2)))
private theorem c_63 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (753664) (737280) (32768) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitY2 t_62 t_63
private theorem c_64 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (753664) (737280) (32768) (16384) t_64 = true := combine_splitY2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨13,22⟩ ⟨0,0⟩ ⟨108,0⟩ 4) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨13,23⟩ ⟨0,0⟩ ⟨128,0⟩ 4) .skip) (.splitX3 (.leaf ⟨13,23⟩ ⟨0,0⟩ ⟨126,0⟩ 4) .skip)))
private theorem c_65 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (753664) (770048) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitY3 t_64 t_65
private theorem c_66 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (753664) (753664) (32768) (32768) t_66 = true := combine_splitY3 (by decide) c_64 c_65
private def t_67 : TwoVarTree := .splitX3 t_61 t_66
private theorem c_67 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (720896) (753664) (65536) (32768) t_67 = true := combine_splitX3 (by decide) c_61 c_66
private def t_68 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨22,71⟩ ⟨0,0⟩ ⟨128,16⟩ 5) .skip) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨15,32⟩ ⟨0,0⟩ ⟨68,4⟩ 5) (.leaf ⟨30,57⟩ ⟨0,0⟩ ⟨128,-12⟩ 4)) (.leaf ⟨27,59⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨17,34⟩ ⟨1,0⟩ ⟨202,36⟩ 8) .skip)) .skip)) .skip)) .skip) .skip)
private theorem c_68 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (720896) (753664) (65536) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitX2 t_67 t_68
private theorem c_69 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (720896) (753664) (65536) (32768) t_69 = true := combine_splitX2 (by decide) c_67 c_68
private def t_70 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨15,57⟩ ⟨0,0⟩ ⟨128,22⟩ 7) (.leaf ⟨13,30⟩ ⟨0,0⟩ ⟨64,0⟩ 3)) (.splitY3 (.splitY2 (.leafQ3 6) (.leafQ3 3)) (.leafQ3 5))))
private theorem c_70 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (688128) (737280) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5) (.leaf ⟨16,18⟩ ⟨1,0⟩ ⟨218,-10⟩ 5)) (.splitY3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_71 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (688128) (737280) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitY2 t_70 t_71
private theorem c_72 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (688128) (737280) (32768) (16384) t_72 = true := combine_splitY2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4)) (.leafQ3 6))) (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3) (.leaf ⟨7,13⟩ ⟨1,0⟩ ⟨216,34⟩ 6)) (.leaf ⟨9,15⟩ ⟨1,0⟩ ⟨218,50⟩ 8))))
private theorem c_73 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (688128) (770048) (32768) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitY3 t_72 t_73
private theorem c_74 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (688128) (753664) (32768) (32768) t_74 = true := combine_splitY3 (by decide) c_72 c_73
private def t_75 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 3) (.leaf ⟨10,23⟩ ⟨1,0⟩ ⟨218,90⟩ 3))) (.splitX2 .skip (.splitX3 (.leafQ3 3) (.leaf ⟨4,5⟩ ⟨0,0⟩ ⟨48,0⟩ 3)))) (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨13,23⟩ ⟨0,0⟩ ⟨144,-8⟩ 3) .skip)) (.splitX2 .skip (.leafQ3 4))))
private theorem c_75 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (753664) (753664) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX3 t_74 t_75
private theorem c_76 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (720896) (753664) (65536) (32768) t_76 = true := combine_splitX3 (by decide) c_74 c_75
private def t_77 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨30,57⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY2 (.leaf ⟨13,59⟩ ⟨0,0⟩ ⟨140,24⟩ 8) (.leaf ⟨16,28⟩ ⟨1,0⟩ ⟨218,30⟩ 4))) (.splitY3 (.splitY2 (.leaf ⟨22,29⟩ ⟨1,0⟩ ⟨218,24⟩ 4) (.leaf ⟨18,29⟩ ⟨1,0⟩ ⟨218,32⟩ 4)) (.leaf ⟨18,29⟩ ⟨1,0⟩ ⟨218,22⟩ 4))) .skip)
private theorem c_77 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (688128) (737280) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨18,28⟩ ⟨1,0⟩ ⟨218,14⟩ 4) (.leaf ⟨14,26⟩ ⟨1,0⟩ ⟨218,24⟩ 4)) (.splitY3 (.leaf ⟨18,24⟩ ⟨1,0⟩ ⟨218,16⟩ 3) (.leafQ3 3))) (.splitX3 (.splitY3 (.leaf ⟨19,31⟩ ⟨1,0⟩ ⟨218,36⟩ 3) (.leaf ⟨17,28⟩ ⟨1,0⟩ ⟨218,36⟩ 3)) (.splitY3 (.leafQ3 3) .skip)))
private theorem c_78 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (688128) (737280) (32768) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitY2 t_77 t_78
private theorem c_79 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (688128) (737280) (32768) (16384) t_79 = true := combine_splitY2 (by decide) c_77 c_78
private def t_80 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨15,26⟩ ⟨1,0⟩ ⟨218,30⟩ 6) (.leaf ⟨17,24⟩ ⟨1,0⟩ ⟨218,8⟩ 3)) (.leaf ⟨18,26⟩ ⟨1,0⟩ ⟨218,12⟩ 3)) .skip) (.splitX2 (.splitX3 (.splitY3 (.leafQ3 6) (.leaf ⟨7,18⟩ ⟨1,0⟩ ⟨218,74⟩ 6)) (.leaf ⟨11,22⟩ ⟨1,0⟩ ⟨218,40⟩ 3)) (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 3)) .skip) .skip)))
private theorem c_80 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (688128) (770048) (32768) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitY3 t_79 t_80
private theorem c_81 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (688128) (753664) (32768) (32768) t_81 = true := combine_splitY3 (by decide) c_79 c_80
private def t_82 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨19,29⟩ ⟨1,0⟩ ⟨218,30⟩ 4) .skip) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leaf ⟨4,5⟩ ⟨0,0⟩ ⟨46,-2⟩ 3)) .skip)) (.splitY2 .skip (.splitX2 (.leafQ3 4) .skip)))
private theorem c_82 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (753664) (753664) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitX3 t_81 t_82
private theorem c_83 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (720896) (753664) (65536) (32768) t_83 = true := combine_splitX3 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitX2 t_76 t_83
private theorem c_84 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (720896) (753664) (65536) (32768) t_84 = true := combine_splitX2 (by decide) c_76 c_83
private def t_85 : TwoVarTree := .splitY2 t_69 t_84
private theorem c_85 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (720896) (753664) (65536) (32768) t_85 = true := combine_splitY2 (by decide) c_69 c_84
private def t_86 : TwoVarTree := .splitY3 t_44 t_85
private theorem c_86 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (720896) (720896) (65536) (65536) t_86 = true := combine_splitY3 (by decide) c_44 c_85

def s3_tree_40 : TwoVarTree := t_86
theorem s3_cert_40 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (720896) (720896) (65536) (65536) s3_tree_40 = true := c_86

end DualSmale
