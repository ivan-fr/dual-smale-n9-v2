import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨75,117⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨87,126⟩ ⟨128,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨64,111⟩ ⟨128,4⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨128,-6⟩ ⟨71,-111⟩ ⟨0,0⟩ 1)) (.splitX2 (.leafQ3 4) (.leaf ⟨57,94⟩ ⟨128,8⟩ ⟨0,0⟩ 1))))
private theorem c_0 : checkTwoVarTree true (557056) (819200) (32768) (32768) (802816) (540672) (16384) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.leaf ⟨77,49⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY2 (.leaf ⟨36,25⟩ ⟨0,0⟩ ⟨54,0⟩ 4) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_1 : checkTwoVarTree true (557056) (819200) (32768) (32768) (835584) (540672) (16384) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX3 t_0 t_1
private theorem c_2 : checkTwoVarTree true (557056) (819200) (32768) (32768) (819200) (540672) (32768) (16384) t_2 = true := combine_splitX3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY3 (.leaf ⟨148,-16⟩ ⟨62,-99⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨134,-16⟩ ⟨59,-102⟩ ⟨0,0⟩ 2) (.leaf ⟨65,87⟩ ⟨112,0⟩ ⟨0,0⟩ 1)))
private theorem c_3 : checkTwoVarTree true (622592) (819200) (32768) (32768) (802816) (540672) (16384) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨77,128⟩ ⟨128,12⟩ ⟨0,0⟩ 2) (.leaf ⟨72,-12⟩ ⟨26,-49⟩ ⟨0,0⟩ 2)) (.leaf ⟨77,103⟩ ⟨120,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨148,-8⟩ ⟨77,-113⟩ ⟨0,0⟩ 2)) (.splitX2 (.leafQ3 6) (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))
private theorem c_4 : checkTwoVarTree true (622592) (819200) (32768) (32768) (835584) (540672) (16384) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (622592) (819200) (32768) (32768) (819200) (540672) (32768) (16384) t_5 = true := combine_splitX3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX2 t_2 t_5
private theorem c_6 : checkTwoVarTree true (589824) (819200) (65536) (32768) (819200) (540672) (32768) (16384) t_6 = true := combine_splitX2 (by decide) c_2 c_5
private def t_7 : TwoVarTree := (.splitY2 (.leaf ⟨50,87⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨15,26⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨7,10⟩ ⟨176,0⟩ ⟨0,0⟩ 4)))
private theorem c_7 : checkTwoVarTree true (557056) (884736) (32768) (32768) (802816) (540672) (16384) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨54,85⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leafQ3 3) (.leaf ⟨32,49⟩ ⟨200,0⟩ ⟨0,0⟩ 4))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 4))))
private theorem c_8 : checkTwoVarTree true (557056) (884736) (32768) (32768) (835584) (540672) (16384) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX3 t_7 t_8
private theorem c_9 : checkTwoVarTree true (557056) (884736) (32768) (32768) (819200) (540672) (32768) (16384) t_9 = true := combine_splitX3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨9,13⟩ ⟨144,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨9,13⟩ ⟨144,0⟩ ⟨0,0⟩ 4) (.leaf ⟨9,13⟩ ⟨144,0⟩ ⟨0,0⟩ 4))) .skip) .skip)
private theorem c_10 : checkTwoVarTree true (622592) (884736) (32768) (32768) (819200) (540672) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (589824) (884736) (65536) (32768) (819200) (540672) (32768) (16384) t_11 = true := combine_splitX2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitY2 t_6 t_11
private theorem c_12 : checkTwoVarTree true (589824) (851968) (65536) (65536) (819200) (540672) (32768) (16384) t_12 = true := combine_splitY2 (by decide) c_6 c_11
private def t_13 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨37,30⟩ ⟨0,0⟩ ⟨64,4⟩ 2) (.splitX2 (.leafQ3 3) (.leaf ⟨65,69⟩ ⟨128,-16⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.leaf ⟨11,8⟩ ⟨0,0⟩ ⟨32,0⟩ 4)))
private theorem c_13 : checkTwoVarTree true (557056) (819200) (32768) (32768) (802816) (573440) (16384) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 5) (.leaf ⟨46,31⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitY2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_14 : checkTwoVarTree true (557056) (819200) (32768) (32768) (835584) (573440) (16384) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (557056) (819200) (32768) (32768) (819200) (573440) (32768) (16384) t_15 = true := combine_splitX3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨60,83⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.leaf ⟨136,-16⟩ ⟨73,-115⟩ ⟨0,0⟩ 1)) (.leaf ⟨65,87⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨56,83⟩ ⟨128,8⟩ ⟨0,0⟩ 2) (.leaf ⟨59,77⟩ ⟨112,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨37,51⟩ ⟨92,0⟩ ⟨0,0⟩ 1) (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))
private theorem c_16 : checkTwoVarTree true (622592) (819200) (32768) (32768) (802816) (573440) (16384) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨19,13⟩ ⟨0,0⟩ ⟨32,0⟩ 4) (.splitX2 (.leafQ3 3) (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_17 : checkTwoVarTree true (622592) (819200) (32768) (32768) (835584) (573440) (16384) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX3 t_16 t_17
private theorem c_18 : checkTwoVarTree true (622592) (819200) (32768) (32768) (819200) (573440) (32768) (16384) t_18 = true := combine_splitX3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitX2 t_15 t_18
private theorem c_19 : checkTwoVarTree true (589824) (819200) (65536) (32768) (819200) (573440) (32768) (16384) t_19 = true := combine_splitX2 (by decide) c_15 c_18
private def t_20 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨35,71⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX2 (.leafQ3 6) (.leaf ⟨8,13⟩ ⟨176,0⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 4)) (.splitX2 (.leafQ3 3) (.leaf ⟨8,13⟩ ⟨176,0⟩ ⟨0,0⟩ 3))))
private theorem c_20 : checkTwoVarTree true (557056) (884736) (32768) (32768) (802816) (573440) (16384) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_21 : checkTwoVarTree true (557056) (884736) (32768) (32768) (835584) (573440) (16384) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (557056) (884736) (32768) (32768) (819200) (573440) (32768) (16384) t_22 = true := combine_splitX3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨9,13⟩ ⟨144,0⟩ ⟨0,0⟩ 2) .skip) .skip) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) .skip) .skip) (.splitY2 (.splitX2 (.leafQ3 3) .skip) .skip)))
private theorem c_23 : checkTwoVarTree true (622592) (884736) (32768) (32768) (819200) (573440) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (589824) (884736) (65536) (32768) (819200) (573440) (32768) (16384) t_24 = true := combine_splitX2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitY2 t_19 t_24
private theorem c_25 : checkTwoVarTree true (589824) (851968) (65536) (65536) (819200) (573440) (32768) (16384) t_25 = true := combine_splitY2 (by decide) c_19 c_24
private def t_26 : TwoVarTree := .splitY3 t_12 t_25
private theorem c_26 : checkTwoVarTree true (589824) (851968) (65536) (65536) (819200) (557056) (32768) (32768) t_26 = true := combine_splitY3 (by decide) c_12 c_25
private def t_27 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.splitY2 (.leafQ3 2) (.leafQ3 3))) (.splitY3 (.leafQ3 3) .skip))
private theorem c_27 : checkTwoVarTree true (557056) (819200) (32768) (32768) (884736) (540672) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 4))) (.splitY2 (.leaf ⟨79,50⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_28 : checkTwoVarTree true (622592) (819200) (32768) (32768) (868352) (540672) (16384) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY3 (.leaf ⟨82,49⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨13,8⟩ ⟨0,0⟩ ⟨128,0⟩ 4))
private theorem c_29 : checkTwoVarTree true (622592) (819200) (32768) (32768) (901120) (540672) (16384) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX3 t_28 t_29
private theorem c_30 : checkTwoVarTree true (622592) (819200) (32768) (32768) (884736) (540672) (32768) (16384) t_30 = true := combine_splitX3 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitX2 t_27 t_30
private theorem c_31 : checkTwoVarTree true (589824) (819200) (65536) (32768) (884736) (540672) (32768) (16384) t_31 = true := combine_splitX2 (by decide) c_27 c_30
private def t_32 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 3) (.leafQ3 4))) (.splitY3 (.leafQ3 5) (.leafQ3 3)))
private theorem c_32 : checkTwoVarTree true (557056) (884736) (32768) (32768) (884736) (540672) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) .skip) (.splitY2 (.splitX2 (.leafQ3 2) .skip) .skip)) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) .skip) .skip) (.splitY2 (.leafQ3 3) .skip)))
private theorem c_33 : checkTwoVarTree true (622592) (884736) (32768) (32768) (884736) (540672) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (589824) (884736) (65536) (32768) (884736) (540672) (32768) (16384) t_34 = true := combine_splitX2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitY2 t_31 t_34
private theorem c_35 : checkTwoVarTree true (589824) (851968) (65536) (65536) (884736) (540672) (32768) (16384) t_35 = true := combine_splitY2 (by decide) c_31 c_34
private def t_36 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) .skip) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 7) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 3) (.leafQ3 4))) (.leaf ⟨13,8⟩ ⟨0,0⟩ ⟨176,0⟩ 4)))
private theorem c_36 : checkTwoVarTree true (589824) (819200) (65536) (32768) (884736) (573440) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 5)) (.leaf ⟨13,8⟩ ⟨0,0⟩ ⟨176,0⟩ 3)) (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) .skip) .skip) (.splitY2 (.splitX2 (.leafQ3 2) .skip) .skip)) (.splitY3 (.splitY2 (.leafQ3 3) .skip) .skip)))
private theorem c_37 : checkTwoVarTree true (589824) (884736) (65536) (32768) (884736) (573440) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (589824) (851968) (65536) (65536) (884736) (573440) (32768) (16384) t_38 = true := combine_splitY2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitY3 t_35 t_38
private theorem c_39 : checkTwoVarTree true (589824) (851968) (65536) (65536) (884736) (557056) (32768) (32768) t_39 = true := combine_splitY3 (by decide) c_35 c_38
private def t_40 : TwoVarTree := .splitX3 t_26 t_39
private theorem c_40 : checkTwoVarTree true (589824) (851968) (65536) (65536) (851968) (557056) (65536) (32768) t_40 = true := combine_splitX3 (by decide) c_26 c_39
private def t_41 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨5,6⟩ ⟨96,0⟩ ⟨0,0⟩ 4) (.splitY3 (.splitX2 (.leaf ⟨41,49⟩ ⟨48,0⟩ ⟨0,0⟩ 1) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨41,49⟩ ⟨64,0⟩ ⟨0,0⟩ 1) (.leaf ⟨5,6⟩ ⟨112,0⟩ ⟨0,0⟩ 1)))) .skip)
private theorem c_41 : checkTwoVarTree true (688128) (819200) (32768) (32768) (819200) (540672) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.leaf ⟨5,6⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨70,83⟩ ⟨128,0⟩ ⟨0,0⟩ 1) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨70,83⟩ ⟨128,0⟩ ⟨0,0⟩ 1) (.leaf ⟨5,6⟩ ⟨112,0⟩ ⟨0,0⟩ 2)) .skip) (.splitY2 (.splitX2 (.leaf ⟨61,73⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨5,6⟩ ⟨112,0⟩ ⟨0,0⟩ 2)) .skip)))
private theorem c_42 : checkTwoVarTree true (688128) (819200) (32768) (32768) (819200) (573440) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitY3 t_41 t_42
private theorem c_43 : checkTwoVarTree true (688128) (819200) (32768) (32768) (819200) (557056) (32768) (32768) t_43 = true := combine_splitY3 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .skip
private theorem c_44 : checkTwoVarTree true (753664) (819200) (32768) (32768) (819200) (557056) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitX2 t_43 t_44
private theorem c_45 : checkTwoVarTree true (720896) (819200) (65536) (32768) (819200) (557056) (32768) (32768) t_45 = true := combine_splitX2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨41,49⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.leaf ⟨5,6⟩ ⟨112,0⟩ ⟨0,0⟩ 2)) .skip) (.splitY2 (.splitX2 (.leafQ3 4) (.leaf ⟨5,6⟩ ⟨112,0⟩ ⟨0,0⟩ 3)) .skip)) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) .skip) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) .skip))) .skip)
private theorem c_46 : checkTwoVarTree true (720896) (819200) (65536) (32768) (884736) (540672) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨5,6⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) .skip) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) .skip)) (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨15,-5⟩ ⟨128,0⟩ 3) .skip) .skip)) .skip)
private theorem c_47 : checkTwoVarTree true (720896) (819200) (65536) (32768) (884736) (573440) (32768) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY3 t_46 t_47
private theorem c_48 : checkTwoVarTree true (720896) (819200) (65536) (32768) (884736) (557056) (32768) (32768) t_48 = true := combine_splitY3 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitX3 t_45 t_48
private theorem c_49 : checkTwoVarTree true (720896) (819200) (65536) (32768) (851968) (557056) (65536) (32768) t_49 = true := combine_splitX3 (by decide) c_45 c_48
private def t_50 : TwoVarTree := .skip
private theorem c_50 : checkTwoVarTree true (720896) (884736) (65536) (32768) (851968) (557056) (65536) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (720896) (851968) (65536) (65536) (851968) (557056) (65536) (32768) t_51 = true := combine_splitY2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitX2 t_40 t_51
private theorem c_52 : checkTwoVarTree true (655360) (851968) (131072) (65536) (851968) (557056) (65536) (32768) t_52 = true := combine_splitX2 (by decide) c_40 c_51
private def t_53 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨44,33⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨44,33⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitY2 (.leafQ3 3) (.leafQ3 5))) (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_53 : checkTwoVarTree true (557056) (819200) (32768) (32768) (819200) (606208) (32768) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨39,49⟩ ⟨88,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leafQ3 4) (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 7))))
private theorem c_54 : checkTwoVarTree true (622592) (819200) (32768) (32768) (802816) (606208) (16384) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_55 : checkTwoVarTree true (622592) (819200) (32768) (32768) (835584) (606208) (16384) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitX3 t_54 t_55
private theorem c_56 : checkTwoVarTree true (622592) (819200) (32768) (32768) (819200) (606208) (32768) (16384) t_56 = true := combine_splitX3 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .splitX2 t_53 t_56
private theorem c_57 : checkTwoVarTree true (589824) (819200) (65536) (32768) (819200) (606208) (32768) (16384) t_57 = true := combine_splitX2 (by decide) c_53 c_56
private def t_58 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_58 : checkTwoVarTree true (557056) (884736) (32768) (32768) (802816) (606208) (16384) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.splitY2 (.leafQ3 2) (.leafQ3 3)))
private theorem c_59 : checkTwoVarTree true (557056) (884736) (32768) (32768) (835584) (606208) (16384) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (557056) (884736) (32768) (32768) (819200) (606208) (32768) (16384) t_60 = true := combine_splitX3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨9,13⟩ ⟨144,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leafQ3 3) .skip)) .skip) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) .skip) .skip) (.splitY2 (.splitX2 (.leafQ3 2) .skip) .skip)))
private theorem c_61 : checkTwoVarTree true (622592) (884736) (32768) (32768) (819200) (606208) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX2 t_60 t_61
private theorem c_62 : checkTwoVarTree true (589824) (884736) (65536) (32768) (819200) (606208) (32768) (16384) t_62 = true := combine_splitX2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .splitY2 t_57 t_62
private theorem c_63 : checkTwoVarTree true (589824) (851968) (65536) (65536) (819200) (606208) (32768) (16384) t_63 = true := combine_splitY2 (by decide) c_57 c_62
private def t_64 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4)) (.splitY3 (.leafQ3 3) .skip))
private theorem c_64 : checkTwoVarTree true (557056) (819200) (32768) (32768) (819200) (638976) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.leafQ3 5) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_65 : checkTwoVarTree true (622592) (819200) (32768) (32768) (802816) (638976) (16384) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 6))
private theorem c_66 : checkTwoVarTree true (622592) (819200) (32768) (32768) (835584) (638976) (16384) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitX3 t_65 t_66
private theorem c_67 : checkTwoVarTree true (622592) (819200) (32768) (32768) (819200) (638976) (32768) (16384) t_67 = true := combine_splitX3 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitX2 t_64 t_67
private theorem c_68 : checkTwoVarTree true (589824) (819200) (65536) (32768) (819200) (638976) (32768) (16384) t_68 = true := combine_splitX2 (by decide) c_64 c_67
private def t_69 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 3) (.leafQ3 3))) (.splitY3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_69 : checkTwoVarTree true (557056) (884736) (32768) (32768) (819200) (638976) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) .skip) .skip) (.splitY2 (.splitX2 (.leafQ3 2) .skip) .skip)) (.splitY3 (.splitY2 (.leafQ3 4) .skip) (.splitY2 (.leafQ3 3) .skip)))
private theorem c_70 : checkTwoVarTree true (622592) (884736) (32768) (32768) (819200) (638976) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitX2 t_69 t_70
private theorem c_71 : checkTwoVarTree true (589824) (884736) (65536) (32768) (819200) (638976) (32768) (16384) t_71 = true := combine_splitX2 (by decide) c_69 c_70
private def t_72 : TwoVarTree := .splitY2 t_68 t_71
private theorem c_72 : checkTwoVarTree true (589824) (851968) (65536) (65536) (819200) (638976) (32768) (16384) t_72 = true := combine_splitY2 (by decide) c_68 c_71
private def t_73 : TwoVarTree := .splitY3 t_63 t_72
private theorem c_73 : checkTwoVarTree true (589824) (851968) (65536) (65536) (819200) (622592) (32768) (32768) t_73 = true := combine_splitY3 (by decide) c_63 c_72
private def t_74 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) .skip) .skip) (.splitX3 (.splitY3 (.leaf ⟨13,9⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.leafQ3 4)) .skip)) (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) .skip) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.splitY2 (.leafQ3 3) .skip)) .skip))) .skip)
private theorem c_74 : checkTwoVarTree true (589824) (851968) (65536) (65536) (884736) (622592) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX3 t_73 t_74
private theorem c_75 : checkTwoVarTree true (589824) (851968) (65536) (65536) (851968) (622592) (65536) (32768) t_75 = true := combine_splitX3 (by decide) c_73 c_74
private def t_76 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨62,73⟩ ⟨128,0⟩ ⟨0,0⟩ 1) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) .skip) (.splitY2 (.splitX2 (.leaf ⟨41,49⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨5,6⟩ ⟨112,0⟩ ⟨0,0⟩ 2)) .skip)) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨5,6⟩ ⟨112,0⟩ ⟨0,0⟩ 3)) .skip) (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 4)) .skip))) .skip)
private theorem c_76 : checkTwoVarTree true (720896) (819200) (65536) (32768) (819200) (606208) (32768) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) (.leaf ⟨5,6⟩ ⟨112,0⟩ ⟨0,0⟩ 2)) .skip) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨5,6⟩ ⟨112,0⟩ ⟨0,0⟩ 2)) .skip)) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) .skip) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) .skip))) .skip)
private theorem c_77 : checkTwoVarTree true (720896) (819200) (65536) (32768) (819200) (638976) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY3 t_76 t_77
private theorem c_78 : checkTwoVarTree true (720896) (819200) (65536) (32768) (819200) (622592) (32768) (32768) t_78 = true := combine_splitY3 (by decide) c_76 c_77
private def t_79 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) .skip) (.splitY2 (.leafQ3 5) .skip)) .skip) .skip) .skip)
private theorem c_79 : checkTwoVarTree true (720896) (819200) (65536) (32768) (884736) (622592) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitX3 t_78 t_79
private theorem c_80 : checkTwoVarTree true (720896) (819200) (65536) (32768) (851968) (622592) (65536) (32768) t_80 = true := combine_splitX3 (by decide) c_78 c_79
private def t_81 : TwoVarTree := .skip
private theorem c_81 : checkTwoVarTree true (720896) (884736) (65536) (32768) (851968) (622592) (65536) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitY2 t_80 t_81
private theorem c_82 : checkTwoVarTree true (720896) (851968) (65536) (65536) (851968) (622592) (65536) (32768) t_82 = true := combine_splitY2 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .splitX2 t_75 t_82
private theorem c_83 : checkTwoVarTree true (655360) (851968) (131072) (65536) (851968) (622592) (65536) (32768) t_83 = true := combine_splitX2 (by decide) c_75 c_82
private def t_84 : TwoVarTree := .splitY3 t_52 t_83
private theorem c_84 : checkTwoVarTree true (655360) (851968) (131072) (65536) (851968) (589824) (65536) (65536) t_84 = true := combine_splitY3 (by decide) c_52 c_83
private def t_85 : TwoVarTree := .skip
private theorem c_85 : checkTwoVarTree true (655360) (851968) (131072) (65536) (983040) (589824) (65536) (65536) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX3 t_84 t_85
private theorem c_86 : checkTwoVarTree true (655360) (851968) (131072) (65536) (917504) (589824) (131072) (65536) t_86 = true := combine_splitX3 (by decide) c_84 c_85
private def t_87 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) .skip) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.splitY2 (.leafQ3 2) (.leafQ3 3))) .skip))
private theorem c_87 : checkTwoVarTree true (589824) (819200) (65536) (32768) (819200) (671744) (32768) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 3)) .skip) (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) .skip) .skip) (.splitY2 (.leafQ3 3) .skip)) .skip))
private theorem c_88 : checkTwoVarTree true (589824) (884736) (65536) (32768) (819200) (671744) (32768) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitY2 t_87 t_88
private theorem c_89 : checkTwoVarTree true (589824) (851968) (65536) (65536) (819200) (671744) (32768) (16384) t_89 = true := combine_splitY2 (by decide) c_87 c_88
private def t_90 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 3) .skip) .skip)) (.splitX2 (.splitX3 (.leaf ⟨6,5⟩ ⟨0,0⟩ ⟨112,0⟩ 5) .skip) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) .skip) .skip) .skip)))
private theorem c_90 : checkTwoVarTree true (589824) (851968) (65536) (65536) (819200) (704512) (32768) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitY3 t_89 t_90
private theorem c_91 : checkTwoVarTree true (589824) (851968) (65536) (65536) (819200) (688128) (32768) (32768) t_91 = true := combine_splitY3 (by decide) c_89 c_90
private def t_92 : TwoVarTree := .skip
private theorem c_92 : checkTwoVarTree true (589824) (851968) (65536) (65536) (884736) (688128) (32768) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitX3 t_91 t_92
private theorem c_93 : checkTwoVarTree true (589824) (851968) (65536) (65536) (851968) (688128) (65536) (32768) t_93 = true := combine_splitX3 (by decide) c_91 c_92
private def t_94 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) .skip) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) .skip)) .skip) .skip) .skip) (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) .skip) .skip) .skip) .skip) .skip)) .skip)
private theorem c_94 : checkTwoVarTree true (720896) (851968) (65536) (65536) (851968) (688128) (65536) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitX2 t_93 t_94
private theorem c_95 : checkTwoVarTree true (655360) (851968) (131072) (65536) (851968) (688128) (65536) (32768) t_95 = true := combine_splitX2 (by decide) c_93 c_94
private def t_96 : TwoVarTree := .skip
private theorem c_96 : checkTwoVarTree true (655360) (851968) (131072) (65536) (851968) (753664) (65536) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitY3 t_95 t_96
private theorem c_97 : checkTwoVarTree true (655360) (851968) (131072) (65536) (851968) (720896) (65536) (65536) t_97 = true := combine_splitY3 (by decide) c_95 c_96
private def t_98 : TwoVarTree := .skip
private theorem c_98 : checkTwoVarTree true (655360) (851968) (131072) (65536) (983040) (720896) (65536) (65536) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitX3 t_97 t_98
private theorem c_99 : checkTwoVarTree true (655360) (851968) (131072) (65536) (917504) (720896) (131072) (65536) t_99 = true := combine_splitX3 (by decide) c_97 c_98
private def t_100 : TwoVarTree := .splitY3 t_86 t_99
private theorem c_100 : checkTwoVarTree true (655360) (851968) (131072) (65536) (917504) (655360) (131072) (131072) t_100 = true := combine_splitY3 (by decide) c_86 c_99

def s3_tree_395 : TwoVarTree := t_100
theorem s3_cert_395 : checkTwoVarTree true (655360) (851968) (131072) (65536) (917504) (655360) (131072) (131072) s3_tree_395 = true := c_100

end DualSmale
