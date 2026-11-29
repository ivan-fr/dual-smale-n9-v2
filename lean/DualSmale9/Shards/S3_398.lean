import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.leaf ⟨4,6⟩ ⟨35,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_0 : checkTwoVarTree true (557056) (819200) (32768) (32768) (540672) (802816) (16384) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_1 : checkTwoVarTree true (557056) (819200) (32768) (32768) (573440) (802816) (16384) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX3 t_0 t_1
private theorem c_2 : checkTwoVarTree true (557056) (819200) (32768) (32768) (557056) (802816) (32768) (16384) t_2 = true := combine_splitX3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY3 (.leaf ⟨19,25⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨19,24⟩ ⟨132,0⟩ ⟨0,0⟩ 3) (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 1)))
private theorem c_3 : checkTwoVarTree true (622592) (819200) (32768) (32768) (540672) (802816) (16384) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.leaf ⟨3,4⟩ ⟨24,0⟩ ⟨0,0⟩ 2)))
private theorem c_4 : checkTwoVarTree true (622592) (819200) (32768) (32768) (573440) (802816) (16384) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (622592) (819200) (32768) (32768) (557056) (802816) (32768) (16384) t_5 = true := combine_splitX3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX2 t_2 t_5
private theorem c_6 : checkTwoVarTree true (589824) (819200) (65536) (32768) (557056) (802816) (32768) (16384) t_6 = true := combine_splitX2 (by decide) c_2 c_5
private def t_7 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨8,13⟩ ⟨88,0⟩ ⟨0,0⟩ 2) (.leaf ⟨8,13⟩ ⟨160,0⟩ ⟨0,0⟩ 1)) (.splitY3 (.splitY2 (.leaf ⟨8,13⟩ ⟨80,0⟩ ⟨0,0⟩ 2) (.leaf ⟨8,13⟩ ⟨160,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.leafQ3 4) (.leaf ⟨8,13⟩ ⟨144,0⟩ ⟨0,0⟩ 2)))) (.splitY2 (.leaf ⟨9,12⟩ ⟨176,0⟩ ⟨0,0⟩ 2) .skip))
private theorem c_7 : checkTwoVarTree true (589824) (884736) (65536) (32768) (557056) (802816) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (589824) (851968) (65536) (65536) (557056) (802816) (32768) (16384) t_8 = true := combine_splitY2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_9 : checkTwoVarTree true (557056) (819200) (32768) (32768) (557056) (835584) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leafQ3 3) (.leafQ3 4)))
private theorem c_10 : checkTwoVarTree true (622592) (819200) (32768) (32768) (540672) (835584) (16384) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 5)) (.splitY2 (.leafQ3 2) (.leafQ3 3)))
private theorem c_11 : checkTwoVarTree true (622592) (819200) (32768) (32768) (573440) (835584) (16384) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX3 t_10 t_11
private theorem c_12 : checkTwoVarTree true (622592) (819200) (32768) (32768) (557056) (835584) (32768) (16384) t_12 = true := combine_splitX3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitX2 t_9 t_12
private theorem c_13 : checkTwoVarTree true (589824) (819200) (65536) (32768) (557056) (835584) (32768) (16384) t_13 = true := combine_splitX2 (by decide) c_9 c_12
private def t_14 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.leaf ⟨8,13⟩ ⟨144,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.leafQ3 3) (.leafQ3 3))) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4)))
private theorem c_14 : checkTwoVarTree true (557056) (884736) (32768) (32768) (557056) (835584) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX3 (.leaf ⟨9,12⟩ ⟨184,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨9,13⟩ ⟨184,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leafQ3 3) .skip)))
private theorem c_15 : checkTwoVarTree true (622592) (884736) (32768) (32768) (557056) (835584) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (589824) (884736) (65536) (32768) (557056) (835584) (32768) (16384) t_16 = true := combine_splitX2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitY2 t_13 t_16
private theorem c_17 : checkTwoVarTree true (589824) (851968) (65536) (65536) (557056) (835584) (32768) (16384) t_17 = true := combine_splitY2 (by decide) c_13 c_16
private def t_18 : TwoVarTree := .splitY3 t_8 t_17
private theorem c_18 : checkTwoVarTree true (589824) (851968) (65536) (65536) (557056) (819200) (32768) (32768) t_18 = true := combine_splitY3 (by decide) c_8 c_17
private def t_19 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_19 : checkTwoVarTree true (557056) (819200) (32768) (32768) (622592) (802816) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.leaf ⟨3,4⟩ ⟨24,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.leafQ3 3) (.leafQ3 4))) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.leafQ3 6)))
private theorem c_20 : checkTwoVarTree true (622592) (819200) (32768) (32768) (622592) (802816) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX2 t_19 t_20
private theorem c_21 : checkTwoVarTree true (589824) (819200) (65536) (32768) (622592) (802816) (32768) (16384) t_21 = true := combine_splitX2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.leaf ⟨8,13⟩ ⟨144,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leafQ3 3) (.leafQ3 3))) (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_22 : checkTwoVarTree true (557056) (884736) (32768) (32768) (622592) (802816) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨9,12⟩ ⟨176,0⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.splitY2 (.leaf ⟨9,12⟩ ⟨176,0⟩ ⟨0,0⟩ 4) .skip) (.splitY2 (.leafQ3 3) .skip)))
private theorem c_23 : checkTwoVarTree true (622592) (884736) (32768) (32768) (622592) (802816) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (589824) (884736) (65536) (32768) (622592) (802816) (32768) (16384) t_24 = true := combine_splitX2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitY2 t_21 t_24
private theorem c_25 : checkTwoVarTree true (589824) (851968) (65536) (65536) (622592) (802816) (32768) (16384) t_25 = true := combine_splitY2 (by decide) c_21 c_24
private def t_26 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 4)) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_26 : checkTwoVarTree true (589824) (819200) (65536) (32768) (622592) (835584) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2))) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.splitY2 (.leafQ3 3) .skip)) (.splitY3 (.splitY2 (.leafQ3 2) .skip) (.leafQ3 3))))
private theorem c_27 : checkTwoVarTree true (589824) (884736) (65536) (32768) (622592) (835584) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitY2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (589824) (851968) (65536) (65536) (622592) (835584) (32768) (16384) t_28 = true := combine_splitY2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitY3 t_25 t_28
private theorem c_29 : checkTwoVarTree true (589824) (851968) (65536) (65536) (622592) (819200) (32768) (32768) t_29 = true := combine_splitY3 (by decide) c_25 c_28
private def t_30 : TwoVarTree := .splitX3 t_18 t_29
private theorem c_30 : checkTwoVarTree true (589824) (851968) (65536) (65536) (589824) (819200) (65536) (32768) t_30 = true := combine_splitX3 (by decide) c_18 c_29
private def t_31 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 (.leaf ⟨5,6⟩ ⟨96,0⟩ ⟨0,0⟩ 5) .skip) (.splitX3 (.splitY2 (.leaf ⟨5,6⟩ ⟨96,0⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.splitY2 (.leaf ⟨5,6⟩ ⟨80,0⟩ ⟨0,0⟩ 2) .skip) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) .skip)))) .skip)
private theorem c_31 : checkTwoVarTree true (720896) (819200) (65536) (32768) (557056) (819200) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨5,6⟩ ⟨96,0⟩ ⟨0,0⟩ 2) .skip) (.splitY2 (.leaf ⟨5,6⟩ ⟨64,0⟩ ⟨0,0⟩ 4) .skip)) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) .skip) (.splitY2 (.leafQ3 7) .skip))) .skip)
private theorem c_32 : checkTwoVarTree true (720896) (819200) (65536) (32768) (622592) (802816) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) .skip) (.splitY2 (.leafQ3 3) .skip)) (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.leafQ3 4))) .skip)
private theorem c_33 : checkTwoVarTree true (720896) (819200) (65536) (32768) (622592) (835584) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (720896) (819200) (65536) (32768) (622592) (819200) (32768) (32768) t_34 = true := combine_splitY3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitX3 t_31 t_34
private theorem c_35 : checkTwoVarTree true (720896) (819200) (65536) (32768) (589824) (819200) (65536) (32768) t_35 = true := combine_splitX3 (by decide) c_31 c_34
private def t_36 : TwoVarTree := .skip
private theorem c_36 : checkTwoVarTree true (720896) (884736) (65536) (32768) (589824) (819200) (65536) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitY2 t_35 t_36
private theorem c_37 : checkTwoVarTree true (720896) (851968) (65536) (65536) (589824) (819200) (65536) (32768) t_37 = true := combine_splitY2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .splitX2 t_30 t_37
private theorem c_38 : checkTwoVarTree true (655360) (851968) (131072) (65536) (589824) (819200) (65536) (32768) t_38 = true := combine_splitX2 (by decide) c_30 c_37
private def t_39 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 4)) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_39 : checkTwoVarTree true (589824) (819200) (65536) (32768) (557056) (868352) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2))) (.splitX3 (.splitY3 (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitY2 (.leafQ3 2) .skip)) (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.leafQ3 3))))
private theorem c_40 : checkTwoVarTree true (589824) (884736) (65536) (32768) (557056) (868352) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY2 t_39 t_40
private theorem c_41 : checkTwoVarTree true (589824) (851968) (65536) (65536) (557056) (868352) (32768) (16384) t_41 = true := combine_splitY2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) .skip) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)))
private theorem c_42 : checkTwoVarTree true (589824) (819200) (65536) (32768) (557056) (901120) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.leafQ3 3) .skip)))
private theorem c_43 : checkTwoVarTree true (589824) (884736) (65536) (32768) (557056) (901120) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY2 t_42 t_43
private theorem c_44 : checkTwoVarTree true (589824) (851968) (65536) (65536) (557056) (901120) (32768) (16384) t_44 = true := combine_splitY2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitY3 t_41 t_44
private theorem c_45 : checkTwoVarTree true (589824) (851968) (65536) (65536) (557056) (884736) (32768) (32768) t_45 = true := combine_splitY3 (by decide) c_41 c_44
private def t_46 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) .skip) (.splitX3 (.splitY3 (.leafQ3 2) .skip) .skip)) (.splitX2 (.splitX3 (.leafQ3 4) .skip) (.splitX3 (.splitY3 (.leafQ3 3) .skip) .skip))) .skip)
private theorem c_46 : checkTwoVarTree true (589824) (851968) (65536) (65536) (622592) (884736) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX3 t_45 t_46
private theorem c_47 : checkTwoVarTree true (589824) (851968) (65536) (65536) (589824) (884736) (65536) (32768) t_47 = true := combine_splitX3 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitY2 (.splitX3 (.splitY3 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 5) .skip) (.splitY2 (.leafQ3 3) .skip)) (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.leafQ3 4))) .skip) (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.leafQ3 3) .skip)) .skip)) (.splitY3 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) .skip) .skip) .skip) .skip)) .skip)
private theorem c_48 : checkTwoVarTree true (720896) (851968) (65536) (65536) (589824) (884736) (65536) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX2 t_47 t_48
private theorem c_49 : checkTwoVarTree true (655360) (851968) (131072) (65536) (589824) (884736) (65536) (32768) t_49 = true := combine_splitX2 (by decide) c_47 c_48
private def t_50 : TwoVarTree := .splitY3 t_38 t_49
private theorem c_50 : checkTwoVarTree true (655360) (851968) (131072) (65536) (589824) (851968) (65536) (65536) t_50 = true := combine_splitY3 (by decide) c_38 c_49
private def t_51 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) .skip) .skip) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.leafQ3 3) .skip)))
private theorem c_51 : checkTwoVarTree true (589824) (819200) (65536) (32768) (688128) (802816) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 6)) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.leafQ3 5)) (.splitY3 (.leafQ3 3) .skip)))
private theorem c_52 : checkTwoVarTree true (589824) (884736) (65536) (32768) (688128) (802816) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY2 t_51 t_52
private theorem c_53 : checkTwoVarTree true (589824) (851968) (65536) (65536) (688128) (802816) (32768) (16384) t_53 = true := combine_splitY2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .skip
private theorem c_54 : checkTwoVarTree true (589824) (851968) (65536) (65536) (688128) (835584) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY3 t_53 t_54
private theorem c_55 : checkTwoVarTree true (589824) (851968) (65536) (65536) (688128) (819200) (32768) (32768) t_55 = true := combine_splitY3 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .skip
private theorem c_56 : checkTwoVarTree true (589824) (851968) (65536) (65536) (753664) (819200) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitX3 t_55 t_56
private theorem c_57 : checkTwoVarTree true (589824) (851968) (65536) (65536) (720896) (819200) (65536) (32768) t_57 = true := combine_splitX3 (by decide) c_55 c_56
private def t_58 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) .skip) (.splitY2 (.leafQ3 3) .skip)) (.splitY3 (.splitY2 (.leafQ3 3) .skip) .skip)) .skip) .skip) .skip) .skip)
private theorem c_58 : checkTwoVarTree true (720896) (851968) (65536) (65536) (720896) (819200) (65536) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (655360) (851968) (131072) (65536) (720896) (819200) (65536) (32768) t_59 = true := combine_splitX2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .skip
private theorem c_60 : checkTwoVarTree true (655360) (851968) (131072) (65536) (720896) (884736) (65536) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitY3 t_59 t_60
private theorem c_61 : checkTwoVarTree true (655360) (851968) (131072) (65536) (720896) (851968) (65536) (65536) t_61 = true := combine_splitY3 (by decide) c_59 c_60
private def t_62 : TwoVarTree := .splitX3 t_50 t_61
private theorem c_62 : checkTwoVarTree true (655360) (851968) (131072) (65536) (655360) (851968) (131072) (65536) t_62 = true := combine_splitX3 (by decide) c_50 c_61
private def t_63 : TwoVarTree := .skip
private theorem c_63 : checkTwoVarTree true (655360) (983040) (131072) (65536) (655360) (851968) (131072) (65536) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitY2 t_62 t_63
private theorem c_64 : checkTwoVarTree true (655360) (917504) (131072) (131072) (655360) (851968) (131072) (65536) t_64 = true := combine_splitY2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := .skip
private theorem c_65 : checkTwoVarTree true (917504) (917504) (131072) (131072) (655360) (851968) (131072) (65536) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitX2 t_64 t_65
private theorem c_66 : checkTwoVarTree true (786432) (917504) (262144) (131072) (655360) (851968) (131072) (65536) t_66 = true := combine_splitX2 (by decide) c_64 c_65

def s3_tree_398 : TwoVarTree := t_66
theorem s3_cert_398 : checkTwoVarTree true (786432) (917504) (262144) (131072) (655360) (851968) (131072) (65536) s3_tree_398 = true := c_66

end DualSmale
