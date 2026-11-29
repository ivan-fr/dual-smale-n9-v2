import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨4,6⟩ ⟨39,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨4,6⟩ ⟨41,0⟩ ⟨0,0⟩ 2) (.leaf ⟨2,3⟩ ⟨19,1⟩ ⟨0,0⟩ 1))) (.splitX3 (.leaf ⟨2,3⟩ ⟨22,0⟩ ⟨0,0⟩ 1) (.leaf ⟨2,3⟩ ⟨21,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.leaf ⟨3,4⟩ ⟨24,0⟩ ⟨0,0⟩ 3) (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_0 : checkTwoVarTree true (589824) (819200) (65536) (32768) (327680) (819200) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨2,3⟩ ⟨25,0⟩ ⟨0,0⟩ 2) (.leaf ⟨2,3⟩ ⟨25,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨2,3⟩ ⟨28,0⟩ ⟨0,0⟩ 2))
private theorem c_1 : checkTwoVarTree true (557056) (819200) (32768) (32768) (294912) (868352) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨2,3⟩ ⟨33,0⟩ ⟨0,0⟩ 2) (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨2,3⟩ ⟨36,0⟩ ⟨0,0⟩ 2))
private theorem c_2 : checkTwoVarTree true (557056) (819200) (32768) (32768) (278528) (901120) (16384) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨2,3⟩ ⟨30,0⟩ ⟨0,0⟩ 2) (.leaf ⟨9,12⟩ ⟨116,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨2,3⟩ ⟨30,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨2,3⟩ ⟨33,0⟩ ⟨0,0⟩ 2) (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨2,3⟩ ⟨36,0⟩ ⟨0,0⟩ 2)))
private theorem c_3 : checkTwoVarTree true (557056) (819200) (32768) (32768) (311296) (901120) (16384) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (557056) (819200) (32768) (32768) (294912) (901120) (32768) (16384) t_4 = true := combine_splitX3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitY3 t_1 t_4
private theorem c_5 : checkTwoVarTree true (557056) (819200) (32768) (32768) (294912) (884736) (32768) (32768) t_5 = true := combine_splitY3 (by decide) c_1 c_4
private def t_6 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨9,12⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.leaf ⟨9,12⟩ ⟨104,4⟩ ⟨0,0⟩ 1)) (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_6 : checkTwoVarTree true (622592) (819200) (32768) (32768) (294912) (884736) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (589824) (819200) (65536) (32768) (294912) (884736) (32768) (32768) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨4,6⟩ ⟨45,0⟩ ⟨0,0⟩ 2) (.leaf ⟨2,3⟩ ⟨24,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.leafQ3 6) (.leaf ⟨2,3⟩ ⟨27,0⟩ ⟨0,0⟩ 1))) (.splitY3 (.splitY2 (.leaf ⟨2,3⟩ ⟨23,0⟩ ⟨0,0⟩ 3) (.leaf ⟨2,3⟩ ⟨24,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.leafQ3 3) (.leafQ3 3))))
private theorem c_8 : checkTwoVarTree true (557056) (819200) (32768) (32768) (360448) (868352) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY2 (.leaf ⟨9,12⟩ ⟨92,0⟩ ⟨0,0⟩ 2) (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 1))
private theorem c_9 : checkTwoVarTree true (622592) (819200) (32768) (32768) (360448) (868352) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (589824) (819200) (65536) (32768) (360448) (868352) (32768) (16384) t_10 = true := combine_splitX2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 5)) (.leafQ3 3)) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leafQ3 3))) (.splitY3 (.leafQ3 4) (.leafQ3 4)))
private theorem c_11 : checkTwoVarTree true (557056) (819200) (32768) (32768) (360448) (901120) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨9,12⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨9,12⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 1))) (.splitY3 (.splitY2 (.leaf ⟨9,12⟩ ⟨100,0⟩ ⟨0,0⟩ 2) (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨9,12⟩ ⟨112,4⟩ ⟨0,0⟩ 1)) (.leafQ3 3))))
private theorem c_12 : checkTwoVarTree true (622592) (819200) (32768) (32768) (360448) (901120) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (589824) (819200) (65536) (32768) (360448) (901120) (32768) (16384) t_13 = true := combine_splitX2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitY3 t_10 t_13
private theorem c_14 : checkTwoVarTree true (589824) (819200) (65536) (32768) (360448) (884736) (32768) (32768) t_14 = true := combine_splitY3 (by decide) c_10 c_13
private def t_15 : TwoVarTree := .splitX3 t_7 t_14
private theorem c_15 : checkTwoVarTree true (589824) (819200) (65536) (32768) (327680) (884736) (65536) (32768) t_15 = true := combine_splitX3 (by decide) c_7 c_14
private def t_16 : TwoVarTree := .splitY3 t_0 t_15
private theorem c_16 : checkTwoVarTree true (589824) (819200) (65536) (32768) (327680) (851968) (65536) (65536) t_16 = true := combine_splitY3 (by decide) c_0 c_15
private def t_17 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨8,13⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨8,13⟩ ⟨160,8⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨8,13⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨8,13⟩ ⟨144,8⟩ ⟨0,0⟩ 2) (.leaf ⟨10,13⟩ ⟨184,-8⟩ ⟨3,-1⟩ 2))))) (.splitY3 (.leaf ⟨8,13⟩ ⟨176,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨8,11⟩ ⟨200,0⟩ ⟨0,0⟩ 1) (.leaf ⟨0,0⟩ ⟨200,-20⟩ ⟨3,-1⟩ 3))))
private theorem c_17 : checkTwoVarTree true (557056) (884736) (32768) (32768) (327680) (851968) (65536) (65536) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨3,4⟩ ⟨64,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨9,12⟩ ⟨176,0⟩ ⟨0,0⟩ 1) (.leaf ⟨9,12⟩ ⟨176,0⟩ ⟨0,0⟩ 2))) .skip)
private theorem c_18 : checkTwoVarTree true (622592) (884736) (32768) (32768) (327680) (851968) (65536) (65536) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (589824) (884736) (65536) (32768) (327680) (851968) (65536) (65536) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitY2 t_16 t_19
private theorem c_20 : checkTwoVarTree true (589824) (851968) (65536) (65536) (327680) (851968) (65536) (65536) t_20 = true := combine_splitY2 (by decide) c_16 c_19
private def t_21 : TwoVarTree := (.splitY2 (.leaf ⟨17,25⟩ ⟨140,0⟩ ⟨0,0⟩ 4) (.leaf ⟨2,3⟩ ⟨18,0⟩ ⟨0,0⟩ 1))
private theorem c_21 : checkTwoVarTree true (557056) (819200) (32768) (32768) (425984) (802816) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨2,3⟩ ⟨19,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨4,6⟩ ⟨41,0⟩ ⟨0,0⟩ 2) (.leaf ⟨2,3⟩ ⟨22,0⟩ ⟨0,0⟩ 1))) (.splitY3 (.splitY2 (.leaf ⟨4,6⟩ ⟨37,0⟩ ⟨0,0⟩ 2) (.leaf ⟨2,3⟩ ⟨20,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.leafQ3 5) (.leaf ⟨2,3⟩ ⟨22,0⟩ ⟨0,0⟩ 2))))
private theorem c_22 : checkTwoVarTree true (557056) (819200) (32768) (32768) (425984) (835584) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY3 t_21 t_22
private theorem c_23 : checkTwoVarTree true (557056) (819200) (32768) (32768) (425984) (819200) (32768) (32768) t_23 = true := combine_splitY3 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨9,12⟩ ⟨74,0⟩ ⟨0,0⟩ 1) (.leaf ⟨9,12⟩ ⟨68,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_24 : checkTwoVarTree true (622592) (819200) (32768) (32768) (425984) (819200) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (589824) (819200) (65536) (32768) (425984) (819200) (32768) (32768) t_25 = true := combine_splitX2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitY3 (.leaf ⟨17,25⟩ ⟨132,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨17,24⟩ ⟨140,0⟩ ⟨0,0⟩ 2) (.leaf ⟨2,3⟩ ⟨18,0⟩ ⟨0,0⟩ 1)))
private theorem c_26 : checkTwoVarTree true (557056) (819200) (32768) (32768) (475136) (802816) (16384) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 4)) (.leaf ⟨4,6⟩ ⟨33,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.leaf ⟨2,3⟩ ⟨19,0⟩ ⟨0,0⟩ 2)))
private theorem c_27 : checkTwoVarTree true (557056) (819200) (32768) (32768) (507904) (802816) (16384) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX3 t_26 t_27
private theorem c_28 : checkTwoVarTree true (557056) (819200) (32768) (32768) (491520) (802816) (32768) (16384) t_28 = true := combine_splitX3 (by decide) c_26 c_27
private def t_29 : TwoVarTree := (.splitY2 (.leaf ⟨19,24⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_29 : checkTwoVarTree true (622592) (819200) (32768) (32768) (491520) (802816) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (589824) (819200) (65536) (32768) (491520) (802816) (32768) (16384) t_30 = true := combine_splitX2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.leaf ⟨2,3⟩ ⟨20,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leafQ3 3) (.leafQ3 4)))
private theorem c_31 : checkTwoVarTree true (557056) (819200) (32768) (32768) (475136) (835584) (16384) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_32 : checkTwoVarTree true (557056) (819200) (32768) (32768) (507904) (835584) (16384) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX3 t_31 t_32
private theorem c_33 : checkTwoVarTree true (557056) (819200) (32768) (32768) (491520) (835584) (32768) (16384) t_33 = true := combine_splitX3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨3,4⟩ ⟨24,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨9,12⟩ ⟨76,0⟩ ⟨0,0⟩ 2) (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 1))) (.splitY3 (.splitY2 (.leaf ⟨9,12⟩ ⟨70,0⟩ ⟨0,0⟩ 2) (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))
private theorem c_34 : checkTwoVarTree true (622592) (819200) (32768) (32768) (491520) (835584) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (589824) (819200) (65536) (32768) (491520) (835584) (32768) (16384) t_35 = true := combine_splitX2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitY3 t_30 t_35
private theorem c_36 : checkTwoVarTree true (589824) (819200) (65536) (32768) (491520) (819200) (32768) (32768) t_36 = true := combine_splitY3 (by decide) c_30 c_35
private def t_37 : TwoVarTree := .splitX3 t_25 t_36
private theorem c_37 : checkTwoVarTree true (589824) (819200) (65536) (32768) (458752) (819200) (65536) (32768) t_37 = true := combine_splitX3 (by decide) c_25 c_36
private def t_38 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨8,13⟩ ⟨96,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨8,13⟩ ⟨88,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨8,13⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.leaf ⟨8,13⟩ ⟨104,0⟩ ⟨0,0⟩ 2)))) (.splitX3 (.leaf ⟨8,13⟩ ⟨176,0⟩ ⟨0,0⟩ 1) (.leaf ⟨8,13⟩ ⟨176,0⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX3 (.leaf ⟨9,12⟩ ⟨176,0⟩ ⟨0,0⟩ 1) (.leaf ⟨9,12⟩ ⟨176,0⟩ ⟨0,0⟩ 2)) .skip))
private theorem c_38 : checkTwoVarTree true (589824) (884736) (65536) (32768) (458752) (819200) (65536) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (589824) (851968) (65536) (65536) (458752) (819200) (65536) (32768) t_39 = true := combine_splitY2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leaf ⟨2,3⟩ ⟨24,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leafQ3 3) (.leafQ3 3))) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4)))
private theorem c_40 : checkTwoVarTree true (557056) (819200) (32768) (32768) (425984) (868352) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨9,12⟩ ⟨88,0⟩ ⟨0,0⟩ 2) (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 1)) (.splitY3 (.splitY2 (.leaf ⟨9,12⟩ ⟨82,0⟩ ⟨0,0⟩ 2) (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.leafQ3 3) (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 1))))
private theorem c_41 : checkTwoVarTree true (622592) (819200) (32768) (32768) (425984) (868352) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (589824) (819200) (65536) (32768) (425984) (868352) (32768) (16384) t_42 = true := combine_splitX2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨8,13⟩ ⟨128,0⟩ ⟨0,0⟩ 1) (.leaf ⟨8,13⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨8,13⟩ ⟨176,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨9,12⟩ ⟨200,0⟩ ⟨0,0⟩ 2))
private theorem c_43 : checkTwoVarTree true (589824) (884736) (65536) (32768) (425984) (868352) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY2 t_42 t_43
private theorem c_44 : checkTwoVarTree true (589824) (851968) (65536) (65536) (425984) (868352) (32768) (16384) t_44 = true := combine_splitY2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_45 : checkTwoVarTree true (557056) (819200) (32768) (32768) (425984) (901120) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4)) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_46 : checkTwoVarTree true (622592) (819200) (32768) (32768) (425984) (901120) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX2 t_45 t_46
private theorem c_47 : checkTwoVarTree true (589824) (819200) (65536) (32768) (425984) (901120) (32768) (16384) t_47 = true := combine_splitX2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨8,13⟩ ⟨144,0⟩ ⟨0,0⟩ 4) (.leafQ3 3)) (.splitY3 (.leafQ3 4) (.leafQ3 3))) (.splitY2 (.leaf ⟨9,12⟩ ⟨176,0⟩ ⟨0,0⟩ 3) .skip))
private theorem c_48 : checkTwoVarTree true (589824) (884736) (65536) (32768) (425984) (901120) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitY2 t_47 t_48
private theorem c_49 : checkTwoVarTree true (589824) (851968) (65536) (65536) (425984) (901120) (32768) (16384) t_49 = true := combine_splitY2 (by decide) c_47 c_48
private def t_50 : TwoVarTree := .splitY3 t_44 t_49
private theorem c_50 : checkTwoVarTree true (589824) (851968) (65536) (65536) (425984) (884736) (32768) (32768) t_50 = true := combine_splitY3 (by decide) c_44 c_49
private def t_51 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_51 : checkTwoVarTree true (557056) (819200) (32768) (32768) (491520) (868352) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leafQ3 3) (.leafQ3 3))) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.leafQ3 4)))
private theorem c_52 : checkTwoVarTree true (622592) (819200) (32768) (32768) (491520) (868352) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX2 t_51 t_52
private theorem c_53 : checkTwoVarTree true (589824) (819200) (65536) (32768) (491520) (868352) (32768) (16384) t_53 = true := combine_splitX2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leaf ⟨8,13⟩ ⟨176,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.leafQ3 3) (.leafQ3 3))) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3))) (.splitY2 (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip))
private theorem c_54 : checkTwoVarTree true (589824) (884736) (65536) (32768) (491520) (868352) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (589824) (851968) (65536) (65536) (491520) (868352) (32768) (16384) t_55 = true := combine_splitY2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_56 : checkTwoVarTree true (589824) (819200) (65536) (32768) (491520) (901120) (32768) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2))) (.splitX3 (.splitY3 (.leaf ⟨9,12⟩ ⟨184,0⟩ ⟨0,0⟩ 2) (.leafQ3 4)) (.splitY3 (.leafQ3 5) (.leafQ3 3))))
private theorem c_57 : checkTwoVarTree true (589824) (884736) (65536) (32768) (491520) (901120) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY2 t_56 t_57
private theorem c_58 : checkTwoVarTree true (589824) (851968) (65536) (65536) (491520) (901120) (32768) (16384) t_58 = true := combine_splitY2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitY3 t_55 t_58
private theorem c_59 : checkTwoVarTree true (589824) (851968) (65536) (65536) (491520) (884736) (32768) (32768) t_59 = true := combine_splitY3 (by decide) c_55 c_58
private def t_60 : TwoVarTree := .splitX3 t_50 t_59
private theorem c_60 : checkTwoVarTree true (589824) (851968) (65536) (65536) (458752) (884736) (65536) (32768) t_60 = true := combine_splitX3 (by decide) c_50 c_59
private def t_61 : TwoVarTree := .splitY3 t_39 t_60
private theorem c_61 : checkTwoVarTree true (589824) (851968) (65536) (65536) (458752) (851968) (65536) (65536) t_61 = true := combine_splitY3 (by decide) c_39 c_60
private def t_62 : TwoVarTree := .splitX3 t_20 t_61
private theorem c_62 : checkTwoVarTree true (589824) (851968) (65536) (65536) (393216) (851968) (131072) (65536) t_62 = true := combine_splitX3 (by decide) c_20 c_61
private def t_63 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨5,6⟩ ⟨112,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨5,6⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.leaf ⟨5,6⟩ ⟨96,0⟩ ⟨0,0⟩ 2))) .skip) .skip)
private theorem c_63 : checkTwoVarTree true (720896) (819200) (65536) (32768) (327680) (851968) (65536) (65536) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨5,6⟩ ⟨112,0⟩ ⟨0,0⟩ 1) (.leaf ⟨5,6⟩ ⟨96,0⟩ ⟨0,0⟩ 3)) .skip)
private theorem c_64 : checkTwoVarTree true (688128) (819200) (32768) (32768) (458752) (819200) (65536) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨5,6⟩ ⟨96,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨5,6⟩ ⟨96,0⟩ ⟨0,0⟩ 2) (.leaf ⟨5,6⟩ ⟨80,0⟩ ⟨0,0⟩ 3))) .skip)
private theorem c_65 : checkTwoVarTree true (688128) (819200) (32768) (32768) (425984) (884736) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨5,6⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨5,6⟩ ⟨112,0⟩ ⟨0,0⟩ 4) (.splitY2 (.leafQ3 4) .skip))) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.splitY2 (.leafQ3 3) .skip)) (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.leafQ3 3))))
private theorem c_66 : checkTwoVarTree true (688128) (819200) (32768) (32768) (491520) (884736) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitX3 t_65 t_66
private theorem c_67 : checkTwoVarTree true (688128) (819200) (32768) (32768) (458752) (884736) (65536) (32768) t_67 = true := combine_splitX3 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitY3 t_64 t_67
private theorem c_68 : checkTwoVarTree true (688128) (819200) (32768) (32768) (458752) (851968) (65536) (65536) t_68 = true := combine_splitY3 (by decide) c_64 c_67
private def t_69 : TwoVarTree := .skip
private theorem c_69 : checkTwoVarTree true (753664) (819200) (32768) (32768) (458752) (851968) (65536) (65536) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitX2 t_68 t_69
private theorem c_70 : checkTwoVarTree true (720896) (819200) (65536) (32768) (458752) (851968) (65536) (65536) t_70 = true := combine_splitX2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .splitX3 t_63 t_70
private theorem c_71 : checkTwoVarTree true (720896) (819200) (65536) (32768) (393216) (851968) (131072) (65536) t_71 = true := combine_splitX3 (by decide) c_63 c_70
private def t_72 : TwoVarTree := .skip
private theorem c_72 : checkTwoVarTree true (720896) (884736) (65536) (32768) (393216) (851968) (131072) (65536) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (720896) (851968) (65536) (65536) (393216) (851968) (131072) (65536) t_73 = true := combine_splitY2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitX2 t_62 t_73
private theorem c_74 : checkTwoVarTree true (655360) (851968) (131072) (65536) (393216) (851968) (131072) (65536) t_74 = true := combine_splitX2 (by decide) c_62 c_73

def s3_tree_369 : TwoVarTree := t_74
theorem s3_cert_369 : checkTwoVarTree true (655360) (851968) (131072) (65536) (393216) (851968) (131072) (65536) s3_tree_369 = true := c_74

end DualSmale
