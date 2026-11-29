import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.leafQ3 3) .skip))
private theorem c_0 : checkTwoVarTree true (294912) (819200) (32768) (32768) (557056) (737280) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 6)) (.splitY2 (.leafQ3 2) (.leafQ3 3))) (.splitY3 (.splitY2 .skip (.leafQ3 3)) (.leafQ3 3)))
private theorem c_1 : checkTwoVarTree true (360448) (819200) (32768) (32768) (557056) (737280) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (327680) (819200) (65536) (32768) (557056) (737280) (32768) (16384) t_2 = true := combine_splitX2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4)) (.splitY3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_3 : checkTwoVarTree true (294912) (884736) (32768) (32768) (557056) (737280) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leaf ⟨6,25⟩ ⟨140,16⟩ ⟨0,0⟩ 3) (.leaf ⟨6,13⟩ ⟨74,-2⟩ ⟨0,0⟩ 2))) (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 2) (.leaf ⟨6,13⟩ ⟨84,0⟩ ⟨0,0⟩ 2))))
private theorem c_4 : checkTwoVarTree true (360448) (884736) (32768) (32768) (540672) (737280) (16384) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 5)) (.splitY2 (.leafQ3 2) (.leafQ3 3)))
private theorem c_5 : checkTwoVarTree true (360448) (884736) (32768) (32768) (573440) (737280) (16384) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (360448) (884736) (32768) (32768) (557056) (737280) (32768) (16384) t_6 = true := combine_splitX3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitX2 t_3 t_6
private theorem c_7 : checkTwoVarTree true (327680) (884736) (65536) (32768) (557056) (737280) (32768) (16384) t_7 = true := combine_splitX2 (by decide) c_3 c_6
private def t_8 : TwoVarTree := .splitY2 t_2 t_7
private theorem c_8 : checkTwoVarTree true (327680) (851968) (65536) (65536) (557056) (737280) (32768) (16384) t_8 = true := combine_splitY2 (by decide) c_2 c_7
private def t_9 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 2) .skip)))
private theorem c_9 : checkTwoVarTree true (327680) (819200) (65536) (32768) (557056) (770048) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_10 : checkTwoVarTree true (294912) (884736) (32768) (32768) (557056) (770048) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_11 : checkTwoVarTree true (360448) (884736) (32768) (32768) (557056) (770048) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (327680) (884736) (65536) (32768) (557056) (770048) (32768) (16384) t_12 = true := combine_splitX2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitY2 t_9 t_12
private theorem c_13 : checkTwoVarTree true (327680) (851968) (65536) (65536) (557056) (770048) (32768) (16384) t_13 = true := combine_splitY2 (by decide) c_9 c_12
private def t_14 : TwoVarTree := .splitY3 t_8 t_13
private theorem c_14 : checkTwoVarTree true (327680) (851968) (65536) (65536) (557056) (753664) (32768) (32768) t_14 = true := combine_splitY3 (by decide) c_8 c_13
private def t_15 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 3) .skip) .skip))
private theorem c_15 : checkTwoVarTree true (327680) (819200) (65536) (32768) (622592) (737280) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_16 : checkTwoVarTree true (327680) (884736) (65536) (32768) (622592) (737280) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (327680) (851968) (65536) (65536) (622592) (737280) (32768) (16384) t_17 = true := combine_splitY2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) .skip) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3))))
private theorem c_18 : checkTwoVarTree true (327680) (851968) (65536) (65536) (622592) (770048) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (327680) (851968) (65536) (65536) (622592) (753664) (32768) (32768) t_19 = true := combine_splitY3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitX3 t_14 t_19
private theorem c_20 : checkTwoVarTree true (327680) (851968) (65536) (65536) (589824) (753664) (65536) (32768) t_20 = true := combine_splitX3 (by decide) c_14 c_19
private def t_21 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨17,22⟩ ⟨0,0⟩ ⟨104,-6⟩ 2) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.leaf ⟨17,27⟩ ⟨4,0⟩ ⟨128,0⟩ 3) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_21 : checkTwoVarTree true (425984) (819200) (32768) (32768) (540672) (737280) (16384) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨9,11⟩ ⟨0,0⟩ ⟨56,-2⟩ 2) (.leaf ⟨9,11⟩ ⟨0,0⟩ ⟨62,0⟩ 5)) (.splitY2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_22 : checkTwoVarTree true (425984) (819200) (32768) (32768) (573440) (737280) (16384) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX3 t_21 t_22
private theorem c_23 : checkTwoVarTree true (425984) (819200) (32768) (32768) (557056) (737280) (32768) (16384) t_23 = true := combine_splitX3 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨15,41⟩ ⟨140,28⟩ ⟨0,0⟩ 3) (.leaf ⟨15,26⟩ ⟨104,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.leaf ⟨17,23⟩ ⟨0,0⟩ ⟨108,-4⟩ 4) (.leaf ⟨15,26⟩ ⟨120,0⟩ ⟨0,0⟩ 2)))
private theorem c_24 : checkTwoVarTree true (491520) (819200) (32768) (32768) (540672) (737280) (16384) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨9,13⟩ ⟨6,0⟩ ⟨48,0⟩ 5) (.leaf ⟨15,26⟩ ⟨110,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨18,23⟩ ⟨0,0⟩ ⟨112,-4⟩ 4) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_25 : checkTwoVarTree true (491520) (819200) (32768) (32768) (573440) (737280) (16384) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (491520) (819200) (32768) (32768) (557056) (737280) (32768) (16384) t_26 = true := combine_splitX3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitX2 t_23 t_26
private theorem c_27 : checkTwoVarTree true (458752) (819200) (65536) (32768) (557056) (737280) (32768) (16384) t_27 = true := combine_splitX2 (by decide) c_23 c_26
private def t_28 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨13,27⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leafQ3 2) (.leaf ⟨7,29⟩ ⟨136,32⟩ ⟨0,0⟩ 1))) (.leaf ⟨6,13⟩ ⟨72,0⟩ ⟨0,0⟩ 2))
private theorem c_28 : checkTwoVarTree true (425984) (884736) (32768) (32768) (540672) (737280) (16384) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.leaf ⟨6,13⟩ ⟨68,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.leaf ⟨6,13⟩ ⟨76,0⟩ ⟨0,0⟩ 3)))
private theorem c_29 : checkTwoVarTree true (425984) (884736) (32768) (32768) (573440) (737280) (16384) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX3 t_28 t_29
private theorem c_30 : checkTwoVarTree true (425984) (884736) (32768) (32768) (557056) (737280) (32768) (16384) t_30 = true := combine_splitX3 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨7,13⟩ ⟨68,0⟩ ⟨0,0⟩ 2) (.leaf ⟨8,13⟩ ⟨66,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨7,13⟩ ⟨72,0⟩ ⟨0,0⟩ 2))
private theorem c_31 : checkTwoVarTree true (491520) (884736) (32768) (32768) (557056) (737280) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (458752) (884736) (65536) (32768) (557056) (737280) (32768) (16384) t_32 = true := combine_splitX2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitY2 t_27 t_32
private theorem c_33 : checkTwoVarTree true (458752) (851968) (65536) (65536) (557056) (737280) (32768) (16384) t_33 = true := combine_splitY2 (by decide) c_27 c_32
private def t_34 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.splitY2 (.leafQ3 2) (.leafQ3 3))) (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_34 : checkTwoVarTree true (425984) (819200) (32768) (32768) (557056) (770048) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.leafQ3 5) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_35 : checkTwoVarTree true (491520) (819200) (32768) (32768) (540672) (770048) (16384) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_36 : checkTwoVarTree true (491520) (819200) (32768) (32768) (573440) (770048) (16384) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX3 t_35 t_36
private theorem c_37 : checkTwoVarTree true (491520) (819200) (32768) (32768) (557056) (770048) (32768) (16384) t_37 = true := combine_splitX3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .splitX2 t_34 t_37
private theorem c_38 : checkTwoVarTree true (458752) (819200) (65536) (32768) (557056) (770048) (32768) (16384) t_38 = true := combine_splitX2 (by decide) c_34 c_37
private def t_39 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.leaf ⟨6,13⟩ ⟨84,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leafQ3 3) (.leafQ3 5)))
private theorem c_39 : checkTwoVarTree true (425984) (884736) (32768) (32768) (540672) (770048) (16384) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.splitY2 (.leafQ3 2) (.leafQ3 3)))
private theorem c_40 : checkTwoVarTree true (425984) (884736) (32768) (32768) (573440) (770048) (16384) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitX3 t_39 t_40
private theorem c_41 : checkTwoVarTree true (425984) (884736) (32768) (32768) (557056) (770048) (32768) (16384) t_41 = true := combine_splitX3 (by decide) c_39 c_40
private def t_42 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.leaf ⟨7,13⟩ ⟨70,0⟩ ⟨0,0⟩ 1) (.leaf ⟨7,13⟩ ⟨78,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨7,13⟩ ⟨80,0⟩ ⟨0,0⟩ 1)) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.leaf ⟨7,13⟩ ⟨76,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.leafQ3 6) (.leaf ⟨7,13⟩ ⟨88,0⟩ ⟨0,0⟩ 2))))
private theorem c_42 : checkTwoVarTree true (491520) (884736) (32768) (32768) (557056) (770048) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX2 t_41 t_42
private theorem c_43 : checkTwoVarTree true (458752) (884736) (65536) (32768) (557056) (770048) (32768) (16384) t_43 = true := combine_splitX2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitY2 t_38 t_43
private theorem c_44 : checkTwoVarTree true (458752) (851968) (65536) (65536) (557056) (770048) (32768) (16384) t_44 = true := combine_splitY2 (by decide) c_38 c_43
private def t_45 : TwoVarTree := .splitY3 t_33 t_44
private theorem c_45 : checkTwoVarTree true (458752) (851968) (65536) (65536) (557056) (753664) (32768) (32768) t_45 = true := combine_splitY3 (by decide) c_33 c_44
private def t_46 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4)) (.splitY3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_46 : checkTwoVarTree true (425984) (819200) (32768) (32768) (622592) (737280) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨19,22⟩ ⟨0,0⟩ ⟨104,-4⟩ 3) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_47 : checkTwoVarTree true (491520) (819200) (32768) (32768) (606208) (737280) (16384) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.splitY2 (.leafQ3 2) (.leafQ3 3)))
private theorem c_48 : checkTwoVarTree true (491520) (819200) (32768) (32768) (638976) (737280) (16384) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX3 t_47 t_48
private theorem c_49 : checkTwoVarTree true (491520) (819200) (32768) (32768) (622592) (737280) (32768) (16384) t_49 = true := combine_splitX3 (by decide) c_47 c_48
private def t_50 : TwoVarTree := .splitX2 t_46 t_49
private theorem c_50 : checkTwoVarTree true (458752) (819200) (65536) (32768) (622592) (737280) (32768) (16384) t_50 = true := combine_splitX2 (by decide) c_46 c_49
private def t_51 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 3) (.leafQ3 3))) (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 4)))
private theorem c_51 : checkTwoVarTree true (425984) (884736) (32768) (32768) (622592) (737280) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨15,26⟩ ⟨124,0⟩ ⟨0,0⟩ 4) (.leaf ⟨7,13⟩ ⟨64,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.leaf ⟨7,13⟩ ⟨72,0⟩ ⟨0,0⟩ 2)))
private theorem c_52 : checkTwoVarTree true (491520) (884736) (32768) (32768) (606208) (737280) (16384) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.leaf ⟨7,13⟩ ⟨68,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_53 : checkTwoVarTree true (491520) (884736) (32768) (32768) (638976) (737280) (16384) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitX3 t_52 t_53
private theorem c_54 : checkTwoVarTree true (491520) (884736) (32768) (32768) (622592) (737280) (32768) (16384) t_54 = true := combine_splitX3 (by decide) c_52 c_53
private def t_55 : TwoVarTree := .splitX2 t_51 t_54
private theorem c_55 : checkTwoVarTree true (458752) (884736) (65536) (32768) (622592) (737280) (32768) (16384) t_55 = true := combine_splitX2 (by decide) c_51 c_54
private def t_56 : TwoVarTree := .splitY2 t_50 t_55
private theorem c_56 : checkTwoVarTree true (458752) (851968) (65536) (65536) (622592) (737280) (32768) (16384) t_56 = true := combine_splitY2 (by decide) c_50 c_55
private def t_57 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) .skip) .skip) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4)) (.splitY3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_57 : checkTwoVarTree true (458752) (819200) (65536) (32768) (622592) (770048) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_58 : checkTwoVarTree true (425984) (884736) (32768) (32768) (622592) (770048) (32768) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.leaf ⟨7,13⟩ ⟨80,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leafQ3 3) (.leafQ3 3))) (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_59 : checkTwoVarTree true (491520) (884736) (32768) (32768) (622592) (770048) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX2 t_58 t_59
private theorem c_60 : checkTwoVarTree true (458752) (884736) (65536) (32768) (622592) (770048) (32768) (16384) t_60 = true := combine_splitX2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitY2 t_57 t_60
private theorem c_61 : checkTwoVarTree true (458752) (851968) (65536) (65536) (622592) (770048) (32768) (16384) t_61 = true := combine_splitY2 (by decide) c_57 c_60
private def t_62 : TwoVarTree := .splitY3 t_56 t_61
private theorem c_62 : checkTwoVarTree true (458752) (851968) (65536) (65536) (622592) (753664) (32768) (32768) t_62 = true := combine_splitY3 (by decide) c_56 c_61
private def t_63 : TwoVarTree := .splitX3 t_45 t_62
private theorem c_63 : checkTwoVarTree true (458752) (851968) (65536) (65536) (589824) (753664) (65536) (32768) t_63 = true := combine_splitX3 (by decide) c_45 c_62
private def t_64 : TwoVarTree := .splitX2 t_20 t_63
private theorem c_64 : checkTwoVarTree true (393216) (851968) (131072) (65536) (589824) (753664) (65536) (32768) t_64 = true := combine_splitX2 (by decide) c_20 c_63
private def t_65 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.leafQ3 5) (.leafQ3 3)) (.splitX2 (.leaf ⟨2,13⟩ ⟨63,0⟩ ⟨0,0⟩ 4) (.leaf ⟨3,13⟩ ⟨92,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4)))
private theorem c_65 : checkTwoVarTree true (294912) (950272) (32768) (32768) (557056) (737280) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨4,13⟩ ⟨88,8⟩ ⟨0,0⟩ 3) (.leafQ3 3)) (.leaf ⟨3,7⟩ ⟨50,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨3,13⟩ ⟨96,16⟩ ⟨0,0⟩ 4) (.leaf ⟨3,7⟩ ⟨64,0⟩ ⟨0,0⟩ 2)))
private theorem c_66 : checkTwoVarTree true (360448) (950272) (32768) (32768) (557056) (737280) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitX2 t_65 t_66
private theorem c_67 : checkTwoVarTree true (327680) (950272) (65536) (32768) (557056) (737280) (32768) (16384) t_67 = true := combine_splitX2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨3,27⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.leaf ⟨3,14⟩ ⟨100,0⟩ ⟨0,0⟩ 3)) .skip) (.leaf ⟨5,14⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_68 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (557056) (737280) (32768) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitY2 t_67 t_68
private theorem c_69 : checkTwoVarTree true (327680) (983040) (65536) (65536) (557056) (737280) (32768) (16384) t_69 = true := combine_splitY2 (by decide) c_67 c_68
private def t_70 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_70 : checkTwoVarTree true (294912) (950272) (32768) (32768) (557056) (770048) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.leaf ⟨3,7⟩ ⟨54,0⟩ ⟨0,0⟩ 5) (.leafQ3 3)) (.leaf ⟨3,7⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitY2 (.leafQ3 2) (.leaf ⟨3,8⟩ ⟨64,0⟩ ⟨0,0⟩ 6)) (.leafQ3 4)))
private theorem c_71 : checkTwoVarTree true (360448) (950272) (32768) (32768) (557056) (770048) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitX2 t_70 t_71
private theorem c_72 : checkTwoVarTree true (327680) (950272) (65536) (32768) (557056) (770048) (32768) (16384) t_72 = true := combine_splitX2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨3,13⟩ ⟨96,-6⟩ ⟨0,0⟩ 3) (.leaf ⟨3,10⟩ ⟨176,16⟩ ⟨0,0⟩ 2)) (.splitY3 (.leafQ3 2) (.leafQ3 2))) .skip) (.splitY2 (.leaf ⟨5,14⟩ ⟨128,0⟩ ⟨0,0⟩ 5) .skip))
private theorem c_73 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (557056) (770048) (32768) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitY2 t_72 t_73
private theorem c_74 : checkTwoVarTree true (327680) (983040) (65536) (65536) (557056) (770048) (32768) (16384) t_74 = true := combine_splitY2 (by decide) c_72 c_73
private def t_75 : TwoVarTree := .splitY3 t_69 t_74
private theorem c_75 : checkTwoVarTree true (327680) (983040) (65536) (65536) (557056) (753664) (32768) (32768) t_75 = true := combine_splitY3 (by decide) c_69 c_74
private def t_76 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_76 : checkTwoVarTree true (294912) (950272) (32768) (32768) (622592) (737280) (32768) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.splitY2 (.leafQ3 2) (.leafQ3 3))) (.splitY3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_77 : checkTwoVarTree true (360448) (950272) (32768) (32768) (622592) (737280) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (327680) (950272) (65536) (32768) (622592) (737280) (32768) (16384) t_78 = true := combine_splitX2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.leafQ3 4)) (.splitY3 (.leafQ3 3) (.leafQ3 2))) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨3,13⟩ ⟨84,0⟩ ⟨0,0⟩ 3) (.leafQ3 2)) (.leaf ⟨2,7⟩ ⟨50,0⟩ ⟨0,0⟩ 4)) .skip))
private theorem c_79 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (622592) (737280) (32768) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitY2 t_78 t_79
private theorem c_80 : checkTwoVarTree true (327680) (983040) (65536) (65536) (622592) (737280) (32768) (16384) t_80 = true := combine_splitY2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_81 : checkTwoVarTree true (327680) (950272) (65536) (32768) (622592) (770048) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 5)) (.splitX3 (.splitY2 (.splitX2 (.leafQ3 2) (.leaf ⟨3,7⟩ ⟨120,0⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_82 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (622592) (770048) (32768) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitY2 t_81 t_82
private theorem c_83 : checkTwoVarTree true (327680) (983040) (65536) (65536) (622592) (770048) (32768) (16384) t_83 = true := combine_splitY2 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitY3 t_80 t_83
private theorem c_84 : checkTwoVarTree true (327680) (983040) (65536) (65536) (622592) (753664) (32768) (32768) t_84 = true := combine_splitY3 (by decide) c_80 c_83
private def t_85 : TwoVarTree := .splitX3 t_75 t_84
private theorem c_85 : checkTwoVarTree true (327680) (983040) (65536) (65536) (589824) (753664) (65536) (32768) t_85 = true := combine_splitX3 (by decide) c_75 c_84
private def t_86 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨3,7⟩ ⟨56,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,2⟩ ⟨16,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨3,7⟩ ⟨112,0⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨7,14⟩ ⟨144,0⟩ ⟨0,0⟩ 2) .skip))
private theorem c_86 : checkTwoVarTree true (458752) (950272) (65536) (32768) (557056) (753664) (32768) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨3,7⟩ ⟨44,0⟩ ⟨0,0⟩ 5) (.leaf ⟨3,7⟩ ⟨112,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitY2 (.leafQ3 4) (.leaf ⟨3,7⟩ ⟨96,0⟩ ⟨0,0⟩ 5)) (.splitY2 (.leafQ3 3) (.leaf ⟨3,7⟩ ⟨64,0⟩ ⟨0,0⟩ 5)))) (.splitY2 (.splitX2 (.leaf ⟨7,14⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) .skip))
private theorem c_87 : checkTwoVarTree true (458752) (950272) (65536) (32768) (622592) (737280) (32768) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leaf ⟨3,7⟩ ⟨112,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leafQ3 2) (.leaf ⟨3,7⟩ ⟨112,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_88 : checkTwoVarTree true (425984) (950272) (32768) (32768) (622592) (770048) (32768) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨7,14⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.splitY2 (.leafQ3 4) .skip) (.splitY2 (.leafQ3 3) .skip)))
private theorem c_89 : checkTwoVarTree true (491520) (950272) (32768) (32768) (622592) (770048) (32768) (16384) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitX2 t_88 t_89
private theorem c_90 : checkTwoVarTree true (458752) (950272) (65536) (32768) (622592) (770048) (32768) (16384) t_90 = true := combine_splitX2 (by decide) c_88 c_89
private def t_91 : TwoVarTree := .splitY3 t_87 t_90
private theorem c_91 : checkTwoVarTree true (458752) (950272) (65536) (32768) (622592) (753664) (32768) (32768) t_91 = true := combine_splitY3 (by decide) c_87 c_90
private def t_92 : TwoVarTree := .splitX3 t_86 t_91
private theorem c_92 : checkTwoVarTree true (458752) (950272) (65536) (32768) (589824) (753664) (65536) (32768) t_92 = true := combine_splitX3 (by decide) c_86 c_91
private def t_93 : TwoVarTree := .skip
private theorem c_93 : checkTwoVarTree true (458752) (1015808) (65536) (32768) (589824) (753664) (65536) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitY2 t_92 t_93
private theorem c_94 : checkTwoVarTree true (458752) (983040) (65536) (65536) (589824) (753664) (65536) (32768) t_94 = true := combine_splitY2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitX2 t_85 t_94
private theorem c_95 : checkTwoVarTree true (393216) (983040) (131072) (65536) (589824) (753664) (65536) (32768) t_95 = true := combine_splitX2 (by decide) c_85 c_94
private def t_96 : TwoVarTree := .splitY2 t_64 t_95
private theorem c_96 : checkTwoVarTree true (393216) (917504) (131072) (131072) (589824) (753664) (65536) (32768) t_96 = true := combine_splitY2 (by decide) c_64 c_95

def s3_tree_380 : TwoVarTree := t_96
theorem s3_cert_380 : checkTwoVarTree true (393216) (917504) (131072) (131072) (589824) (753664) (65536) (32768) s3_tree_380 = true := c_96

end DualSmale
