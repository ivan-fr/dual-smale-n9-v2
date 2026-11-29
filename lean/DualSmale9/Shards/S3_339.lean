import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨88,0⟩ ⟨15,-4⟩ 3)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨15,-4⟩ 3))) (.splitY3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨31,-8⟩ 3)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨15,-4⟩ 3)))))) .skip) (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 3)) .skip) (.splitY3 (.leafQ3 4) .skip)))) .skip)))
private theorem c_0 : checkTwoVarTree true (327680) (819200) (65536) (32768) (163840) (933888) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 8) (.splitY2 (.leafQ3 5) (.leafQ3 2))) (.leafQ3 6))
private theorem c_1 : checkTwoVarTree true (294912) (884736) (32768) (32768) (163840) (933888) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨15,-4⟩ 3)) (.leaf ⟨0,0⟩ ⟨184,-16⟩ ⟨7,-3⟩ 4))
private theorem c_2 : checkTwoVarTree true (360448) (884736) (32768) (32768) (147456) (925696) (16384) (8192) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨31,-8⟩ 3) (.leaf ⟨0,0⟩ ⟨104,0⟩ ⟨31,-8⟩ 4)) (.splitY3 (.leafQ3 5) (.leafQ3 6)))) (.splitX2 (.leafQ3 2) (.leafQ3 7)))
private theorem c_3 : checkTwoVarTree true (360448) (884736) (32768) (32768) (147456) (942080) (16384) (8192) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (360448) (884736) (32768) (32768) (147456) (933888) (16384) (16384) t_4 = true := combine_splitY3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 4)) (.leafQ3 3)) (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 6)) (.leafQ3 3)))
private theorem c_5 : checkTwoVarTree true (360448) (884736) (32768) (32768) (180224) (933888) (16384) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (360448) (884736) (32768) (32768) (163840) (933888) (32768) (16384) t_6 = true := combine_splitX3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitX2 t_1 t_6
private theorem c_7 : checkTwoVarTree true (327680) (884736) (65536) (32768) (163840) (933888) (32768) (16384) t_7 = true := combine_splitX2 (by decide) c_1 c_6
private def t_8 : TwoVarTree := .splitY2 t_0 t_7
private theorem c_8 : checkTwoVarTree true (327680) (851968) (65536) (65536) (163840) (933888) (32768) (16384) t_8 = true := combine_splitY2 (by decide) c_0 c_7
private def t_9 : TwoVarTree := .skip
private theorem c_9 : checkTwoVarTree true (327680) (819200) (65536) (32768) (163840) (966656) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 2)) .skip) (.splitY3 (.leafQ3 3) .skip))
private theorem c_10 : checkTwoVarTree true (294912) (884736) (32768) (32768) (163840) (966656) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨88,0⟩ ⟨31,-8⟩ 2)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨60,0⟩ ⟨15,-4⟩ 3))) (.splitY3 (.splitY2 .skip (.leafQ3 2)) .skip))) (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 2))) (.splitY2 .skip (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 4) (.leafQ3 2)))))
private theorem c_11 : checkTwoVarTree true (360448) (884736) (32768) (32768) (147456) (966656) (16384) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.leafQ3 3)) (.splitY2 .skip (.leafQ3 3)))
private theorem c_12 : checkTwoVarTree true (360448) (884736) (32768) (32768) (180224) (966656) (16384) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX3 t_11 t_12
private theorem c_13 : checkTwoVarTree true (360448) (884736) (32768) (32768) (163840) (966656) (32768) (16384) t_13 = true := combine_splitX3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitX2 t_10 t_13
private theorem c_14 : checkTwoVarTree true (327680) (884736) (65536) (32768) (163840) (966656) (32768) (16384) t_14 = true := combine_splitX2 (by decide) c_10 c_13
private def t_15 : TwoVarTree := .splitY2 t_9 t_14
private theorem c_15 : checkTwoVarTree true (327680) (851968) (65536) (65536) (163840) (966656) (32768) (16384) t_15 = true := combine_splitY2 (by decide) c_9 c_14
private def t_16 : TwoVarTree := .splitY3 t_8 t_15
private theorem c_16 : checkTwoVarTree true (327680) (851968) (65536) (65536) (163840) (950272) (32768) (32768) t_16 = true := combine_splitY3 (by decide) c_8 c_15
private def t_17 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leafQ3 6))) .skip) .skip)) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 4)) (.leafQ3 3))))
private theorem c_17 : checkTwoVarTree true (327680) (851968) (65536) (65536) (229376) (933888) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) .skip) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 4)) (.leafQ3 4))))
private theorem c_18 : checkTwoVarTree true (327680) (851968) (65536) (65536) (229376) (966656) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (327680) (851968) (65536) (65536) (229376) (950272) (32768) (32768) t_19 = true := combine_splitY3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitX3 t_16 t_19
private theorem c_20 : checkTwoVarTree true (327680) (851968) (65536) (65536) (196608) (950272) (65536) (32768) t_20 = true := combine_splitX3 (by decide) c_16 c_19
private def t_21 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨4,11⟩ ⟨204,24⟩ ⟨0,0⟩ 3)) (.leaf ⟨4,9⟩ ⟨192,24⟩ ⟨0,0⟩ 5)) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨5,11⟩ ⟨160,0⟩ ⟨15,-5⟩ 4))))))
private theorem c_21 : checkTwoVarTree true (425984) (802816) (32768) (16384) (163840) (933888) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨1,4⟩ ⟨76,18⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨1,2⟩ ⟨41,4⟩ ⟨0,0⟩ 4) (.leaf ⟨1,2⟩ ⟨64,-2⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨4,8⟩ ⟨180,20⟩ ⟨15,-2⟩ 4) (.leaf ⟨4,8⟩ ⟨200,4⟩ ⟨15,-5⟩ 3)))
private theorem c_22 : checkTwoVarTree true (409600) (835584) (16384) (16384) (147456) (933888) (16384) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨120,0⟩ ⟨15,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨31,-8⟩ 3))) (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨92,0⟩ ⟨15,-4⟩ 4) (.leafQ3 5)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨31,-8⟩ 3)))) (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨76,0⟩ ⟨15,-4⟩ 3)) .skip) (.splitY3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨58,0⟩ ⟨15,-4⟩ 3)) .skip)))
private theorem c_23 : checkTwoVarTree true (409600) (835584) (16384) (16384) (180224) (933888) (16384) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX3 t_22 t_23
private theorem c_24 : checkTwoVarTree true (409600) (835584) (16384) (16384) (163840) (933888) (32768) (16384) t_24 = true := combine_splitX3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨6,9⟩ ⟨200,-16⟩ ⟨12,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨184,-20⟩ ⟨10,-5⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨5,12⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨184,-20⟩ ⟨9,-4⟩ 3)) (.leaf ⟨0,7⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))
private theorem c_25 : checkTwoVarTree true (442368) (827392) (16384) (8192) (163840) (933888) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨11,-4⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 4)))
private theorem c_26 : checkTwoVarTree true (442368) (843776) (16384) (8192) (163840) (933888) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY2 t_25 t_26
private theorem c_27 : checkTwoVarTree true (442368) (835584) (16384) (16384) (163840) (933888) (32768) (16384) t_27 = true := combine_splitY2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitX2 t_24 t_27
private theorem c_28 : checkTwoVarTree true (425984) (835584) (32768) (16384) (163840) (933888) (32768) (16384) t_28 = true := combine_splitX2 (by decide) c_24 c_27
private def t_29 : TwoVarTree := .splitY2 t_21 t_28
private theorem c_29 : checkTwoVarTree true (425984) (819200) (32768) (32768) (163840) (933888) (32768) (16384) t_29 = true := combine_splitY2 (by decide) c_21 c_28
private def t_30 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨64,1⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨4,8⟩ ⟨184,18⟩ ⟨8,-3⟩ 4) (.leaf ⟨4,8⟩ ⟨184,16⟩ ⟨16,-5⟩ 3)))))) (.splitY2 .skip (.splitY3 (.splitX2 .skip (.splitY2 .skip (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨104,0⟩ ⟨14,-5⟩ 3)) (.splitY3 (.leaf ⟨0,0⟩ ⟨48,0⟩ ⟨10,-3⟩ 3) .skip)))) .skip)))
private theorem c_30 : checkTwoVarTree true (425984) (819200) (32768) (32768) (163840) (966656) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitY3 t_29 t_30
private theorem c_31 : checkTwoVarTree true (425984) (819200) (32768) (32768) (163840) (950272) (32768) (32768) t_31 = true := combine_splitY3 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨5,11⟩ ⟨192,16⟩ ⟨0,0⟩ 3)) (.leaf ⟨5,11⟩ ⟨176,16⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 .skip (.leaf ⟨5,11⟩ ⟨184,24⟩ ⟨0,0⟩ 4)) (.leaf ⟨5,11⟩ ⟨176,32⟩ ⟨0,0⟩ 5))) .skip)
private theorem c_32 : checkTwoVarTree true (475136) (794624) (16384) (8192) (163840) (950272) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨7,12⟩ ⟨176,0⟩ ⟨14,-6⟩ 6) (.leaf ⟨5,14⟩ ⟨204,44⟩ ⟨18,-3⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨5,11⟩ ⟨140,0⟩ ⟨14,-5⟩ 5) (.leaf ⟨5,13⟩ ⟨192,24⟩ ⟨22,-5⟩ 3)) (.leaf ⟨6,13⟩ ⟨184,24⟩ ⟨22,-5⟩ 4))) .skip)
private theorem c_33 : checkTwoVarTree true (475136) (811008) (16384) (8192) (163840) (950272) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (475136) (802816) (16384) (16384) (163840) (950272) (32768) (32768) t_34 = true := combine_splitY2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨8,12⟩ ⟨204,4⟩ ⟨6,-3⟩ 6) (.splitX2 (.leaf ⟨1,14⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨4,6⟩ ⟨88,0⟩ ⟨7,-3⟩ 3))) .skip)
private theorem c_35 : checkTwoVarTree true (507904) (794624) (16384) (8192) (163840) (950272) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨3,6⟩ ⟨96,8⟩ ⟨7,-3⟩ 3) (.leaf ⟨1,14⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨3,12⟩ ⟨196,56⟩ ⟨8,0⟩ 4)) (.splitY2 (.leaf ⟨3,12⟩ ⟨204,64⟩ ⟨8,0⟩ 3) (.leaf ⟨3,6⟩ ⟨112,8⟩ ⟨7,-3⟩ 3))) (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨3,6⟩ ⟨92,12⟩ ⟨11,-3⟩ 3) .skip) (.leaf ⟨3,6⟩ ⟨104,8⟩ ⟨9,-3⟩ 3)))))
private theorem c_36 : checkTwoVarTree true (507904) (811008) (16384) (8192) (163840) (950272) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitY2 t_35 t_36
private theorem c_37 : checkTwoVarTree true (507904) (802816) (16384) (16384) (163840) (950272) (32768) (32768) t_37 = true := combine_splitY2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .splitX2 t_34 t_37
private theorem c_38 : checkTwoVarTree true (491520) (802816) (32768) (16384) (163840) (950272) (32768) (32768) t_38 = true := combine_splitX2 (by decide) c_34 c_37
private def t_39 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,15⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-5⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨4,12⟩ ⟨212,-4⟩ ⟨13,-6⟩ 5)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,4⟩ ⟨7,-3⟩ 3) .skip) (.leaf ⟨2,6⟩ ⟨136,46⟩ ⟨7,-1⟩ 3))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨4,8⟩ ⟨176,20⟩ ⟨14,-3⟩ 4)))))
private theorem c_39 : checkTwoVarTree true (475136) (827392) (16384) (8192) (163840) (950272) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨14,-5⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨4,8⟩ ⟨200,16⟩ ⟨18,-5⟩ 5) (.leaf ⟨0,0⟩ ⟨160,12⟩ ⟨14,-5⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨2,10⟩ ⟨176,40⟩ ⟨24,-5⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 6))))
private theorem c_40 : checkTwoVarTree true (475136) (843776) (16384) (8192) (163840) (950272) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY2 t_39 t_40
private theorem c_41 : checkTwoVarTree true (475136) (835584) (16384) (16384) (163840) (950272) (32768) (32768) t_41 = true := combine_splitY2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 7) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 3)) (.splitX2 (.leaf ⟨4,8⟩ ⟨176,20⟩ ⟨16,-5⟩ 8) (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨7,-3⟩ 5))))
private theorem c_42 : checkTwoVarTree true (507904) (827392) (16384) (8192) (163840) (950272) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨7,-3⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨7,-3⟩ 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))
private theorem c_43 : checkTwoVarTree true (507904) (843776) (16384) (8192) (163840) (950272) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY2 t_42 t_43
private theorem c_44 : checkTwoVarTree true (507904) (835584) (16384) (16384) (163840) (950272) (32768) (32768) t_44 = true := combine_splitY2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitX2 t_41 t_44
private theorem c_45 : checkTwoVarTree true (491520) (835584) (32768) (16384) (163840) (950272) (32768) (32768) t_45 = true := combine_splitX2 (by decide) c_41 c_44
private def t_46 : TwoVarTree := .splitY2 t_38 t_45
private theorem c_46 : checkTwoVarTree true (491520) (819200) (32768) (32768) (163840) (950272) (32768) (32768) t_46 = true := combine_splitY2 (by decide) c_38 c_45
private def t_47 : TwoVarTree := .splitX2 t_31 t_46
private theorem c_47 : checkTwoVarTree true (458752) (819200) (65536) (32768) (163840) (950272) (32768) (32768) t_47 = true := combine_splitX2 (by decide) c_31 c_46
private def t_48 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨11,-4⟩ 5) (.leaf ⟨0,0⟩ ⟨184,-8⟩ ⟨11,-5⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨3,-2⟩ 3))
private theorem c_48 : checkTwoVarTree true (425984) (884736) (32768) (32768) (147456) (933888) (16384) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨15,-4⟩ 2) (.leaf ⟨0,0⟩ ⟨192,0⟩ ⟨11,-4⟩ 2)) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨11,-4⟩ 2)) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨7,-2⟩ 3)))
private theorem c_49 : checkTwoVarTree true (425984) (884736) (32768) (32768) (180224) (933888) (16384) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (425984) (884736) (32768) (32768) (163840) (933888) (32768) (16384) t_50 = true := combine_splitX3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨30,-9⟩ 4) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-2⟩ 5)) (.splitY3 (.leaf ⟨0,0⟩ ⟨88,0⟩ ⟨31,-9⟩ 4) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨55,-16⟩ 2)))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-5⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨11,-4⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)))
private theorem c_51 : checkTwoVarTree true (425984) (884736) (32768) (32768) (147456) (958464) (16384) (8192) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨40,0⟩ ⟨10,-3⟩ 3)) .skip) (.splitY3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨92,0⟩ ⟨30,-9⟩ 3)) .skip)) (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-5⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨15,-5⟩ 2)))
private theorem c_52 : checkTwoVarTree true (425984) (884736) (32768) (32768) (147456) (974848) (16384) (8192) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY3 t_51 t_52
private theorem c_53 : checkTwoVarTree true (425984) (884736) (32768) (32768) (147456) (966656) (16384) (16384) t_53 = true := combine_splitY3 (by decide) c_51 c_52
private def t_54 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨55,-15⟩ 4) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨15,-4⟩ 7)) (.leafQ3 5)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨31,-9⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨55,-16⟩ 4))) (.splitX2 (.leafQ3 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))
private theorem c_54 : checkTwoVarTree true (425984) (884736) (32768) (32768) (180224) (958464) (16384) (8192) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 4)) .skip) .skip) (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨32,0⟩ ⟨10,-3⟩ 5) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨28,0⟩ ⟨10,-3⟩ 2))) (.splitY3 (.leaf ⟨0,0⟩ ⟨132,0⟩ ⟨55,-16⟩ 4) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨116,0⟩ ⟨55,-16⟩ 2))))) (.splitX2 (.leafQ3 5) (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨13,-4⟩ 2)))
private theorem c_55 : checkTwoVarTree true (425984) (884736) (32768) (32768) (180224) (974848) (16384) (8192) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY3 t_54 t_55
private theorem c_56 : checkTwoVarTree true (425984) (884736) (32768) (32768) (180224) (966656) (16384) (16384) t_56 = true := combine_splitY3 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .splitX3 t_53 t_56
private theorem c_57 : checkTwoVarTree true (425984) (884736) (32768) (32768) (163840) (966656) (32768) (16384) t_57 = true := combine_splitX3 (by decide) c_53 c_56
private def t_58 : TwoVarTree := .splitY3 t_50 t_57
private theorem c_58 : checkTwoVarTree true (425984) (884736) (32768) (32768) (163840) (950272) (32768) (32768) t_58 = true := combine_splitY3 (by decide) c_50 c_57
private def t_59 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨7,-3⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-5⟩ 5))) (.leaf ⟨0,0⟩ ⟨192,-4⟩ ⟨7,-3⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨192,-4⟩ ⟨10,-5⟩ 6) (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨6,-3⟩ 2))) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨6,-3⟩ 2)))
private theorem c_59 : checkTwoVarTree true (491520) (884736) (32768) (32768) (163840) (950272) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX2 t_58 t_59
private theorem c_60 : checkTwoVarTree true (458752) (884736) (65536) (32768) (163840) (950272) (32768) (32768) t_60 = true := combine_splitX2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitY2 t_47 t_60
private theorem c_61 : checkTwoVarTree true (458752) (851968) (65536) (65536) (163840) (950272) (32768) (32768) t_61 = true := combine_splitY2 (by decide) c_47 c_60
private def t_62 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY2 .skip (.splitY3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨38,0⟩ ⟨7,-2⟩ 3)) .skip)) .skip))
private theorem c_62 : checkTwoVarTree true (425984) (802816) (32768) (16384) (212992) (925696) (16384) (8192) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 7) (.leaf ⟨1,12⟩ ⟨105,28⟩ ⟨88,0⟩ 4)) (.leafQ3 3)) (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨104,0⟩ ⟨30,-9⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨8,13⟩ ⟨128,0⟩ ⟨93,-24⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨55,-14⟩ 5))))
private theorem c_63 : checkTwoVarTree true (425984) (835584) (32768) (16384) (212992) (925696) (16384) (8192) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitY2 t_62 t_63
private theorem c_64 : checkTwoVarTree true (425984) (819200) (32768) (32768) (212992) (925696) (16384) (8192) t_64 = true := combine_splitY2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨55,-15⟩ 3)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨55,-15⟩ 3))) (.splitY3 (.leaf ⟨1,12⟩ ⟨136,39⟩ ⟨112,4⟩ 5) (.splitY2 .skip (.leafQ3 3))))))
private theorem c_65 : checkTwoVarTree true (425984) (819200) (32768) (32768) (212992) (942080) (16384) (8192) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitY3 t_64 t_65
private theorem c_66 : checkTwoVarTree true (425984) (819200) (32768) (32768) (212992) (933888) (16384) (16384) t_66 = true := combine_splitY3 (by decide) c_64 c_65
private def t_67 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 4) (.leafQ3 2)))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leafQ3 7) (.leafQ3 3)))))
private theorem c_67 : checkTwoVarTree true (425984) (819200) (32768) (32768) (245760) (933888) (16384) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitX3 t_66 t_67
private theorem c_68 : checkTwoVarTree true (425984) (819200) (32768) (32768) (229376) (933888) (32768) (16384) t_68 = true := combine_splitX3 (by decide) c_66 c_67
private def t_69 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨7,12⟩ ⟨176,0⟩ ⟨14,-5⟩ 7))) .skip) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,3⟩ ⟨64,2⟩ ⟨0,0⟩ 4) (.leaf ⟨3,6⟩ ⟨88,8⟩ ⟨13,-2⟩ 4)) (.splitY2 (.leaf ⟨6,13⟩ ⟨176,16⟩ ⟨24,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨14,-5⟩ 4))) (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨6,13⟩ ⟨124,12⟩ ⟨78,-13⟩ 3) (.leaf ⟨0,0⟩ ⟨36,0⟩ ⟨10,-3⟩ 5)) (.splitY3 (.leaf ⟨8,13⟩ ⟨92,0⟩ ⟨91,-25⟩ 3) .skip)) .skip)))
private theorem c_69 : checkTwoVarTree true (475136) (802816) (16384) (16384) (229376) (933888) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨6,12⟩ ⟨136,16⟩ ⟨26,-5⟩ 3) .skip) (.leaf ⟨6,12⟩ ⟨160,16⟩ ⟨22,-5⟩ 4)) (.leaf ⟨7,12⟩ ⟨156,8⟩ ⟨18,-5⟩ 4)) (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨34,0⟩ ⟨7,-2⟩ 3) .skip)) (.splitY2 (.leaf ⟨7,12⟩ ⟨144,8⟩ ⟨22,-5⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 6))))
private theorem c_70 : checkTwoVarTree true (507904) (794624) (16384) (8192) (229376) (933888) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 8) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY3 (.leaf ⟨8,13⟩ ⟨140,12⟩ ⟨46,-9⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨48,0⟩ ⟨10,-3⟩ 3) .skip)) (.leaf ⟨2,3⟩ ⟨32,0⟩ ⟨0,0⟩ 2)))
private theorem c_71 : checkTwoVarTree true (507904) (811008) (16384) (8192) (229376) (933888) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitY2 t_70 t_71
private theorem c_72 : checkTwoVarTree true (507904) (802816) (16384) (16384) (229376) (933888) (32768) (16384) t_72 = true := combine_splitY2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .splitX2 t_69 t_72
private theorem c_73 : checkTwoVarTree true (491520) (802816) (32768) (16384) (229376) (933888) (32768) (16384) t_73 = true := combine_splitX2 (by decide) c_69 c_72
private def t_74 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨11,-4⟩ 3) (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨66,0⟩ ⟨15,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨55,-16⟩ 4) (.splitY2 (.leaf ⟨0,0⟩ ⟨32,0⟩ ⟨10,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨55,-16⟩ 3))))) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨13,-5⟩ 3))
private theorem c_74 : checkTwoVarTree true (491520) (835584) (32768) (16384) (212992) (933888) (16384) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨11,-4⟩ 2)) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨8,13⟩ ⟨120,0⟩ ⟨92,-25⟩ 3) (.splitY2 .skip (.leafQ3 5))) (.leaf ⟨8,13⟩ ⟨96,8⟩ ⟨124,-24⟩ 6)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 3)))
private theorem c_75 : checkTwoVarTree true (491520) (835584) (32768) (16384) (245760) (933888) (16384) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX3 t_74 t_75
private theorem c_76 : checkTwoVarTree true (491520) (835584) (32768) (16384) (229376) (933888) (32768) (16384) t_76 = true := combine_splitX3 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .splitY2 t_73 t_76
private theorem c_77 : checkTwoVarTree true (491520) (819200) (32768) (32768) (229376) (933888) (32768) (16384) t_77 = true := combine_splitY2 (by decide) c_73 c_76
private def t_78 : TwoVarTree := .splitX2 t_68 t_77
private theorem c_78 : checkTwoVarTree true (458752) (819200) (65536) (32768) (229376) (933888) (32768) (16384) t_78 = true := combine_splitX2 (by decide) c_68 c_77
private def t_79 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨176,-4⟩ ⟨11,-4⟩ 2)) (.leafQ3 3)) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨15,-4⟩ 3)) (.leafQ3 3))) (.splitY3 (.leafQ3 4) (.leafQ3 5)))
private theorem c_79 : checkTwoVarTree true (425984) (884736) (32768) (32768) (229376) (933888) (32768) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨192,-24⟩ ⟨7,-4⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨3,-2⟩ 1)) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨11,-4⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨3,-2⟩ 2)))
private theorem c_80 : checkTwoVarTree true (491520) (884736) (32768) (32768) (212992) (933888) (16384) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨192,-28⟩ ⟨5,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2)) (.splitY2 (.splitX2 (.leafQ3 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leafQ3 4)))
private theorem c_81 : checkTwoVarTree true (491520) (884736) (32768) (32768) (245760) (933888) (16384) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX3 t_80 t_81
private theorem c_82 : checkTwoVarTree true (491520) (884736) (32768) (32768) (229376) (933888) (32768) (16384) t_82 = true := combine_splitX3 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .splitX2 t_79 t_82
private theorem c_83 : checkTwoVarTree true (458752) (884736) (65536) (32768) (229376) (933888) (32768) (16384) t_83 = true := combine_splitX2 (by decide) c_79 c_82
private def t_84 : TwoVarTree := .splitY2 t_78 t_83
private theorem c_84 : checkTwoVarTree true (458752) (851968) (65536) (65536) (229376) (933888) (32768) (16384) t_84 = true := combine_splitY2 (by decide) c_78 c_83
private def t_85 : TwoVarTree := .skip
private theorem c_85 : checkTwoVarTree true (425984) (819200) (32768) (32768) (229376) (966656) (32768) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨104,0⟩ ⟨14,-5⟩ 3) .skip))))) .skip)
private theorem c_86 : checkTwoVarTree true (491520) (802816) (32768) (16384) (229376) (966656) (32768) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨32,0⟩ ⟨10,-3⟩ 4)) (.splitY3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨104,0⟩ ⟨55,-16⟩ 3)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨27,-8⟩ 3)))) .skip)
private theorem c_87 : checkTwoVarTree true (475136) (835584) (16384) (16384) (212992) (966656) (16384) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨4,12⟩ ⟨184,36⟩ ⟨24,-5⟩ 8) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨14,-5⟩ 5)) (.splitY2 (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨14,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨14,-5⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨15,-5⟩ 5)))
private theorem c_88 : checkTwoVarTree true (507904) (835584) (16384) (16384) (212992) (966656) (16384) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitX2 t_87 t_88
private theorem c_89 : checkTwoVarTree true (491520) (835584) (32768) (16384) (212992) (966656) (16384) (16384) t_89 = true := combine_splitX2 (by decide) c_87 c_88
private def t_90 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨8,13⟩ ⟨112,0⟩ ⟨123,-33⟩ 3)) .skip) (.splitY3 (.leaf ⟨2,13⟩ ⟨112,31⟩ ⟨128,0⟩ 4) .skip)) (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨55,-17⟩ 5) (.splitY2 (.leaf ⟨0,0⟩ ⟨48,0⟩ ⟨15,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨55,-17⟩ 3))) (.splitY3 (.leaf ⟨7,14⟩ ⟨104,8⟩ ⟨111,-23⟩ 3) (.splitY2 .skip (.leaf ⟨8,13⟩ ⟨108,-4⟩ ⟨123,-43⟩ 3)))))
private theorem c_90 : checkTwoVarTree true (491520) (835584) (32768) (16384) (245760) (958464) (16384) (8192) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨116,0⟩ ⟨54,-17⟩ 3)) .skip) (.splitY3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨44,0⟩ ⟨27,-8⟩ 3)) .skip)))
private theorem c_91 : checkTwoVarTree true (491520) (835584) (32768) (16384) (245760) (974848) (16384) (8192) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitY3 t_90 t_91
private theorem c_92 : checkTwoVarTree true (491520) (835584) (32768) (16384) (245760) (966656) (16384) (16384) t_92 = true := combine_splitY3 (by decide) c_90 c_91
private def t_93 : TwoVarTree := .splitX3 t_89 t_92
private theorem c_93 : checkTwoVarTree true (491520) (835584) (32768) (16384) (229376) (966656) (32768) (16384) t_93 = true := combine_splitX3 (by decide) c_89 c_92
private def t_94 : TwoVarTree := .splitY2 t_86 t_93
private theorem c_94 : checkTwoVarTree true (491520) (819200) (32768) (32768) (229376) (966656) (32768) (16384) t_94 = true := combine_splitY2 (by decide) c_86 c_93
private def t_95 : TwoVarTree := .splitX2 t_85 t_94
private theorem c_95 : checkTwoVarTree true (458752) (819200) (65536) (32768) (229376) (966656) (32768) (16384) t_95 = true := combine_splitX2 (by decide) c_85 c_94
private def t_96 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨92,-25⟩ 5) (.leafQ3 3))) (.leafQ3 4)) (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨2,15⟩ ⟨147,43⟩ ⟨152,4⟩ 3) (.leaf ⟨2,15⟩ ⟨171,52⟩ ⟨136,2⟩ 4)) (.leafQ3 3))) (.leafQ3 5)))
private theorem c_96 : checkTwoVarTree true (425984) (884736) (32768) (32768) (212992) (966656) (16384) (16384) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitY3 (.leafQ3 6) (.splitY2 (.leafQ3 5) (.leafQ3 2)))
private theorem c_97 : checkTwoVarTree true (425984) (884736) (32768) (32768) (245760) (966656) (16384) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitX3 t_96 t_97
private theorem c_98 : checkTwoVarTree true (425984) (884736) (32768) (32768) (229376) (966656) (32768) (16384) t_98 = true := combine_splitX3 (by decide) c_96 c_97
private def t_99 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-4⟩ 2) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨13,-5⟩ 2)) (.leaf ⟨0,0⟩ ⟨192,-24⟩ ⟨3,-2⟩ 2)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨55,-17⟩ 6) (.splitY3 (.leaf ⟨0,0⟩ ⟨52,0⟩ ⟨46,-13⟩ 3) (.leaf ⟨2,15⟩ ⟨137,41⟩ ⟨160,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-5⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 8)))
private theorem c_99 : checkTwoVarTree true (491520) (884736) (32768) (32768) (212992) (966656) (16384) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨11,-4⟩ 2)) (.leafQ3 7)) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 2)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 3)) (.splitX2 (.leafQ3 2) (.leafQ3 5))))
private theorem c_100 : checkTwoVarTree true (491520) (884736) (32768) (32768) (245760) (966656) (16384) (16384) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitX3 t_99 t_100
private theorem c_101 : checkTwoVarTree true (491520) (884736) (32768) (32768) (229376) (966656) (32768) (16384) t_101 = true := combine_splitX3 (by decide) c_99 c_100
private def t_102 : TwoVarTree := .splitX2 t_98 t_101
private theorem c_102 : checkTwoVarTree true (458752) (884736) (65536) (32768) (229376) (966656) (32768) (16384) t_102 = true := combine_splitX2 (by decide) c_98 c_101
private def t_103 : TwoVarTree := .splitY2 t_95 t_102
private theorem c_103 : checkTwoVarTree true (458752) (851968) (65536) (65536) (229376) (966656) (32768) (16384) t_103 = true := combine_splitY2 (by decide) c_95 c_102
private def t_104 : TwoVarTree := .splitY3 t_84 t_103
private theorem c_104 : checkTwoVarTree true (458752) (851968) (65536) (65536) (229376) (950272) (32768) (32768) t_104 = true := combine_splitY3 (by decide) c_84 c_103
private def t_105 : TwoVarTree := .splitX3 t_61 t_104
private theorem c_105 : checkTwoVarTree true (458752) (851968) (65536) (65536) (196608) (950272) (65536) (32768) t_105 = true := combine_splitX3 (by decide) c_61 c_104
private def t_106 : TwoVarTree := .splitX2 t_20 t_105
private theorem c_106 : checkTwoVarTree true (393216) (851968) (131072) (65536) (196608) (950272) (65536) (32768) t_106 = true := combine_splitX2 (by decide) c_20 c_105
private def t_107 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.splitY2 (.leafQ3 4) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨3,-1⟩ 2)) (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-20⟩ ⟨3,-1⟩ 2) (.leafQ3 2)))) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨1,-1⟩ 2)))
private theorem c_107 : checkTwoVarTree true (327680) (983040) (65536) (65536) (163840) (933888) (32768) (16384) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 4)) (.leafQ3 3))) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨192,-16⟩ ⟨5,-2⟩ 2) .skip) (.leaf ⟨0,0⟩ ⟨200,-20⟩ ⟨3,-1⟩ 2)))
private theorem c_108 : checkTwoVarTree true (327680) (983040) (65536) (65536) (163840) (966656) (32768) (16384) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitY3 t_107 t_108
private theorem c_109 : checkTwoVarTree true (327680) (983040) (65536) (65536) (163840) (950272) (32768) (32768) t_109 = true := combine_splitY3 (by decide) c_107 c_108
private def t_110 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 5) (.leafQ3 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨3,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨1,0⟩ 2)))
private theorem c_110 : checkTwoVarTree true (327680) (983040) (65536) (65536) (229376) (933888) (32768) (16384) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitY2 (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨1,0⟩ 2) .skip)))
private theorem c_111 : checkTwoVarTree true (327680) (983040) (65536) (65536) (229376) (966656) (32768) (16384) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := .splitY3 t_110 t_111
private theorem c_112 : checkTwoVarTree true (327680) (983040) (65536) (65536) (229376) (950272) (32768) (32768) t_112 = true := combine_splitY3 (by decide) c_110 c_111
private def t_113 : TwoVarTree := .splitX3 t_109 t_112
private theorem c_113 : checkTwoVarTree true (327680) (983040) (65536) (65536) (196608) (950272) (65536) (32768) t_113 = true := combine_splitX3 (by decide) c_109 c_112
private def t_114 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 1)) (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2) (.splitY2 (.leaf ⟨0,0⟩ ⟨192,-24⟩ ⟨5,-2⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 3) (.splitY2 (.leafQ3 6) (.leafQ3 2)))))
private theorem c_114 : checkTwoVarTree true (425984) (950272) (32768) (32768) (163840) (950272) (32768) (32768) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := (.splitY2 (.leaf ⟨0,0⟩ ⟨204,-16⟩ ⟨1,-1⟩ 3) .skip)
private theorem c_115 : checkTwoVarTree true (491520) (950272) (32768) (32768) (163840) (950272) (32768) (32768) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := .splitX2 t_114 t_115
private theorem c_116 : checkTwoVarTree true (458752) (950272) (65536) (32768) (163840) (950272) (32768) (32768) t_116 = true := combine_splitX2 (by decide) c_114 c_115
private def t_117 : TwoVarTree := (.splitY3 (.splitX2 (.splitY2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.leaf ⟨0,0⟩ ⟨200,-20⟩ ⟨3,-1⟩ 2)) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 3)) (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2) (.leafQ3 3)) .skip)))
private theorem c_117 : checkTwoVarTree true (458752) (950272) (65536) (32768) (229376) (950272) (32768) (32768) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := .splitX3 t_116 t_117
private theorem c_118 : checkTwoVarTree true (458752) (950272) (65536) (32768) (196608) (950272) (65536) (32768) t_118 = true := combine_splitX3 (by decide) c_116 c_117
private def t_119 : TwoVarTree := .skip
private theorem c_119 : checkTwoVarTree true (458752) (1015808) (65536) (32768) (196608) (950272) (65536) (32768) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := .splitY2 t_118 t_119
private theorem c_120 : checkTwoVarTree true (458752) (983040) (65536) (65536) (196608) (950272) (65536) (32768) t_120 = true := combine_splitY2 (by decide) c_118 c_119
private def t_121 : TwoVarTree := .splitX2 t_113 t_120
private theorem c_121 : checkTwoVarTree true (393216) (983040) (131072) (65536) (196608) (950272) (65536) (32768) t_121 = true := combine_splitX2 (by decide) c_113 c_120
private def t_122 : TwoVarTree := .splitY2 t_106 t_121
private theorem c_122 : checkTwoVarTree true (393216) (917504) (131072) (131072) (196608) (950272) (65536) (32768) t_122 = true := combine_splitY2 (by decide) c_106 c_121

def s3_tree_339 : TwoVarTree := t_122
theorem s3_cert_339 : checkTwoVarTree true (393216) (917504) (131072) (131072) (196608) (950272) (65536) (32768) s3_tree_339 = true := c_122

end DualSmale
