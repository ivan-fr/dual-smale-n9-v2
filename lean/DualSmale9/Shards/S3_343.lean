import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2)))) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) (.leafQ3 2)))))
private theorem c_0 : checkTwoVarTree true (65536) (851968) (65536) (65536) (425984) (819200) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) .skip))) .skip)
private theorem c_1 : checkTwoVarTree true (65536) (851968) (65536) (65536) (491520) (819200) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX3 t_0 t_1
private theorem c_2 : checkTwoVarTree true (65536) (851968) (65536) (65536) (458752) (819200) (65536) (32768) t_2 = true := combine_splitX3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 2) .skip) .skip)) (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.leafQ3 3) (.leafQ3 2)))))
private theorem c_3 : checkTwoVarTree true (196608) (851968) (65536) (65536) (425984) (802816) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_4 : checkTwoVarTree true (196608) (851968) (65536) (65536) (425984) (835584) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (196608) (851968) (65536) (65536) (425984) (819200) (32768) (32768) t_5 = true := combine_splitY3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 4) (.leafQ3 3)))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leafQ3 2) .skip))))
private theorem c_6 : checkTwoVarTree true (196608) (851968) (65536) (65536) (491520) (819200) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX3 t_5 t_6
private theorem c_7 : checkTwoVarTree true (196608) (851968) (65536) (65536) (458752) (819200) (65536) (32768) t_7 = true := combine_splitX3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitX2 t_2 t_7
private theorem c_8 : checkTwoVarTree true (131072) (851968) (131072) (65536) (458752) (819200) (65536) (32768) t_8 = true := combine_splitX2 (by decide) c_2 c_7
private def t_9 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 5) (.leafQ3 3)))
private theorem c_9 : checkTwoVarTree true (65536) (950272) (65536) (32768) (425984) (802816) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 6) (.leafQ3 3)) (.splitX3 (.splitY2 (.leafQ3 3) (.leaf ⟨0,7⟩ ⟨58,-4⟩ ⟨0,0⟩ 3)) (.splitY3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_10 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (425984) (802816) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (65536) (983040) (65536) (65536) (425984) (802816) (32768) (16384) t_11 = true := combine_splitY2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_12 : checkTwoVarTree true (65536) (983040) (65536) (65536) (425984) (835584) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY3 t_11 t_12
private theorem c_13 : checkTwoVarTree true (65536) (983040) (65536) (65536) (425984) (819200) (32768) (32768) t_13 = true := combine_splitY3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_14 : checkTwoVarTree true (65536) (983040) (65536) (65536) (491520) (802816) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_15 : checkTwoVarTree true (65536) (983040) (65536) (65536) (491520) (835584) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY3 t_14 t_15
private theorem c_16 : checkTwoVarTree true (65536) (983040) (65536) (65536) (491520) (819200) (32768) (32768) t_16 = true := combine_splitY3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitX3 t_13 t_16
private theorem c_17 : checkTwoVarTree true (65536) (983040) (65536) (65536) (458752) (819200) (65536) (32768) t_17 = true := combine_splitX3 (by decide) c_13 c_16
private def t_18 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_18 : checkTwoVarTree true (163840) (950272) (32768) (32768) (425984) (802816) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leaf ⟨0,8⟩ ⟨200,28⟩ ⟨3,2⟩ 6)) (.splitY3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_19 : checkTwoVarTree true (229376) (950272) (32768) (32768) (425984) (802816) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (196608) (950272) (65536) (32768) (425984) (802816) (32768) (16384) t_20 = true := combine_splitX2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,13⟩ ⟨118,0⟩ ⟨0,0⟩ 2) (.leafQ3 2)) (.leaf ⟨1,13⟩ ⟨124,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,14⟩ ⟨184,0⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨4,15⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨212,24⟩ ⟨3,2⟩ 2)))
private theorem c_21 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (425984) (802816) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (196608) (983040) (65536) (65536) (425984) (802816) (32768) (16384) t_22 = true := combine_splitY2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 6)))
private theorem c_23 : checkTwoVarTree true (196608) (950272) (65536) (32768) (425984) (835584) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leafQ3 2) (.leaf ⟨0,1⟩ ⟨32,0⟩ ⟨0,0⟩ 3)) (.leafQ3 4)) (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨17,2⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨200,28⟩ ⟨3,2⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,28⟩ ⟨3,2⟩ 4)))
private theorem c_24 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (425984) (835584) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (196608) (983040) (65536) (65536) (425984) (835584) (32768) (16384) t_25 = true := combine_splitY2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitY3 t_22 t_25
private theorem c_26 : checkTwoVarTree true (196608) (983040) (65536) (65536) (425984) (819200) (32768) (32768) t_26 = true := combine_splitY3 (by decide) c_22 c_25
private def t_27 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_27 : checkTwoVarTree true (196608) (950272) (65536) (32768) (491520) (802816) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 4)) (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨1,13⟩ ⟨108,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,2⟩ ⟨29,4⟩ ⟨0,0⟩ 2)) (.leafQ3 3)) (.splitX2 (.leaf ⟨1,14⟩ ⟨128,4⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨13,2⟩ ⟨0,0⟩ 3))))
private theorem c_28 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (491520) (802816) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitY2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (196608) (983040) (65536) (65536) (491520) (802816) (32768) (16384) t_29 = true := combine_splitY2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_30 : checkTwoVarTree true (196608) (950272) (65536) (32768) (491520) (835584) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_31 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (491520) (835584) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (196608) (983040) (65536) (65536) (491520) (835584) (32768) (16384) t_32 = true := combine_splitY2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitY3 t_29 t_32
private theorem c_33 : checkTwoVarTree true (196608) (983040) (65536) (65536) (491520) (819200) (32768) (32768) t_33 = true := combine_splitY3 (by decide) c_29 c_32
private def t_34 : TwoVarTree := .splitX3 t_26 t_33
private theorem c_34 : checkTwoVarTree true (196608) (983040) (65536) (65536) (458752) (819200) (65536) (32768) t_34 = true := combine_splitX3 (by decide) c_26 c_33
private def t_35 : TwoVarTree := .splitX2 t_17 t_34
private theorem c_35 : checkTwoVarTree true (131072) (983040) (131072) (65536) (458752) (819200) (65536) (32768) t_35 = true := combine_splitX2 (by decide) c_17 c_34
private def t_36 : TwoVarTree := .splitY2 t_8 t_35
private theorem c_36 : checkTwoVarTree true (131072) (917504) (131072) (131072) (458752) (819200) (65536) (32768) t_36 = true := combine_splitY2 (by decide) c_8 c_35
private def t_37 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) .skip) .skip))
private theorem c_37 : checkTwoVarTree true (131072) (851968) (131072) (65536) (458752) (884736) (65536) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_38 : checkTwoVarTree true (65536) (983040) (65536) (65536) (425984) (868352) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_39 : checkTwoVarTree true (65536) (983040) (65536) (65536) (425984) (901120) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY3 t_38 t_39
private theorem c_40 : checkTwoVarTree true (65536) (983040) (65536) (65536) (425984) (884736) (32768) (32768) t_40 = true := combine_splitY3 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_41 : checkTwoVarTree true (65536) (983040) (65536) (65536) (491520) (868352) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY2 .skip (.splitX2 (.leafQ3 3) (.leafQ3 5)))
private theorem c_42 : checkTwoVarTree true (65536) (983040) (65536) (65536) (491520) (901120) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitY3 t_41 t_42
private theorem c_43 : checkTwoVarTree true (65536) (983040) (65536) (65536) (491520) (884736) (32768) (32768) t_43 = true := combine_splitY3 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitX3 t_40 t_43
private theorem c_44 : checkTwoVarTree true (65536) (983040) (65536) (65536) (458752) (884736) (65536) (32768) t_44 = true := combine_splitX3 (by decide) c_40 c_43
private def t_45 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_45 : checkTwoVarTree true (196608) (950272) (65536) (32768) (425984) (868352) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY2 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨200,16⟩ ⟨3,1⟩ 2)) (.leafQ3 3)))
private theorem c_46 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (425984) (868352) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY2 t_45 t_46
private theorem c_47 : checkTwoVarTree true (196608) (983040) (65536) (65536) (425984) (868352) (32768) (16384) t_47 = true := combine_splitY2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_48 : checkTwoVarTree true (196608) (983040) (65536) (65536) (425984) (901120) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitY3 t_47 t_48
private theorem c_49 : checkTwoVarTree true (196608) (983040) (65536) (65536) (425984) (884736) (32768) (32768) t_49 = true := combine_splitY3 (by decide) c_47 c_48
private def t_50 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_50 : checkTwoVarTree true (196608) (983040) (65536) (65536) (491520) (868352) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 6) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_51 : checkTwoVarTree true (196608) (983040) (65536) (65536) (491520) (901120) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitY3 t_50 t_51
private theorem c_52 : checkTwoVarTree true (196608) (983040) (65536) (65536) (491520) (884736) (32768) (32768) t_52 = true := combine_splitY3 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitX3 t_49 t_52
private theorem c_53 : checkTwoVarTree true (196608) (983040) (65536) (65536) (458752) (884736) (65536) (32768) t_53 = true := combine_splitX3 (by decide) c_49 c_52
private def t_54 : TwoVarTree := .splitX2 t_44 t_53
private theorem c_54 : checkTwoVarTree true (131072) (983040) (131072) (65536) (458752) (884736) (65536) (32768) t_54 = true := combine_splitX2 (by decide) c_44 c_53
private def t_55 : TwoVarTree := .splitY2 t_37 t_54
private theorem c_55 : checkTwoVarTree true (131072) (917504) (131072) (131072) (458752) (884736) (65536) (32768) t_55 = true := combine_splitY2 (by decide) c_37 c_54
private def t_56 : TwoVarTree := .splitY3 t_36 t_55
private theorem c_56 : checkTwoVarTree true (131072) (917504) (131072) (131072) (458752) (851968) (65536) (65536) t_56 = true := combine_splitY3 (by decide) c_36 c_55

def s3_tree_343 : TwoVarTree := t_56
theorem s3_cert_343 : checkTwoVarTree true (131072) (917504) (131072) (131072) (458752) (851968) (65536) (65536) s3_tree_343 = true := c_56

end DualSmale
