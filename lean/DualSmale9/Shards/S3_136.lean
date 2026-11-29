import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (-393216) (589824) (131072) (65536) (327680) (819200) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_1 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (294912) (802816) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨3,-128⟩ 2) (.splitY3 (.leaf ⟨11,65⟩ ⟨0,0⟩ ⟨146,-16⟩ 3) (.splitY2 .skip (.leaf ⟨2,8⟩ ⟨-1,-3⟩ ⟨218,-6⟩ 4)))) .skip)
private theorem c_2 : checkTwoVarTree true (-458752) (688128) (65536) (32768) (294912) (835584) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨3,-128⟩ 3) (.splitY3 (.leaf ⟨5,33⟩ ⟨0,0⟩ ⟨92,-8⟩ 4) (.leafQ3 5))) (.splitX3 (.splitY3 (.leaf ⟨2,33⟩ ⟨0,0⟩ ⟨92,0⟩ 3) (.leafQ3 5)) (.splitY3 (.leaf ⟨7,46⟩ ⟨0,0⟩ ⟨134,-12⟩ 4) (.leafQ3 5))))
private theorem c_3 : checkTwoVarTree true (-458752) (753664) (65536) (32768) (294912) (835584) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (294912) (835584) (32768) (16384) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitY3 t_1 t_4
private theorem c_5 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (294912) (819200) (32768) (32768) t_5 = true := combine_splitY3 (by decide) c_1 c_4
private def t_6 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨11,93⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨0,95⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) .skip)
private theorem c_6 : checkTwoVarTree true (-458752) (688128) (65536) (32768) (360448) (802816) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨17,-127⟩ 2) (.splitY3 (.leaf ⟨48,0⟩ ⟨0,0⟩ ⟨20,-111⟩ 4) (.leaf ⟨7,32⟩ ⟨0,0⟩ ⟨88,-12⟩ 5))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨19,-127⟩ 2) (.splitY3 (.leaf ⟨16,63⟩ ⟨0,0⟩ ⟨156,-12⟩ 4) (.splitY2 (.splitX2 (.leaf ⟨6,8⟩ ⟨-1,-3⟩ ⟨204,-68⟩ 3) .skip) (.leaf ⟨9,39⟩ ⟨0,0⟩ ⟨120,-16⟩ 4)))))
private theorem c_7 : checkTwoVarTree true (-458752) (753664) (65536) (32768) (360448) (802816) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (360448) (802816) (32768) (16384) t_8 = true := combine_splitY2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨5,64⟩ ⟨0,0⟩ ⟨150,0⟩ 4) .skip) .skip) .skip)
private theorem c_9 : checkTwoVarTree true (-458752) (688128) (65536) (32768) (360448) (835584) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨5,50⟩ ⟨0,0⟩ ⟨142,-8⟩ 3) (.leaf ⟨3,10⟩ ⟨1,-5⟩ ⟨212,-20⟩ 3)) (.leafQ3 5)) (.splitY3 (.splitY2 (.leaf ⟨8,39⟩ ⟨0,0⟩ ⟨120,-16⟩ 4) (.leafQ3 3)) (.leafQ3 4)))
private theorem c_10 : checkTwoVarTree true (-491520) (753664) (32768) (32768) (360448) (835584) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,10⟩ ⟨0,0⟩ ⟨32,0⟩ 5) (.leafQ3 3)) (.leafQ3 5)) (.splitY3 (.splitY2 .skip (.leafQ3 3)) (.leafQ3 4)))
private theorem c_11 : checkTwoVarTree true (-425984) (753664) (32768) (32768) (360448) (835584) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (-458752) (753664) (65536) (32768) (360448) (835584) (32768) (16384) t_12 = true := combine_splitX2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitY2 t_9 t_12
private theorem c_13 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (360448) (835584) (32768) (16384) t_13 = true := combine_splitY2 (by decide) c_9 c_12
private def t_14 : TwoVarTree := .splitY3 t_8 t_13
private theorem c_14 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (360448) (819200) (32768) (32768) t_14 = true := combine_splitY3 (by decide) c_8 c_13
private def t_15 : TwoVarTree := .splitX3 t_5 t_14
private theorem c_15 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (327680) (819200) (65536) (32768) t_15 = true := combine_splitX3 (by decide) c_5 c_14
private def t_16 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨7,-128⟩ 7) (.splitY3 (.leaf ⟨7,40⟩ ⟨0,0⟩ ⟨122,-16⟩ 4) .skip)) .skip))) (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-3,-64⟩ 2) (.splitY3 (.leaf ⟨1,63⟩ ⟨0,0⟩ ⟨160,22⟩ 4) .skip)) .skip)) .skip))
private theorem c_16 : checkTwoVarTree true (-327680) (720896) (65536) (65536) (327680) (819200) (65536) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (-393216) (720896) (131072) (65536) (327680) (819200) (65536) (32768) t_17 = true := combine_splitX2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitY2 t_0 t_17
private theorem c_18 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (327680) (819200) (65536) (32768) t_18 = true := combine_splitY2 (by decide) c_0 c_17
private def t_19 : TwoVarTree := .skip
private theorem c_19 : checkTwoVarTree true (-393216) (589824) (131072) (65536) (327680) (884736) (65536) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,40⟩ ⟨0,0⟩ ⟨128,0⟩ 6) .skip) .skip) .skip) (.splitX2 (.splitX3 (.leafQ3 5) (.leafQ3 6)) (.splitX3 (.leafQ3 6) (.leafQ3 7)))) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) .skip)))
private theorem c_20 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (294912) (884736) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 5) (.leafQ3 4)) .skip)) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) .skip) .skip)))
private theorem c_21 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (360448) (884736) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (327680) (884736) (65536) (32768) t_22 = true := combine_splitX3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .skip
private theorem c_23 : checkTwoVarTree true (-327680) (720896) (65536) (65536) (327680) (884736) (65536) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (-393216) (720896) (131072) (65536) (327680) (884736) (65536) (32768) t_24 = true := combine_splitX2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitY2 t_19 t_24
private theorem c_25 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (327680) (884736) (65536) (32768) t_25 = true := combine_splitY2 (by decide) c_19 c_24
private def t_26 : TwoVarTree := .splitY3 t_18 t_25
private theorem c_26 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (327680) (851968) (65536) (65536) t_26 = true := combine_splitY3 (by decide) c_18 c_25
private def t_27 : TwoVarTree := .skip
private theorem c_27 : checkTwoVarTree true (-393216) (589824) (131072) (65536) (458752) (819200) (65536) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨5,31⟩ ⟨0,0⟩ ⟨64,0⟩ 3) .skip) .skip) .skip)
private theorem c_28 : checkTwoVarTree true (-458752) (688128) (65536) (32768) (425984) (802816) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨9,51⟩ ⟨0,0⟩ ⟨134,-8⟩ 5) (.splitY2 (.leaf ⟨5,23⟩ ⟨1,-1⟩ ⟨144,0⟩ 7) (.leafQ3 4))) (.splitY3 (.splitY2 (.leaf ⟨9,18⟩ ⟨1,-3⟩ ⟨158,-22⟩ 2) (.leaf ⟨3,9⟩ ⟨1,-2⟩ ⟨200,24⟩ 6)) (.splitY2 (.splitX2 (.leaf ⟨1,3⟩ ⟨0,-1⟩ ⟨106,16⟩ 4) .skip) (.leaf ⟨2,7⟩ ⟨1,-2⟩ ⟨212,32⟩ 6))))
private theorem c_29 : checkTwoVarTree true (-491520) (753664) (32768) (32768) (425984) (802816) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨11,48⟩ ⟨0,0⟩ ⟨132,-16⟩ 7) (.splitY2 .skip (.leafQ3 4))) (.splitY3 (.splitY2 .skip (.leaf ⟨11,38⟩ ⟨0,0⟩ ⟨120,-24⟩ 7)) (.splitY2 .skip (.leafQ3 3))))
private theorem c_30 : checkTwoVarTree true (-425984) (753664) (32768) (32768) (425984) (802816) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX2 t_29 t_30
private theorem c_31 : checkTwoVarTree true (-458752) (753664) (65536) (32768) (425984) (802816) (32768) (16384) t_31 = true := combine_splitX2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := .splitY2 t_28 t_31
private theorem c_32 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (425984) (802816) (32768) (16384) t_32 = true := combine_splitY2 (by decide) c_28 c_31
private def t_33 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 3)) (.splitY3 (.leafQ3 5) (.leafQ3 3))) (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 3)) .skip) .skip)))
private theorem c_33 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (425984) (835584) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (425984) (819200) (32768) (32768) t_34 = true := combine_splitY3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨3,7⟩ ⟨0,-1⟩ ⟨134,-8⟩ 4) .skip) (.leafQ3 4)) (.splitY2 .skip (.leaf ⟨4,9⟩ ⟨1,-2⟩ ⟨154,-2⟩ 2))) (.splitY3 (.splitY2 .skip (.leaf ⟨3,4⟩ ⟨0,-1⟩ ⟨140,-16⟩ 6)) (.leafQ3 3))) (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 4)) .skip) .skip))) (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) .skip) .skip) .skip)))
private theorem c_35 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (491520) (819200) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX3 t_34 t_35
private theorem c_36 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (458752) (819200) (65536) (32768) t_36 = true := combine_splitX3 (by decide) c_34 c_35
private def t_37 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨3,16⟩ ⟨0,0⟩ ⟨32,0⟩ 3) .skip) .skip) .skip)) .skip) .skip)
private theorem c_37 : checkTwoVarTree true (-327680) (720896) (65536) (65536) (458752) (819200) (65536) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (-393216) (720896) (131072) (65536) (458752) (819200) (65536) (32768) t_38 = true := combine_splitX2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitY2 t_27 t_38
private theorem c_39 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (458752) (819200) (65536) (32768) t_39 = true := combine_splitY2 (by decide) c_27 c_38
private def t_40 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 4) .skip) .skip)) .skip) .skip) .skip))
private theorem c_40 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (458752) (884736) (65536) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY3 t_39 t_40
private theorem c_41 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (458752) (851968) (65536) (65536) t_41 = true := combine_splitY3 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .splitX3 t_26 t_41
private theorem c_42 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (393216) (851968) (131072) (65536) t_42 = true := combine_splitX3 (by decide) c_26 c_41
private def t_43 : TwoVarTree := .skip
private theorem c_43 : checkTwoVarTree true (-131072) (655360) (131072) (131072) (393216) (851968) (131072) (65536) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX2 t_42 t_43
private theorem c_44 : checkTwoVarTree true (-262144) (655360) (262144) (131072) (393216) (851968) (131072) (65536) t_44 = true := combine_splitX2 (by decide) c_42 c_43

def s3_tree_136 : TwoVarTree := t_44
theorem s3_cert_136 : checkTwoVarTree true (-262144) (655360) (262144) (131072) (393216) (851968) (131072) (65536) s3_tree_136 = true := c_44

end DualSmale
