import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-753664) (688128) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (-196608) (819200) (65536) (32768) (-688128) (688128) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨212,-32⟩ ⟨1,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨138,-32⟩ ⟨1,-7⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨68,-7⟩ ⟨0,-2⟩ 5) .skip) (.leaf ⟨0,0⟩ ⟨212,-36⟩ ⟨-1,-3⟩ 3))) (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨188,76⟩ ⟨7,-11⟩ 7) .skip)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨51,19⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨18,0⟩ ⟨0,-1⟩ 4)))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨192,-60⟩ ⟨1,-8⟩ 3) .skip)) .skip))))
private theorem c_2 : checkTwoVarTree true (-229376) (884736) (32768) (32768) (-688128) (688128) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨128,-18⟩ ⟨0,-9⟩ 5) (.splitY2 (.leaf ⟨0,0⟩ ⟨32,-1⟩ ⟨1,-3⟩ 5) (.leaf ⟨0,0⟩ ⟨67,-3⟩ ⟨1,-3⟩ 3)))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨176,36⟩ ⟨3,-8⟩ 3) (.leaf ⟨1,1⟩ ⟨168,20⟩ ⟨2,-8⟩ 3)))))) .skip)
private theorem c_3 : checkTwoVarTree true (-163840) (884736) (32768) (32768) (-688128) (688128) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-196608) (884736) (65536) (32768) (-688128) (688128) (32768) (32768) t_4 = true := combine_splitX2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitY2 t_1 t_4
private theorem c_5 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-688128) (688128) (32768) (32768) t_5 = true := combine_splitY2 (by decide) c_1 c_4
private def t_6 : TwoVarTree := .splitX3 t_0 t_5
private theorem c_6 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-720896) (688128) (65536) (32768) t_6 = true := combine_splitX3 (by decide) c_0 c_5
private def t_7 : TwoVarTree := .skip
private theorem c_7 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-720896) (753664) (65536) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-720896) (720896) (65536) (65536) t_8 = true := combine_splitY3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨142,34⟩ ⟨4,-7⟩ 4) .skip)) .skip))) .skip) .skip))) .skip)
private theorem c_9 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-720896) (720896) (65536) (65536) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (-720896) (720896) (65536) (65536) t_10 = true := combine_splitX2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) .skip)) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨218,-16⟩ ⟨4,-12⟩ 6) .skip))) .skip))
private theorem c_11 : checkTwoVarTree true (-229376) (933888) (32768) (16384) (-753664) (688128) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨1,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨200,72⟩ ⟨3,-3⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨214,60⟩ ⟨2,-3⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨150,-46⟩ ⟨-1,-5⟩ 6) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))))
private theorem c_12 : checkTwoVarTree true (-245760) (933888) (16384) (16384) (-688128) (688128) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨77,-3⟩ ⟨2,-4⟩ 3) (.leaf ⟨1,1⟩ ⟨180,-32⟩ ⟨0,-8⟩ 6)) (.leaf ⟨0,0⟩ ⟨184,80⟩ ⟨3,-5⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨184,76⟩ ⟨5,-9⟩ 3))))
private theorem c_13 : checkTwoVarTree true (-212992) (925696) (16384) (8192) (-688128) (688128) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨174,88⟩ ⟨5,-6⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨4,-11⟩ 4) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨204,72⟩ ⟨1,-2⟩ 3)))
private theorem c_14 : checkTwoVarTree true (-212992) (942080) (16384) (8192) (-688128) (688128) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (-212992) (933888) (16384) (16384) (-688128) (688128) (32768) (32768) t_15 = true := combine_splitY2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitX2 t_12 t_15
private theorem c_16 : checkTwoVarTree true (-229376) (933888) (32768) (16384) (-688128) (688128) (32768) (32768) t_16 = true := combine_splitX2 (by decide) c_12 c_15
private def t_17 : TwoVarTree := .splitX3 t_11 t_16
private theorem c_17 : checkTwoVarTree true (-229376) (933888) (32768) (16384) (-720896) (688128) (65536) (32768) t_17 = true := combine_splitX3 (by decide) c_11 c_16
private def t_18 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨184,76⟩ ⟨2,-1⟩ 3)) .skip)) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) .skip)) .skip))))
private theorem c_18 : checkTwoVarTree true (-229376) (933888) (32768) (16384) (-720896) (753664) (65536) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (-229376) (933888) (32768) (16384) (-720896) (720896) (65536) (65536) t_19 = true := combine_splitY3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨122,-2⟩ ⟨9,-16⟩ 7) .skip) (.leaf ⟨0,0⟩ ⟨45,2⟩ ⟨1,-1⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨168,16⟩ ⟨5,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨116,-16⟩ ⟨4,-11⟩ 4)))) (.splitY3 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨88,19⟩ ⟨2,-2⟩ 3))))
private theorem c_20 : checkTwoVarTree true (-245760) (966656) (16384) (16384) (-753664) (688128) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) .skip) (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨0,0⟩ ⟨50,4⟩ ⟨1,-1⟩ 3)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_21 : checkTwoVarTree true (-212992) (966656) (16384) (16384) (-753664) (688128) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-229376) (966656) (32768) (16384) (-753664) (688128) (32768) (32768) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨204,52⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨212,80⟩ ⟨2,-1⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨214,78⟩ ⟨3,-4⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨178,76⟩ ⟨3,-7⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨204,76⟩ ⟨1,-1⟩ 3)))
private theorem c_23 : checkTwoVarTree true (-229376) (966656) (32768) (16384) (-688128) (688128) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX3 t_22 t_23
private theorem c_24 : checkTwoVarTree true (-229376) (966656) (32768) (16384) (-720896) (688128) (65536) (32768) t_24 = true := combine_splitX3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .skip
private theorem c_25 : checkTwoVarTree true (-229376) (966656) (32768) (16384) (-753664) (753664) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨68,-12⟩ ⟨0,-1⟩ 6) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨208,4⟩ ⟨2,-3⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨200,64⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨212,-60⟩ ⟨1,-2⟩ 3)))
private theorem c_26 : checkTwoVarTree true (-245760) (966656) (16384) (16384) (-688128) (753664) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨204,-12⟩ ⟨0,-1⟩ 3)) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨68,24⟩ ⟨1,-2⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨148,10⟩ ⟨1,-1⟩ 3))))
private theorem c_27 : checkTwoVarTree true (-212992) (966656) (16384) (16384) (-688128) (753664) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (-229376) (966656) (32768) (16384) (-688128) (753664) (32768) (32768) t_28 = true := combine_splitX2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitX3 t_25 t_28
private theorem c_29 : checkTwoVarTree true (-229376) (966656) (32768) (16384) (-720896) (753664) (65536) (32768) t_29 = true := combine_splitX3 (by decide) c_25 c_28
private def t_30 : TwoVarTree := .splitY3 t_24 t_29
private theorem c_30 : checkTwoVarTree true (-229376) (966656) (32768) (16384) (-720896) (720896) (65536) (65536) t_30 = true := combine_splitY3 (by decide) c_24 c_29
private def t_31 : TwoVarTree := .splitY2 t_19 t_30
private theorem c_31 : checkTwoVarTree true (-229376) (950272) (32768) (32768) (-720896) (720896) (65536) (65536) t_31 = true := combine_splitY2 (by decide) c_19 c_30
private def t_32 : TwoVarTree := .skip
private theorem c_32 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-753664) (688128) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨168,16⟩ ⟨3,-7⟩ 3) (.leaf ⟨1,1⟩ ⟨160,18⟩ ⟨3,-7⟩ 3)) (.leaf ⟨0,0⟩ ⟨184,-32⟩ ⟨-1,-3⟩ 5)) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨72,0⟩ ⟨0,-1⟩ 3)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨200,30⟩ ⟨4,-9⟩ 3)))))
private theorem c_33 : checkTwoVarTree true (-180224) (925696) (16384) (8192) (-688128) (688128) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨88,-8⟩ ⟨2,-5⟩ 3) (.leaf ⟨1,1⟩ ⟨204,8⟩ ⟨3,-7⟩ 2)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨68,0⟩ ⟨0,-1⟩ 6)))
private theorem c_34 : checkTwoVarTree true (-180224) (942080) (16384) (8192) (-688128) (688128) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (-180224) (933888) (16384) (16384) (-688128) (688128) (32768) (32768) t_35 = true := combine_splitY2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨212,10⟩ ⟨2,-8⟩ 3)) .skip) (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨204,0⟩ ⟨2,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨65,-5⟩ ⟨0,-1⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨176,16⟩ ⟨4,-9⟩ 3) (.leaf ⟨1,1⟩ ⟨212,14⟩ ⟨3,-9⟩ 2)))))
private theorem c_36 : checkTwoVarTree true (-147456) (933888) (16384) (16384) (-688128) (688128) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX2 t_35 t_36
private theorem c_37 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-688128) (688128) (32768) (32768) t_37 = true := combine_splitX2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .splitX3 t_32 t_37
private theorem c_38 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-720896) (688128) (65536) (32768) t_38 = true := combine_splitX3 (by decide) c_32 c_37
private def t_39 : TwoVarTree := .skip
private theorem c_39 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-720896) (753664) (65536) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY3 t_38 t_39
private theorem c_40 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-720896) (720896) (65536) (65536) t_40 = true := combine_splitY3 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨114,2⟩ ⟨7,-11⟩ 7) (.leaf ⟨1,1⟩ ⟨208,-8⟩ ⟨2,-6⟩ 4))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨218,6⟩ ⟨11,-20⟩ 2)) (.leaf ⟨1,1⟩ ⟨192,-70⟩ ⟨0,-2⟩ 8)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))))
private theorem c_41 : checkTwoVarTree true (-180224) (966656) (16384) (16384) (-753664) (688128) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨200,-6⟩ ⟨2,-6⟩ 4) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨200,-16⟩ ⟨1,-6⟩ 3)))) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨180,-54⟩ ⟨2,-12⟩ 6)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5) .skip))))
private theorem c_42 : checkTwoVarTree true (-147456) (966656) (16384) (16384) (-753664) (688128) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX2 t_41 t_42
private theorem c_43 : checkTwoVarTree true (-163840) (966656) (32768) (16384) (-753664) (688128) (32768) (32768) t_43 = true := combine_splitX2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨208,58⟩ ⟨3,-9⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨80,1⟩ ⟨2,-5⟩ 3) (.leaf ⟨1,1⟩ ⟨196,-54⟩ ⟨0,-6⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 7)))
private theorem c_44 : checkTwoVarTree true (-180224) (966656) (16384) (16384) (-688128) (688128) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨180,-52⟩ ⟨0,-4⟩ 4) (.splitX3 (.leaf ⟨1,1⟩ ⟨204,-14⟩ ⟨2,-8⟩ 5) (.leaf ⟨0,0⟩ ⟨33,-3⟩ ⟨0,-1⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨66,-2⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 6)))
private theorem c_45 : checkTwoVarTree true (-147456) (966656) (16384) (16384) (-688128) (688128) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (-163840) (966656) (32768) (16384) (-688128) (688128) (32768) (32768) t_46 = true := combine_splitX2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitX3 t_43 t_46
private theorem c_47 : checkTwoVarTree true (-163840) (966656) (32768) (16384) (-720896) (688128) (65536) (32768) t_47 = true := combine_splitX3 (by decide) c_43 c_46
private def t_48 : TwoVarTree := .skip
private theorem c_48 : checkTwoVarTree true (-163840) (966656) (32768) (16384) (-753664) (753664) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨38,-2⟩ ⟨0,-1⟩ 3))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨168,8⟩ ⟨3,-8⟩ 4) (.leaf ⟨0,0⟩ ⟨124,-8⟩ ⟨4,-11⟩ 5)) (.leaf ⟨0,0⟩ ⟨204,76⟩ ⟨2,-3⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨186,-12⟩ ⟨1,-6⟩ 3)))))
private theorem c_49 : checkTwoVarTree true (-180224) (966656) (16384) (16384) (-688128) (753664) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨206,36⟩ ⟨5,-8⟩ 4) (.leaf ⟨0,0⟩ ⟨100,-4⟩ ⟨3,-7⟩ 6))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨0,0⟩ ⟨33,-3⟩ ⟨0,-1⟩ 4)) .skip))
private theorem c_50 : checkTwoVarTree true (-147456) (966656) (16384) (16384) (-688128) (753664) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitX2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (-163840) (966656) (32768) (16384) (-688128) (753664) (32768) (32768) t_51 = true := combine_splitX2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitX3 t_48 t_51
private theorem c_52 : checkTwoVarTree true (-163840) (966656) (32768) (16384) (-720896) (753664) (65536) (32768) t_52 = true := combine_splitX3 (by decide) c_48 c_51
private def t_53 : TwoVarTree := .splitY3 t_47 t_52
private theorem c_53 : checkTwoVarTree true (-163840) (966656) (32768) (16384) (-720896) (720896) (65536) (65536) t_53 = true := combine_splitY3 (by decide) c_47 c_52
private def t_54 : TwoVarTree := .splitY2 t_40 t_53
private theorem c_54 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (-720896) (720896) (65536) (65536) t_54 = true := combine_splitY2 (by decide) c_40 c_53
private def t_55 : TwoVarTree := .splitX2 t_31 t_54
private theorem c_55 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-720896) (720896) (65536) (65536) t_55 = true := combine_splitX2 (by decide) c_31 c_54
private def t_56 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨3,-2⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨4,-5⟩ 5))) (.splitX2 (.leaf ⟨0,0⟩ ⟨204,40⟩ ⟨3,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨214,88⟩ ⟨5,-2⟩ 3)))
private theorem c_56 : checkTwoVarTree true (-229376) (999424) (32768) (16384) (-720896) (688128) (65536) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨140,-10⟩ ⟨7,-9⟩ 4) (.leaf ⟨0,0⟩ ⟨184,16⟩ ⟨13,-8⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨152,-12⟩ ⟨7,-9⟩ 4))) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨214,-48⟩ ⟨2,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨204,-12⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨218,4⟩ ⟨4,-5⟩ 3))))
private theorem c_57 : checkTwoVarTree true (-229376) (999424) (32768) (16384) (-720896) (753664) (65536) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY3 t_56 t_57
private theorem c_58 : checkTwoVarTree true (-229376) (999424) (32768) (16384) (-720896) (720896) (65536) (65536) t_58 = true := combine_splitY3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨7,-6⟩ 3) (.leaf ⟨0,0⟩ ⟨140,-20⟩ ⟨3,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨204,8⟩ ⟨3,-2⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨13,-8⟩ 3) (.leaf ⟨0,0⟩ ⟨152,-28⟩ ⟨7,-6⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,8⟩ ⟨13,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨204,-44⟩ ⟨4,-3⟩ 3))))
private theorem c_59 : checkTwoVarTree true (-229376) (1032192) (32768) (16384) (-720896) (720896) (65536) (65536) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY2 t_58 t_59
private theorem c_60 : checkTwoVarTree true (-229376) (1015808) (32768) (32768) (-720896) (720896) (65536) (65536) t_60 = true := combine_splitY2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 7)) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨184,-36⟩ ⟨4,-12⟩ 4) (.leaf ⟨1,1⟩ ⟨194,-32⟩ ⟨4,-16⟩ 4)) (.leaf ⟨0,0⟩ ⟨64,-16⟩ ⟨1,-6⟩ 3)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))
private theorem c_61 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-753664) (688128) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨212,86⟩ ⟨1,0⟩ 4) (.splitY2 (.leaf ⟨0,0⟩ ⟨68,2⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6)))
private theorem c_62 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-688128) (688128) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX3 t_61 t_62
private theorem c_63 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-720896) (688128) (65536) (32768) t_63 = true := combine_splitX3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 .skip (.splitY3 (.leaf ⟨1,1⟩ ⟨218,-6⟩ ⟨11,-11⟩ 4) .skip)))
private theorem c_64 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-753664) (753664) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨106,19⟩ ⟨2,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨204,-40⟩ ⟨1,-3⟩ 3))) (.leaf ⟨0,0⟩ ⟨212,52⟩ ⟨1,-2⟩ 3))
private theorem c_65 : checkTwoVarTree true (-180224) (999424) (16384) (16384) (-688128) (753664) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨154,64⟩ ⟨3,-6⟩ 5))) (.splitY3 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 6)))
private theorem c_66 : checkTwoVarTree true (-147456) (999424) (16384) (16384) (-688128) (753664) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitX2 t_65 t_66
private theorem c_67 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-688128) (753664) (32768) (32768) t_67 = true := combine_splitX2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitX3 t_64 t_67
private theorem c_68 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-720896) (753664) (65536) (32768) t_68 = true := combine_splitX3 (by decide) c_64 c_67
private def t_69 : TwoVarTree := .splitY3 t_63 t_68
private theorem c_69 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-720896) (720896) (65536) (65536) t_69 = true := combine_splitY3 (by decide) c_63 c_68
private def t_70 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨184,-24⟩ ⟨3,-5⟩ 6) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)))
private theorem c_70 : checkTwoVarTree true (-163840) (1032192) (32768) (16384) (-720896) (688128) (65536) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨96,-42⟩ ⟨3,-5⟩ 5) (.splitY2 (.leaf ⟨0,0⟩ ⟨118,16⟩ ⟨8,-9⟩ 5) (.leaf ⟨0,0⟩ ⟨112,-52⟩ ⟨3,-7⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨204,4⟩ ⟨3,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨204,36⟩ ⟨3,-2⟩ 3)))
private theorem c_71 : checkTwoVarTree true (-163840) (1032192) (32768) (16384) (-720896) (753664) (65536) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitY3 t_70 t_71
private theorem c_72 : checkTwoVarTree true (-163840) (1032192) (32768) (16384) (-720896) (720896) (65536) (65536) t_72 = true := combine_splitY3 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .splitY2 t_69 t_72
private theorem c_73 : checkTwoVarTree true (-163840) (1015808) (32768) (32768) (-720896) (720896) (65536) (65536) t_73 = true := combine_splitY2 (by decide) c_69 c_72
private def t_74 : TwoVarTree := .splitX2 t_60 t_73
private theorem c_74 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (-720896) (720896) (65536) (65536) t_74 = true := combine_splitX2 (by decide) c_60 c_73
private def t_75 : TwoVarTree := .splitY2 t_55 t_74
private theorem c_75 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-720896) (720896) (65536) (65536) t_75 = true := combine_splitY2 (by decide) c_55 c_74
private def t_76 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨200,12⟩ ⟨4,-8⟩ 5) .skip) (.leaf ⟨1,1⟩ ⟨140,-16⟩ ⟨2,-4⟩ 4)) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨190,-24⟩ ⟨3,-8⟩ 7))))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨218,76⟩ ⟨11,-12⟩ 3)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨202,50⟩ ⟨8,-9⟩ 5))))) .skip))
private theorem c_76 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-753664) (688128) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨188,-12⟩ ⟨1,-8⟩ 3) (.leaf ⟨1,1⟩ ⟨112,0⟩ ⟨2,-5⟩ 3))) (.splitX3 (.leaf ⟨1,1⟩ ⟨204,20⟩ ⟨4,-9⟩ 4) (.leaf ⟨1,2⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_77 : checkTwoVarTree true (-114688) (933888) (16384) (16384) (-688128) (671744) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨140,0⟩ ⟨1,-5⟩ 8) (.leaf ⟨1,1⟩ ⟨188,72⟩ ⟨7,-9⟩ 2))) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨134,0⟩ ⟨1,-4⟩ 3) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨150,0⟩ ⟨3,-7⟩ 3))) (.splitX2 (.leaf ⟨1,3⟩ ⟨198,-8⟩ ⟨1,-5⟩ 5) (.leaf ⟨1,3⟩ ⟨192,-8⟩ ⟨1,-5⟩ 5))))
private theorem c_78 : checkTwoVarTree true (-81920) (933888) (16384) (16384) (-688128) (671744) (32768) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitX2 t_77 t_78
private theorem c_79 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-688128) (671744) (32768) (16384) t_79 = true := combine_splitX2 (by decide) c_77 c_78
private def t_80 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨118,0⟩ ⟨3,-6⟩ 3) (.leaf ⟨1,1⟩ ⟨134,0⟩ ⟨2,-6⟩ 3))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨2,-6⟩ 3) (.leaf ⟨1,1⟩ ⟨136,32⟩ ⟨5,-7⟩ 3)))))
private theorem c_80 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-688128) (704512) (32768) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitY3 t_79 t_80
private theorem c_81 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-688128) (688128) (32768) (32768) t_81 = true := combine_splitY3 (by decide) c_79 c_80
private def t_82 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨156,-16⟩ ⟨2,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨208,-8⟩ ⟨1,-5⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨140,0⟩ ⟨2,-5⟩ 3) (.leaf ⟨1,1⟩ ⟨134,0⟩ ⟨2,-5⟩ 3)) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨1,2⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨1,1⟩ ⟨184,-68⟩ ⟨0,-8⟩ 5) (.leaf ⟨0,0⟩ ⟨194,28⟩ ⟨2,-5⟩ 3))))
private theorem c_82 : checkTwoVarTree true (-114688) (966656) (16384) (16384) (-688128) (688128) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨216,52⟩ ⟨7,-9⟩ 3) (.leaf ⟨1,2⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨218,-14⟩ ⟨3,-12⟩ 3))) (.splitY3 (.leaf ⟨1,1⟩ ⟨194,-68⟩ ⟨0,-8⟩ 3) (.splitX3 (.leaf ⟨1,1⟩ ⟨208,52⟩ ⟨8,-9⟩ 3) (.leaf ⟨1,1⟩ ⟨184,-68⟩ ⟨0,-4⟩ 3))))
private theorem c_83 : checkTwoVarTree true (-81920) (966656) (16384) (16384) (-688128) (688128) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitX2 t_82 t_83
private theorem c_84 : checkTwoVarTree true (-98304) (966656) (32768) (16384) (-688128) (688128) (32768) (32768) t_84 = true := combine_splitX2 (by decide) c_82 c_83
private def t_85 : TwoVarTree := .splitY2 t_81 t_84
private theorem c_85 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-688128) (688128) (32768) (32768) t_85 = true := combine_splitY2 (by decide) c_81 c_84
private def t_86 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨216,-48⟩ ⟨1,-8⟩ 2) .skip)) (.leaf ⟨1,1⟩ ⟨212,66⟩ ⟨7,-9⟩ 4))) (.splitY3 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨170,-12⟩ ⟨2,-6⟩ 7)) .skip))
private theorem c_86 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-704512) (671744) (16384) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨144,0⟩ ⟨2,-7⟩ 3) (.leaf ⟨1,0⟩ ⟨176,-16⟩ ⟨1,-7⟩ 3)) (.leaf ⟨1,2⟩ ⟨162,-14⟩ ⟨1,-5⟩ 5)) (.splitY2 (.leaf ⟨1,1⟩ ⟨134,0⟩ ⟨2,-6⟩ 5) (.splitX2 (.leaf ⟨1,1⟩ ⟨218,30⟩ ⟨5,-11⟩ 2) (.leaf ⟨1,3⟩ ⟨138,0⟩ ⟨1,-3⟩ 3))))
private theorem c_87 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-671744) (671744) (16384) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitX3 t_86 t_87
private theorem c_88 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-688128) (671744) (32768) (16384) t_88 = true := combine_splitX3 (by decide) c_86 c_87
private def t_89 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨206,-14⟩ ⟨0,-5⟩ 6) (.leaf ⟨1,2⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitY2 (.splitX3 (.leaf ⟨1,1⟩ ⟨218,-2⟩ ⟨4,-11⟩ 4) (.leaf ⟨0,0⟩ ⟨144,-32⟩ ⟨1,-13⟩ 4)) (.leaf ⟨1,1⟩ ⟨192,-32⟩ ⟨1,-5⟩ 3)))
private theorem c_89 : checkTwoVarTree true (-32768) (966656) (32768) (16384) (-688128) (671744) (32768) (16384) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitY2 t_88 t_89
private theorem c_90 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-688128) (671744) (32768) (16384) t_90 = true := combine_splitY2 (by decide) c_88 c_89
private def t_91 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨200,-16⟩ ⟨1,-5⟩ 6) (.leaf ⟨1,0⟩ ⟨218,-50⟩ ⟨1,-8⟩ 3))) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨140,0⟩ ⟨1,-3⟩ 4))))
private theorem c_91 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-704512) (704512) (16384) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨154,32⟩ ⟨4,-7⟩ 3) (.leaf ⟨1,2⟩ ⟨120,0⟩ ⟨3,-7⟩ 6))) (.splitY3 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨188,16⟩ ⟨3,-7⟩ 3)) .skip)) (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨196,48⟩ ⟨7,-10⟩ 3) (.leaf ⟨0,0⟩ ⟨144,-32⟩ ⟨1,-12⟩ 4)) (.splitY2 (.leaf ⟨1,1⟩ ⟨208,8⟩ ⟨3,-8⟩ 3) (.leaf ⟨0,1⟩ ⟨156,24⟩ ⟨3,-6⟩ 4))))
private theorem c_92 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-671744) (704512) (16384) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitX3 t_91 t_92
private theorem c_93 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-688128) (704512) (32768) (16384) t_93 = true := combine_splitX3 (by decide) c_91 c_92
private def t_94 : TwoVarTree := .splitY3 t_90 t_93
private theorem c_94 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-688128) (688128) (32768) (32768) t_94 = true := combine_splitY3 (by decide) c_90 c_93
private def t_95 : TwoVarTree := .splitX2 t_85 t_94
private theorem c_95 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-688128) (688128) (32768) (32768) t_95 = true := combine_splitX2 (by decide) c_85 c_94
private def t_96 : TwoVarTree := .splitX3 t_76 t_95
private theorem c_96 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-720896) (688128) (65536) (32768) t_96 = true := combine_splitX3 (by decide) c_76 c_95
private def t_97 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨130,2⟩ ⟨3,-6⟩ 3) .skip) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨206,-18⟩ ⟨3,-12⟩ 3))))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨166,38⟩ ⟨7,-9⟩ 5)) (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨190,-8⟩ ⟨3,-8⟩ 4))))) .skip)))
private theorem c_97 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-720896) (753664) (65536) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitY3 t_96 t_97
private theorem c_98 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-720896) (720896) (65536) (65536) t_98 = true := combine_splitY3 (by decide) c_96 c_97
private def t_99 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨218,-10⟩ ⟨4,-7⟩ 4) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,1⟩ ⟨184,-88⟩ ⟨0,-4⟩ 4)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨214,-20⟩ ⟨4,-9⟩ 4))) (.splitY3 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))
private theorem c_99 : checkTwoVarTree true (-114688) (999424) (16384) (16384) (-753664) (688128) (32768) (32768) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨218,80⟩ ⟨13,-11⟩ 4) (.leaf ⟨1,1⟩ ⟨218,20⟩ ⟨7,-10⟩ 3)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨184,0⟩ ⟨4,-7⟩ 4))) (.splitY3 (.leaf ⟨1,1⟩ ⟨218,24⟩ ⟨7,-10⟩ 4) (.splitX3 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,1⟩ ⟨184,-78⟩ ⟨0,-4⟩ 5))))
private theorem c_100 : checkTwoVarTree true (-81920) (999424) (16384) (16384) (-753664) (688128) (32768) (32768) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitX2 t_99 t_100
private theorem c_101 : checkTwoVarTree true (-98304) (999424) (32768) (16384) (-753664) (688128) (32768) (32768) t_101 = true := combine_splitX2 (by decide) c_99 c_100
private def t_102 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨184,-20⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨144,-24⟩ ⟨3,-8⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨200,-66⟩ ⟨-1,-2⟩ 3)) (.splitY2 (.leaf ⟨1,1⟩ ⟨190,-48⟩ ⟨0,-4⟩ 4) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 6)))
private theorem c_102 : checkTwoVarTree true (-98304) (999424) (32768) (16384) (-688128) (688128) (32768) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitX3 t_101 t_102
private theorem c_103 : checkTwoVarTree true (-98304) (999424) (32768) (16384) (-720896) (688128) (65536) (32768) t_103 = true := combine_splitX3 (by decide) c_101 c_102
private def t_104 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨1,1⟩ ⟨218,-2⟩ ⟨10,-10⟩ 6) .skip)) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨212,-24⟩ ⟨5,-8⟩ 3)) .skip)))
private theorem c_104 : checkTwoVarTree true (-98304) (999424) (32768) (16384) (-753664) (753664) (32768) (32768) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨184,-68⟩ ⟨0,-8⟩ 7) (.leaf ⟨0,0⟩ ⟨68,-7⟩ ⟨0,-2⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨180,-8⟩ ⟨3,-10⟩ 3) (.leaf ⟨0,0⟩ ⟨78,-18⟩ ⟨1,-6⟩ 4)))) (.splitY3 (.leaf ⟨0,1⟩ ⟨180,38⟩ ⟨2,-4⟩ 5) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_105 : checkTwoVarTree true (-114688) (999424) (16384) (16384) (-688128) (753664) (32768) (32768) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨176,32⟩ ⟨8,-9⟩ 7) (.leaf ⟨0,0⟩ ⟨142,-8⟩ ⟨3,-8⟩ 3)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨200,-12⟩ ⟨2,-7⟩ 5))) (.splitY3 (.leaf ⟨1,1⟩ ⟨188,-72⟩ ⟨0,-4⟩ 4) (.splitX3 (.leaf ⟨1,1⟩ ⟨204,-90⟩ ⟨0,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨148,-4⟩ ⟨3,-6⟩ 4))))
private theorem c_106 : checkTwoVarTree true (-81920) (999424) (16384) (16384) (-688128) (753664) (32768) (32768) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitX2 t_105 t_106
private theorem c_107 : checkTwoVarTree true (-98304) (999424) (32768) (16384) (-688128) (753664) (32768) (32768) t_107 = true := combine_splitX2 (by decide) c_105 c_106
private def t_108 : TwoVarTree := .splitX3 t_104 t_107
private theorem c_108 : checkTwoVarTree true (-98304) (999424) (32768) (16384) (-720896) (753664) (65536) (32768) t_108 = true := combine_splitX3 (by decide) c_104 c_107
private def t_109 : TwoVarTree := .splitY3 t_103 t_108
private theorem c_109 : checkTwoVarTree true (-98304) (999424) (32768) (16384) (-720896) (720896) (65536) (65536) t_109 = true := combine_splitY3 (by decide) c_103 c_108
private def t_110 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨212,-90⟩ ⟨0,0⟩ 5) (.leaf ⟨0,1⟩ ⟨172,16⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨1,1⟩ ⟨218,4⟩ ⟨7,-10⟩ 6) (.leaf ⟨0,1⟩ ⟨146,16⟩ ⟨0,0⟩ 5))) (.splitX2 (.leaf ⟨0,0⟩ ⟨148,38⟩ ⟨3,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-86⟩ ⟨0,-1⟩ 3)))
private theorem c_110 : checkTwoVarTree true (-98304) (1032192) (32768) (16384) (-720896) (688128) (65536) (32768) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨136,-56⟩ ⟨3,-12⟩ 3)) (.splitY2 (.leaf ⟨1,1⟩ ⟨212,-62⟩ ⟨8,-17⟩ 5) (.leaf ⟨0,1⟩ ⟨218,16⟩ ⟨9,-9⟩ 5)))
private theorem c_111 : checkTwoVarTree true (-98304) (1032192) (32768) (16384) (-753664) (753664) (32768) (32768) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨148,-6⟩ ⟨1,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨160,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨3,-12⟩ 4)) (.leaf ⟨0,0⟩ ⟨150,26⟩ ⟨1,-1⟩ 3)))
private theorem c_112 : checkTwoVarTree true (-98304) (1032192) (32768) (16384) (-688128) (753664) (32768) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitX3 t_111 t_112
private theorem c_113 : checkTwoVarTree true (-98304) (1032192) (32768) (16384) (-720896) (753664) (65536) (32768) t_113 = true := combine_splitX3 (by decide) c_111 c_112
private def t_114 : TwoVarTree := .splitY3 t_110 t_113
private theorem c_114 : checkTwoVarTree true (-98304) (1032192) (32768) (16384) (-720896) (720896) (65536) (65536) t_114 = true := combine_splitY3 (by decide) c_110 c_113
private def t_115 : TwoVarTree := .splitY2 t_109 t_114
private theorem c_115 : checkTwoVarTree true (-98304) (1015808) (32768) (32768) (-720896) (720896) (65536) (65536) t_115 = true := combine_splitY2 (by decide) c_109 c_114
private def t_116 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨218,64⟩ ⟨11,-11⟩ 3) (.leaf ⟨1,2⟩ ⟨216,34⟩ ⟨9,-10⟩ 6)) (.leaf ⟨1,1⟩ ⟨154,-14⟩ ⟨3,-5⟩ 3)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨204,74⟩ ⟨12,-11⟩ 3))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨182,-16⟩ ⟨1,-4⟩ 7) (.leaf ⟨1,2⟩ ⟨176,-16⟩ ⟨3,-6⟩ 5)) (.leaf ⟨1,2⟩ ⟨152,-50⟩ ⟨0,-2⟩ 6)) (.splitX3 .skip (.leaf ⟨1,2⟩ ⟨128,0⟩ ⟨0,0⟩ 5))))
private theorem c_116 : checkTwoVarTree true (-49152) (999424) (16384) (16384) (-753664) (688128) (32768) (32768) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨170,0⟩ ⟨5,-10⟩ 4)) (.leaf ⟨1,0⟩ ⟨190,44⟩ ⟨6,-5⟩ 4)) (.leaf ⟨1,1⟩ ⟨162,-22⟩ ⟨1,-3⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨218,42⟩ ⟨9,-13⟩ 6))) (.splitY3 (.leaf ⟨1,1⟩ ⟨154,-12⟩ ⟨3,-5⟩ 4) (.splitX3 .skip (.leaf ⟨1,2⟩ ⟨218,-20⟩ ⟨5,-11⟩ 5))))
private theorem c_117 : checkTwoVarTree true (-16384) (999424) (16384) (16384) (-753664) (688128) (32768) (32768) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := .splitX2 t_116 t_117
private theorem c_118 : checkTwoVarTree true (-32768) (999424) (32768) (16384) (-753664) (688128) (32768) (32768) t_118 = true := combine_splitX2 (by decide) c_116 c_117
private def t_119 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,2⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.splitY3 (.leaf ⟨0,0⟩ ⟨176,-72⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5))) (.splitY2 (.leaf ⟨1,1⟩ ⟨184,-24⟩ ⟨1,-5⟩ 5) (.leaf ⟨1,1⟩ ⟨188,-76⟩ ⟨0,-4⟩ 3)))
private theorem c_119 : checkTwoVarTree true (-32768) (999424) (32768) (16384) (-688128) (688128) (32768) (32768) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := .splitX3 t_118 t_119
private theorem c_120 : checkTwoVarTree true (-32768) (999424) (32768) (16384) (-720896) (688128) (65536) (32768) t_120 = true := combine_splitX3 (by decide) c_118 c_119
private def t_121 : TwoVarTree := .skip
private theorem c_121 : checkTwoVarTree true (-32768) (999424) (32768) (16384) (-753664) (753664) (32768) (32768) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨204,0⟩ ⟨3,-7⟩ 4) (.leaf ⟨1,1⟩ ⟨196,-74⟩ ⟨0,-6⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨170,-28⟩ ⟨2,-7⟩ 5) (.leaf ⟨1,2⟩ ⟨148,0⟩ ⟨2,-4⟩ 3)))) (.splitY3 (.leaf ⟨1,1⟩ ⟨196,-70⟩ ⟨0,-6⟩ 4) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨196,-80⟩ ⟨0,-8⟩ 3))))
private theorem c_122 : checkTwoVarTree true (-49152) (999424) (16384) (16384) (-688128) (753664) (32768) (32768) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨180,-16⟩ ⟨3,-7⟩ 6) (.leaf ⟨1,2⟩ ⟨180,-16⟩ ⟨3,-7⟩ 5)) (.leaf ⟨0,1⟩ ⟨150,18⟩ ⟨3,-7⟩ 5)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨180,-16⟩ ⟨2,-7⟩ 4) (.leaf ⟨1,2⟩ ⟨148,-16⟩ ⟨1,-4⟩ 4)))) (.splitY3 (.splitX3 (.leaf ⟨1,2⟩ ⟨218,-36⟩ ⟨3,-8⟩ 4) (.leaf ⟨0,1⟩ ⟨72,0⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨148,20⟩ ⟨3,-6⟩ 7))))
private theorem c_123 : checkTwoVarTree true (-16384) (999424) (16384) (16384) (-688128) (753664) (32768) (32768) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := .splitX2 t_122 t_123
private theorem c_124 : checkTwoVarTree true (-32768) (999424) (32768) (16384) (-688128) (753664) (32768) (32768) t_124 = true := combine_splitX2 (by decide) c_122 c_123
private def t_125 : TwoVarTree := .splitX3 t_121 t_124
private theorem c_125 : checkTwoVarTree true (-32768) (999424) (32768) (16384) (-720896) (753664) (65536) (32768) t_125 = true := combine_splitX3 (by decide) c_121 c_124
private def t_126 : TwoVarTree := .splitY3 t_120 t_125
private theorem c_126 : checkTwoVarTree true (-32768) (999424) (32768) (16384) (-720896) (720896) (65536) (65536) t_126 = true := combine_splitY3 (by decide) c_120 c_125
private def t_127 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨218,-6⟩ ⟨6,-11⟩ 5) (.splitY3 (.leaf ⟨0,1⟩ ⟨144,8⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨170,16⟩ ⟨0,0⟩ 5))) (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨188,-90⟩ ⟨0,-4⟩ 5) (.leaf ⟨1,2⟩ ⟨218,-4⟩ ⟨7,-10⟩ 4)) (.splitY3 (.leaf ⟨0,1⟩ ⟨112,8⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨144,16⟩ ⟨0,0⟩ 5))))
private theorem c_127 : checkTwoVarTree true (-32768) (1032192) (32768) (16384) (-753664) (688128) (32768) (32768) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨218,90⟩ ⟨5,-6⟩ 4) (.leaf ⟨0,0⟩ ⟨212,6⟩ ⟨2,-5⟩ 4))
private theorem c_128 : checkTwoVarTree true (-32768) (1032192) (32768) (16384) (-688128) (688128) (32768) (32768) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := .splitX3 t_127 t_128
private theorem c_129 : checkTwoVarTree true (-32768) (1032192) (32768) (16384) (-720896) (688128) (65536) (32768) t_129 = true := combine_splitX3 (by decide) c_127 c_128
private def t_130 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨218,-14⟩ ⟨10,-12⟩ 5) (.splitY3 (.leaf ⟨0,1⟩ ⟨192,8⟩ ⟨7,-10⟩ 5) (.leaf ⟨0,1⟩ ⟨208,12⟩ ⟨10,-9⟩ 5))) (.splitY2 (.leaf ⟨1,1⟩ ⟨218,-4⟩ ⟨10,-12⟩ 5) (.leaf ⟨1,1⟩ ⟨216,-58⟩ ⟨7,-14⟩ 3)))
private theorem c_130 : checkTwoVarTree true (-32768) (1032192) (32768) (16384) (-753664) (753664) (32768) (32768) t_130 = true := by decide +kernel
private def t_131 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.splitX3 (.leaf ⟨0,1⟩ ⟨200,16⟩ ⟨2,-4⟩ 4) (.leaf ⟨0,1⟩ ⟨112,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨0,1⟩ ⟨200,-38⟩ ⟨0,0⟩ 5)) (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨170,0⟩ ⟨1,-4⟩ 7) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨8,-9⟩ 5) (.leaf ⟨0,1⟩ ⟨88,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨0,1⟩ ⟨160,-16⟩ ⟨0,0⟩ 5)))
private theorem c_131 : checkTwoVarTree true (-32768) (1032192) (32768) (16384) (-688128) (753664) (32768) (32768) t_131 = true := by decide +kernel
private def t_132 : TwoVarTree := .splitX3 t_130 t_131
private theorem c_132 : checkTwoVarTree true (-32768) (1032192) (32768) (16384) (-720896) (753664) (65536) (32768) t_132 = true := combine_splitX3 (by decide) c_130 c_131
private def t_133 : TwoVarTree := .splitY3 t_129 t_132
private theorem c_133 : checkTwoVarTree true (-32768) (1032192) (32768) (16384) (-720896) (720896) (65536) (65536) t_133 = true := combine_splitY3 (by decide) c_129 c_132
private def t_134 : TwoVarTree := .splitY2 t_126 t_133
private theorem c_134 : checkTwoVarTree true (-32768) (1015808) (32768) (32768) (-720896) (720896) (65536) (65536) t_134 = true := combine_splitY2 (by decide) c_126 c_133
private def t_135 : TwoVarTree := .splitX2 t_115 t_134
private theorem c_135 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (-720896) (720896) (65536) (65536) t_135 = true := combine_splitX2 (by decide) c_115 c_134
private def t_136 : TwoVarTree := .splitY2 t_98 t_135
private theorem c_136 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-720896) (720896) (65536) (65536) t_136 = true := combine_splitY2 (by decide) c_98 c_135
private def t_137 : TwoVarTree := .splitX2 t_75 t_136
private theorem c_137 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (-720896) (720896) (65536) (65536) t_137 = true := combine_splitX2 (by decide) c_75 c_136
private def t_138 : TwoVarTree := .splitY2 t_10 t_137
private theorem c_138 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-720896) (720896) (65536) (65536) t_138 = true := combine_splitY2 (by decide) c_10 c_137

def s3_tree_94 : TwoVarTree := t_138
theorem s3_cert_94 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-720896) (720896) (65536) (65536) s3_tree_94 = true := c_138

end DualSmale
