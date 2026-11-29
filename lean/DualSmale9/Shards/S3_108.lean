import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (-196608) (819200) (65536) (32768) (-491520) (802816) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨1,-1⟩ 5))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.splitX3 .skip (.leafQ3 3))))) (.splitY3 (.splitY2 (.leafQ3 5) (.splitX2 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨40,0⟩ ⟨3,-1⟩ 3))) (.leafQ3 5)))
private theorem c_1 : checkTwoVarTree true (-229376) (884736) (32768) (32768) (-491520) (802816) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨64,-2⟩ ⟨0,0⟩ 5)) (.splitY2 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4))))) (.splitY2 .skip (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨64,-3⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨1,-1⟩ 3)) (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨0,6⟩ ⟨204,-10⟩ ⟨3,-2⟩ 5)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))))
private theorem c_2 : checkTwoVarTree true (-163840) (884736) (32768) (32768) (-491520) (802816) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-196608) (884736) (65536) (32768) (-491520) (802816) (32768) (16384) t_3 = true := combine_splitX2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitY2 t_0 t_3
private theorem c_4 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-491520) (802816) (32768) (16384) t_4 = true := combine_splitY2 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leafQ3 5)) .skip))
private theorem c_5 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-491520) (835584) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-491520) (819200) (32768) (32768) t_6 = true := combine_splitY3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitX2 (.splitX3 .skip (.leafQ3 3)) .skip)
private theorem c_7 : checkTwoVarTree true (-196608) (819200) (65536) (32768) (-425984) (802816) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX3 (.leafQ3 4) (.leafQ3 3))
private theorem c_8 : checkTwoVarTree true (-229376) (884736) (32768) (32768) (-425984) (802816) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.splitY2 .skip (.splitX2 (.leaf ⟨0,2⟩ ⟨63,-9⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨204,-16⟩ ⟨1,-1⟩ 4) (.splitY2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨1,-1⟩ 2))))
private theorem c_9 : checkTwoVarTree true (-163840) (884736) (32768) (32768) (-442368) (802816) (16384) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,1⟩ ⟨64,-3⟩ ⟨0,0⟩ 2))) (.leaf ⟨-1,5⟩ ⟨128,0⟩ ⟨0,0⟩ 7)) (.splitY2 (.splitX2 (.leafQ3 2) (.splitX3 .skip (.leafQ3 3))) (.splitX2 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨192,-28⟩ ⟨9,-5⟩ 3))))
private theorem c_10 : checkTwoVarTree true (-163840) (884736) (32768) (32768) (-409600) (802816) (16384) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (-163840) (884736) (32768) (32768) (-425984) (802816) (32768) (16384) t_11 = true := combine_splitX3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitX2 t_8 t_11
private theorem c_12 : checkTwoVarTree true (-196608) (884736) (65536) (32768) (-425984) (802816) (32768) (16384) t_12 = true := combine_splitX2 (by decide) c_8 c_11
private def t_13 : TwoVarTree := .splitY2 t_7 t_12
private theorem c_13 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-425984) (802816) (32768) (16384) t_13 = true := combine_splitY2 (by decide) c_7 c_12
private def t_14 : TwoVarTree := .skip
private theorem c_14 : checkTwoVarTree true (-196608) (819200) (65536) (32768) (-425984) (835584) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX3 (.leafQ3 3) (.leafQ3 2))
private theorem c_15 : checkTwoVarTree true (-229376) (884736) (32768) (32768) (-425984) (835584) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨150,-12⟩ ⟨1,-1⟩ 3)))) (.splitY2 .skip (.splitX2 (.leafQ3 3) .skip))) (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨2,-1⟩ 4))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 4)))))
private theorem c_16 : checkTwoVarTree true (-163840) (884736) (32768) (32768) (-425984) (835584) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (-196608) (884736) (65536) (32768) (-425984) (835584) (32768) (16384) t_17 = true := combine_splitX2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitY2 t_14 t_17
private theorem c_18 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-425984) (835584) (32768) (16384) t_18 = true := combine_splitY2 (by decide) c_14 c_17
private def t_19 : TwoVarTree := .splitY3 t_13 t_18
private theorem c_19 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-425984) (819200) (32768) (32768) t_19 = true := combine_splitY3 (by decide) c_13 c_18
private def t_20 : TwoVarTree := .splitX3 t_6 t_19
private theorem c_20 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-458752) (819200) (65536) (32768) t_20 = true := combine_splitX3 (by decide) c_6 c_19
private def t_21 : TwoVarTree := .skip
private theorem c_21 : checkTwoVarTree true (-65536) (819200) (65536) (32768) (-491520) (819200) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨0,6⟩ ⟨204,-2⟩ ⟨2,-1⟩ 5)) .skip) (.leaf ⟨0,6⟩ ⟨202,6⟩ ⟨2,-1⟩ 7)) (.splitY2 .skip (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,6⟩ ⟨208,-12⟩ ⟨1,-1⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨29,-2⟩ ⟨0,0⟩ 6) .skip) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))))))) .skip)
private theorem c_22 : checkTwoVarTree true (-98304) (884736) (32768) (32768) (-491520) (819200) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6)))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,6⟩ ⟨196,-16⟩ ⟨0,-3⟩ 7)) (.splitY2 .skip (.leaf ⟨0,4⟩ ⟨168,-20⟩ ⟨1,-7⟩ 4))))))) .skip)
private theorem c_23 : checkTwoVarTree true (-32768) (884736) (32768) (32768) (-491520) (819200) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (-65536) (884736) (65536) (32768) (-491520) (819200) (32768) (32768) t_24 = true := combine_splitX2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitY2 t_21 t_24
private theorem c_25 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-491520) (819200) (32768) (32768) t_25 = true := combine_splitY2 (by decide) c_21 c_24
private def t_26 : TwoVarTree := .skip
private theorem c_26 : checkTwoVarTree true (-65536) (819200) (65536) (32768) (-425984) (819200) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY3 (.splitX2 (.splitY2 .skip (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) .skip)) .skip) (.splitX2 (.leaf ⟨0,2⟩ ⟨55,-6⟩ ⟨0,0⟩ 3) (.leaf ⟨3,12⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))) (.splitY2 .skip (.splitX3 .skip (.splitX2 (.leaf ⟨3,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨3,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))) .skip)
private theorem c_27 : checkTwoVarTree true (-98304) (868352) (32768) (16384) (-425984) (819200) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 8) (.leaf ⟨0,4⟩ ⟨136,-12⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,4⟩ ⟨142,-16⟩ ⟨1,-1⟩ 3)) (.splitX3 .skip (.splitY3 (.leaf ⟨0,1⟩ ⟨35,-3⟩ ⟨0,0⟩ 3) .skip))) (.splitY3 (.leaf ⟨0,1⟩ ⟨65,-1⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4))))
private theorem c_28 : checkTwoVarTree true (-114688) (901120) (16384) (16384) (-425984) (819200) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨55,-7⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨0,4⟩ ⟨136,-12⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,2⟩ ⟨55,-6⟩ ⟨0,0⟩ 7))) (.leaf ⟨0,2⟩ ⟨55,-6⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.leaf ⟨0,2⟩ ⟨59,-6⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.leaf ⟨0,2⟩ ⟨57,-6⟩ ⟨0,0⟩ 5))))
private theorem c_29 : checkTwoVarTree true (-81920) (901120) (16384) (16384) (-425984) (819200) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (-98304) (901120) (32768) (16384) (-425984) (819200) (32768) (32768) t_30 = true := combine_splitX2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitY2 t_27 t_30
private theorem c_31 : checkTwoVarTree true (-98304) (884736) (32768) (32768) (-425984) (819200) (32768) (32768) t_31 = true := combine_splitY2 (by decide) c_27 c_30
private def t_32 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,11⟩ ⟨128,0⟩ ⟨0,0⟩ 7))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨3,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 .skip (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))))
private theorem c_32 : checkTwoVarTree true (-32768) (868352) (32768) (16384) (-425984) (802816) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨55,-6⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨0,6⟩ ⟨148,-6⟩ ⟨1,-2⟩ 5)) (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨55,-4⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 7) (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitX3 (.leaf ⟨0,2⟩ ⟨55,-6⟩ ⟨0,0⟩ 7) (.leaf ⟨0,2⟩ ⟨71,-9⟩ ⟨0,0⟩ 3)))
private theorem c_33 : checkTwoVarTree true (-49152) (901120) (16384) (16384) (-425984) (802816) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨3,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 .skip (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨3,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨0,10⟩ ⟨192,12⟩ ⟨3,-2⟩ 3) (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨34,-1⟩ ⟨0,0⟩ 3)))
private theorem c_34 : checkTwoVarTree true (-16384) (901120) (16384) (16384) (-425984) (802816) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (-32768) (901120) (32768) (16384) (-425984) (802816) (32768) (16384) t_35 = true := combine_splitX2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitY2 t_32 t_35
private theorem c_36 : checkTwoVarTree true (-32768) (884736) (32768) (32768) (-425984) (802816) (32768) (16384) t_36 = true := combine_splitY2 (by decide) c_32 c_35
private def t_37 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨0,2⟩ ⟨55,-6⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨55,-4⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨0,2⟩ ⟨55,-4⟩ ⟨0,0⟩ 2)))) (.splitY2 .skip (.splitX2 (.splitY2 (.leaf ⟨0,8⟩ ⟨208,-32⟩ ⟨3,-7⟩ 5) (.leaf ⟨0,6⟩ ⟨212,-72⟩ ⟨1,-3⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨0,10⟩ ⟨198,-28⟩ ⟨0,-1⟩ 6) .skip) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)))))))
private theorem c_37 : checkTwoVarTree true (-32768) (884736) (32768) (32768) (-425984) (835584) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY3 t_36 t_37
private theorem c_38 : checkTwoVarTree true (-32768) (884736) (32768) (32768) (-425984) (819200) (32768) (32768) t_38 = true := combine_splitY3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitX2 t_31 t_38
private theorem c_39 : checkTwoVarTree true (-65536) (884736) (65536) (32768) (-425984) (819200) (32768) (32768) t_39 = true := combine_splitX2 (by decide) c_31 c_38
private def t_40 : TwoVarTree := .splitY2 t_26 t_39
private theorem c_40 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-425984) (819200) (32768) (32768) t_40 = true := combine_splitY2 (by decide) c_26 c_39
private def t_41 : TwoVarTree := .splitX3 t_25 t_40
private theorem c_41 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-458752) (819200) (65536) (32768) t_41 = true := combine_splitX3 (by decide) c_25 c_40
private def t_42 : TwoVarTree := .splitX2 t_20 t_41
private theorem c_42 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (-458752) (819200) (65536) (32768) t_42 = true := combine_splitX2 (by decide) c_20 c_41
private def t_43 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨11,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨192,-20⟩ ⟨11,-5⟩ 6)) (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨7,-3⟩ 4))
private theorem c_43 : checkTwoVarTree true (-229376) (950272) (32768) (32768) (-491520) (802816) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨184,-30⟩ ⟨6,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨13,-5⟩ 3)) (.splitY2 (.leafQ3 6) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨15,-5⟩ 5))) (.splitY3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_44 : checkTwoVarTree true (-229376) (950272) (32768) (32768) (-491520) (835584) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitY3 t_43 t_44
private theorem c_45 : checkTwoVarTree true (-229376) (950272) (32768) (32768) (-491520) (819200) (32768) (32768) t_45 = true := combine_splitY3 (by decide) c_43 c_44
private def t_46 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨150,6⟩ ⟨1,-1⟩ 4) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨208,4⟩ ⟨2,-1⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨6,-3⟩ 3) (.leaf ⟨0,2⟩ ⟨208,-26⟩ ⟨2,-1⟩ 5)))
private theorem c_46 : checkTwoVarTree true (-180224) (933888) (16384) (16384) (-491520) (819200) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 6) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 5))) (.splitY3 (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,0⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨65,-1⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨204,28⟩ ⟨1,-1⟩ 3))))
private theorem c_47 : checkTwoVarTree true (-147456) (933888) (16384) (16384) (-491520) (819200) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-491520) (819200) (32768) (32768) t_48 = true := combine_splitX2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨208,16⟩ ⟨2,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨40,-4⟩ ⟨2,-1⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,0⟩ 6) (.leaf ⟨0,0⟩ ⟨150,8⟩ ⟨1,-1⟩ 3)))
private theorem c_49 : checkTwoVarTree true (-163840) (966656) (32768) (16384) (-491520) (819200) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY2 t_48 t_49
private theorem c_50 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (-491520) (819200) (32768) (32768) t_50 = true := combine_splitY2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitX2 t_45 t_50
private theorem c_51 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-491520) (819200) (32768) (32768) t_51 = true := combine_splitX2 (by decide) c_45 c_50
private def t_52 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨192,-24⟩ ⟨7,-4⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨7,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨5,-3⟩ 3)))
private theorem c_52 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-425984) (802816) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitY2 (.splitX3 (.splitX2 (.leafQ3 5) (.leaf ⟨0,0⟩ ⟨208,0⟩ ⟨1,-1⟩ 3)) (.splitY3 (.leaf ⟨0,0⟩ ⟨184,0⟩ ⟨11,-4⟩ 4) (.leafQ3 6))) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6) (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨7,-3⟩ 2))))
private theorem c_53 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-425984) (835584) (32768) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitY3 t_52 t_53
private theorem c_54 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-425984) (819200) (32768) (32768) t_54 = true := combine_splitY3 (by decide) c_52 c_53
private def t_55 : TwoVarTree := .splitX3 t_51 t_54
private theorem c_55 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-458752) (819200) (65536) (32768) t_55 = true := combine_splitX3 (by decide) c_51 c_54
private def t_56 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2)) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨3,-2⟩ 5)) (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨6,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨5,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨204,-16⟩ ⟨1,-1⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨-2,0⟩ ⟨208,-16⟩ ⟨1,-1⟩ 2))))
private theorem c_56 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (-458752) (819200) (65536) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitY2 t_55 t_56
private theorem c_57 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-458752) (819200) (65536) (32768) t_57 = true := combine_splitY2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 6) (.leaf ⟨0,6⟩ ⟨214,-16⟩ ⟨7,-5⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.splitY2 .skip (.leaf ⟨0,4⟩ ⟨204,-32⟩ ⟨1,-1⟩ 3))))) (.splitY3 (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨0,-1⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,2⟩ ⟨204,20⟩ ⟨1,0⟩ 3))))
private theorem c_58 : checkTwoVarTree true (-114688) (933888) (16384) (16384) (-491520) (819200) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨148,-16⟩ ⟨1,-1⟩ 3) (.splitY2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,6⟩ ⟨200,-4⟩ ⟨1,-2⟩ 7))) (.leaf ⟨0,6⟩ ⟨208,-20⟩ ⟨1,-1⟩ 4)) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) .skip))) (.splitY3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) .skip) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4))))
private theorem c_59 : checkTwoVarTree true (-81920) (933888) (16384) (16384) (-491520) (819200) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX2 t_58 t_59
private theorem c_60 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-491520) (819200) (32768) (32768) t_60 = true := combine_splitX2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨208,0⟩ ⟨2,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨67,-3⟩ ⟨0,0⟩ 7)) (.leaf ⟨0,0⟩ ⟨150,-10⟩ ⟨1,-1⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨0,8⟩ ⟨218,-28⟩ ⟨12,-7⟩ 4) (.splitX3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,2⟩ ⟨204,20⟩ ⟨1,0⟩ 3))) (.leaf ⟨0,4⟩ ⟨216,-22⟩ ⟨1,-1⟩ 6)))
private theorem c_61 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-425984) (819200) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX3 t_60 t_61
private theorem c_62 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-458752) (819200) (65536) (32768) t_62 = true := combine_splitX3 (by decide) c_60 c_61
private def t_63 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨148,58⟩ ⟨1,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,-1⟩ 5)) (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,0⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨204,68⟩ ⟨1,0⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,2⟩ ⟨212,-40⟩ ⟨2,-1⟩ 3))) (.leaf ⟨0,2⟩ ⟨204,-28⟩ ⟨0,-1⟩ 4)))
private theorem c_63 : checkTwoVarTree true (-98304) (966656) (32768) (16384) (-491520) (819200) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-20⟩ ⟨6,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨148,-2⟩ ⟨3,-1⟩ 6))
private theorem c_64 : checkTwoVarTree true (-98304) (966656) (32768) (16384) (-425984) (819200) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX3 t_63 t_64
private theorem c_65 : checkTwoVarTree true (-98304) (966656) (32768) (16384) (-458752) (819200) (65536) (32768) t_65 = true := combine_splitX3 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitY2 t_62 t_65
private theorem c_66 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-458752) (819200) (65536) (32768) t_66 = true := combine_splitY2 (by decide) c_62 c_65
private def t_67 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5))) (.leaf ⟨0,8⟩ ⟨204,8⟩ ⟨3,-2⟩ 4)) .skip)
private theorem c_67 : checkTwoVarTree true (-49152) (925696) (16384) (8192) (-491520) (819200) (32768) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,8⟩ ⟨212,-16⟩ ⟨7,-6⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨34,-3⟩ ⟨0,0⟩ 4) (.leaf ⟨0,2⟩ ⟨63,-4⟩ ⟨0,0⟩ 4))))
private theorem c_68 : checkTwoVarTree true (-49152) (942080) (16384) (8192) (-491520) (819200) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitY2 t_67 t_68
private theorem c_69 : checkTwoVarTree true (-49152) (933888) (16384) (16384) (-491520) (819200) (32768) (32768) t_69 = true := combine_splitY2 (by decide) c_67 c_68
private def t_70 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,4⟩ ⟨176,-16⟩ ⟨0,-3⟩ 5)) (.splitY2 .skip (.leaf ⟨0,4⟩ ⟨204,-16⟩ ⟨-1,-7⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,2⟩ ⟨57,-6⟩ ⟨0,-1⟩ 3)))) .skip)
private theorem c_70 : checkTwoVarTree true (-16384) (925696) (16384) (8192) (-491520) (819200) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,3⟩ ⟨100,-8⟩ ⟨0,0⟩ 6) (.leaf ⟨0,4⟩ ⟨200,-32⟩ ⟨-1,-4⟩ 4)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,2⟩ ⟨63,-6⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,4⟩ ⟨208,-40⟩ ⟨-1,-7⟩ 4))))
private theorem c_71 : checkTwoVarTree true (-16384) (942080) (16384) (8192) (-491520) (819200) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitY2 t_70 t_71
private theorem c_72 : checkTwoVarTree true (-16384) (933888) (16384) (16384) (-491520) (819200) (32768) (32768) t_72 = true := combine_splitY2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .splitX2 t_69 t_72
private theorem c_73 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-491520) (819200) (32768) (32768) t_73 = true := combine_splitX2 (by decide) c_69 c_72
private def t_74 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨57,-6⟩ ⟨0,0⟩ 5) (.leaf ⟨0,2⟩ ⟨55,-4⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4)))
private theorem c_74 : checkTwoVarTree true (-49152) (933888) (16384) (16384) (-425984) (819200) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨73,-9⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨55,-6⟩ ⟨0,0⟩ 7) (.splitY2 (.leaf ⟨0,0⟩ ⟨120,72⟩ ⟨6,-5⟩ 7) (.leaf ⟨0,2⟩ ⟨55,-6⟩ ⟨0,0⟩ 3))) (.leaf ⟨0,2⟩ ⟨65,-6⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨212,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 5)))
private theorem c_75 : checkTwoVarTree true (-16384) (933888) (16384) (16384) (-425984) (819200) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX2 t_74 t_75
private theorem c_76 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-425984) (819200) (32768) (32768) t_76 = true := combine_splitX2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .splitX3 t_73 t_76
private theorem c_77 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-458752) (819200) (65536) (32768) t_77 = true := combine_splitX3 (by decide) c_73 c_76
private def t_78 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,4⟩ ⟨214,-4⟩ ⟨3,-2⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 6) (.leaf ⟨0,2⟩ ⟨204,-4⟩ ⟨1,-1⟩ 3))) (.leaf ⟨0,1⟩ ⟨67,-2⟩ ⟨0,0⟩ 5))
private theorem c_78 : checkTwoVarTree true (-49152) (966656) (16384) (16384) (-491520) (819200) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨66,-2⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,6⟩ ⟨204,-2⟩ ⟨2,-3⟩ 3) (.leaf ⟨0,4⟩ ⟨176,0⟩ ⟨1,-5⟩ 3)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-2,4⟩ ⟨208,60⟩ ⟨1,0⟩ 4)))
private theorem c_79 : checkTwoVarTree true (-16384) (966656) (16384) (16384) (-491520) (819200) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitX2 t_78 t_79
private theorem c_80 : checkTwoVarTree true (-32768) (966656) (32768) (16384) (-491520) (819200) (32768) (32768) t_80 = true := combine_splitX2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨148,82⟩ ⟨1,1⟩ 8) (.splitY2 (.leaf ⟨0,2⟩ ⟨148,4⟩ ⟨2,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 8)))
private theorem c_81 : checkTwoVarTree true (-32768) (966656) (32768) (16384) (-425984) (819200) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX3 t_80 t_81
private theorem c_82 : checkTwoVarTree true (-32768) (966656) (32768) (16384) (-458752) (819200) (65536) (32768) t_82 = true := combine_splitX3 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .splitY2 t_77 t_82
private theorem c_83 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-458752) (819200) (65536) (32768) t_83 = true := combine_splitY2 (by decide) c_77 c_82
private def t_84 : TwoVarTree := .splitX2 t_66 t_83
private theorem c_84 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-458752) (819200) (65536) (32768) t_84 = true := combine_splitX2 (by decide) c_66 c_83
private def t_85 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨150,16⟩ ⟨3,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨204,76⟩ ⟨2,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨1,-1⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨204,4⟩ ⟨2,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨5,-3⟩ 2)))
private theorem c_85 : checkTwoVarTree true (-98304) (1015808) (32768) (32768) (-458752) (819200) (65536) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨208,0⟩ ⟨2,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨208,56⟩ ⟨0,-1⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨5,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨184,84⟩ ⟨2,-1⟩ 2))) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨208,4⟩ ⟨2,-1⟩ 2)))
private theorem c_86 : checkTwoVarTree true (-32768) (1015808) (32768) (32768) (-458752) (819200) (65536) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitX2 t_85 t_86
private theorem c_87 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (-458752) (819200) (65536) (32768) t_87 = true := combine_splitX2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := .splitY2 t_84 t_87
private theorem c_88 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-458752) (819200) (65536) (32768) t_88 = true := combine_splitY2 (by decide) c_84 c_87
private def t_89 : TwoVarTree := .splitX2 t_57 t_88
private theorem c_89 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (-458752) (819200) (65536) (32768) t_89 = true := combine_splitX2 (by decide) c_57 c_88
private def t_90 : TwoVarTree := .splitY2 t_42 t_89
private theorem c_90 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-458752) (819200) (65536) (32768) t_90 = true := combine_splitY2 (by decide) c_42 c_89
private def t_91 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 .skip (.splitY3 (.splitY2 .skip (.leafQ3 4)) .skip)))) .skip)) .skip)
private theorem c_91 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (-458752) (884736) (65536) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 4)) (.leafQ3 3))
private theorem c_92 : checkTwoVarTree true (-229376) (950272) (32768) (32768) (-491520) (868352) (32768) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨208,-4⟩ ⟨8,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,0⟩ 4))) (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨204,4⟩ ⟨5,-3⟩ 5) .skip))) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨6,-1⟩ 3))) (.splitY2 .skip (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨208,0⟩ ⟨2,-1⟩ 3)))))
private theorem c_93 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (-491520) (868352) (32768) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX2 t_92 t_93
private theorem c_94 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-491520) (868352) (32768) (16384) t_94 = true := combine_splitX2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨15,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨7,-3⟩ 2)) (.leafQ3 4)) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨14,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨7,-3⟩ 4)) (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨6,-3⟩ 3)))
private theorem c_95 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (-491520) (868352) (32768) (16384) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitY2 t_94 t_95
private theorem c_96 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-491520) (868352) (32768) (16384) t_96 = true := combine_splitY2 (by decide) c_94 c_95
private def t_97 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 2)) (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨5,-3⟩ 3)))) .skip)))
private theorem c_97 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-491520) (901120) (32768) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 2)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨14,-5⟩ 3) (.leafQ3 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨204,-24⟩ ⟨4,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨6,-1⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨13,-5⟩ 2) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨12,-5⟩ 3))))
private theorem c_98 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (-491520) (901120) (32768) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitY2 t_97 t_98
private theorem c_99 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-491520) (901120) (32768) (16384) t_99 = true := combine_splitY2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := .splitY3 t_96 t_99
private theorem c_100 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-491520) (884736) (32768) (32768) t_100 = true := combine_splitY3 (by decide) c_96 c_99
private def t_101 : TwoVarTree := (.splitX3 (.leafQ3 2) (.leafQ3 2))
private theorem c_101 : checkTwoVarTree true (-229376) (950272) (32768) (32768) (-425984) (868352) (32768) (16384) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨5,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨2,-1⟩ 3))) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨15,-5⟩ 5)) (.splitY2 (.splitX2 (.leafQ3 2) .skip) (.splitX2 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨15,-5⟩ 3))))
private theorem c_102 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (-442368) (868352) (16384) (16384) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := (.splitY3 (.leafQ3 5) (.leafQ3 3))
private theorem c_103 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (-409600) (868352) (16384) (16384) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitX3 t_102 t_103
private theorem c_104 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (-425984) (868352) (32768) (16384) t_104 = true := combine_splitX3 (by decide) c_102 c_103
private def t_105 : TwoVarTree := .splitX2 t_101 t_104
private theorem c_105 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-425984) (868352) (32768) (16384) t_105 = true := combine_splitX2 (by decide) c_101 c_104
private def t_106 : TwoVarTree := (.splitX2 (.leafQ3 5) (.splitY2 (.leaf ⟨0,0⟩ ⟨192,-24⟩ ⟨7,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨1,-1⟩ 2)))
private theorem c_106 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (-425984) (868352) (32768) (16384) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitY2 t_105 t_106
private theorem c_107 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-425984) (868352) (32768) (16384) t_107 = true := combine_splitY2 (by decide) c_105 c_106
private def t_108 : TwoVarTree := (.splitX2 (.leafQ3 4) (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 5)) (.leafQ3 5)) (.leafQ3 4)))
private theorem c_108 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-425984) (901120) (32768) (16384) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := (.splitX2 (.leafQ3 3) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 5) (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨7,-3⟩ 2)) (.leafQ3 4)) (.leafQ3 3)))
private theorem c_109 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (-425984) (901120) (32768) (16384) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitY2 t_108 t_109
private theorem c_110 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-425984) (901120) (32768) (16384) t_110 = true := combine_splitY2 (by decide) c_108 c_109
private def t_111 : TwoVarTree := .splitY3 t_107 t_110
private theorem c_111 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-425984) (884736) (32768) (32768) t_111 = true := combine_splitY3 (by decide) c_107 c_110
private def t_112 : TwoVarTree := .splitX3 t_100 t_111
private theorem c_112 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-458752) (884736) (65536) (32768) t_112 = true := combine_splitX3 (by decide) c_100 c_111
private def t_113 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,0⟩ 5)) (.splitX3 (.leaf ⟨0,2⟩ ⟨212,4⟩ ⟨2,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨204,28⟩ ⟨1,-1⟩ 3))) (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) (.splitX3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 7) (.leaf ⟨0,2⟩ ⟨214,2⟩ ⟨3,-1⟩ 3))))) .skip)
private theorem c_113 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-491520) (884736) (32768) (32768) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4))) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,2⟩ ⟨150,2⟩ ⟨1,0⟩ 3))) (.splitY2 .skip (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨64,-2⟩ ⟨0,-1⟩ 4) .skip) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4))))) .skip)
private theorem c_114 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-491520) (884736) (32768) (32768) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := .splitX2 t_113 t_114
private theorem c_115 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-491520) (884736) (32768) (32768) t_115 = true := combine_splitX2 (by decide) c_113 c_114
private def t_116 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 .skip (.leaf ⟨0,4⟩ ⟨208,-28⟩ ⟨6,-3⟩ 7)) (.splitY3 (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨5,-3⟩ 4) (.splitX3 .skip (.leafQ3 3)))) (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) .skip)) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-2,4⟩ ⟨210,24⟩ ⟨3,-1⟩ 2) (.leaf ⟨0,1⟩ ⟨67,-3⟩ ⟨0,0⟩ 2)))))
private theorem c_116 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-425984) (868352) (32768) (16384) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨192,-16⟩ ⟨2,-1⟩ 2)) (.splitY2 (.leaf ⟨0,2⟩ ⟨208,16⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨150,6⟩ ⟨1,-1⟩ 3)))
private theorem c_117 : checkTwoVarTree true (-98304) (966656) (32768) (16384) (-425984) (868352) (32768) (16384) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := .splitY2 t_116 t_117
private theorem c_118 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-425984) (868352) (32768) (16384) t_118 = true := combine_splitY2 (by decide) c_116 c_117
private def t_119 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨1,-1⟩ 5) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)))) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨212,0⟩ ⟨12,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨204,16⟩ ⟨2,-1⟩ 3))) (.splitY2 .skip (.splitX2 (.leafQ3 4) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))))))
private theorem c_119 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-425984) (901120) (32768) (16384) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := .splitY3 t_118 t_119
private theorem c_120 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-425984) (884736) (32768) (32768) t_120 = true := combine_splitY3 (by decide) c_118 c_119
private def t_121 : TwoVarTree := (.splitY3 (.splitX2 (.splitY2 .skip (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨34,-3⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨-2,6⟩ ⟨210,8⟩ ⟨1,0⟩ 6))) (.splitY2 .skip (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨35,-3⟩ ⟨0,0⟩ 6)))) .skip)
private theorem c_121 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-425984) (884736) (32768) (32768) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨66,-2⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,0⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) .skip))) (.splitY3 (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,-1⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,1⟩ ⟨67,-2⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,0⟩ 3))))
private theorem c_122 : checkTwoVarTree true (-49152) (966656) (16384) (16384) (-425984) (884736) (32768) (32768) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,-1⟩ 3)) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨0,-1⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,4⟩ ⟨212,-48⟩ ⟨5,-5⟩ 4))))
private theorem c_123 : checkTwoVarTree true (-16384) (966656) (16384) (16384) (-425984) (884736) (32768) (32768) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := .splitX2 t_122 t_123
private theorem c_124 : checkTwoVarTree true (-32768) (966656) (32768) (16384) (-425984) (884736) (32768) (32768) t_124 = true := combine_splitX2 (by decide) c_122 c_123
private def t_125 : TwoVarTree := .splitY2 t_121 t_124
private theorem c_125 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-425984) (884736) (32768) (32768) t_125 = true := combine_splitY2 (by decide) c_121 c_124
private def t_126 : TwoVarTree := .splitX2 t_120 t_125
private theorem c_126 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-425984) (884736) (32768) (32768) t_126 = true := combine_splitX2 (by decide) c_120 c_125
private def t_127 : TwoVarTree := .splitX3 t_115 t_126
private theorem c_127 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-458752) (884736) (65536) (32768) t_127 = true := combine_splitX3 (by decide) c_115 c_126
private def t_128 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,0⟩ 3) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨208,-24⟩ ⟨2,-1⟩ 3))) (.leaf ⟨0,0⟩ ⟨204,28⟩ ⟨1,-1⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨148,4⟩ ⟨1,0⟩ 4) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨150,0⟩ ⟨2,-1⟩ 4))) (.leaf ⟨0,0⟩ ⟨212,0⟩ ⟨1,-1⟩ 6)))
private theorem c_128 : checkTwoVarTree true (-98304) (999424) (32768) (16384) (-491520) (884736) (32768) (32768) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨208,-16⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨7,-3⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨204,28⟩ ⟨1,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨150,16⟩ ⟨3,-1⟩ 3)))
private theorem c_129 : checkTwoVarTree true (-98304) (999424) (32768) (16384) (-425984) (884736) (32768) (32768) t_129 = true := by decide +kernel
private def t_130 : TwoVarTree := .splitX3 t_128 t_129
private theorem c_130 : checkTwoVarTree true (-98304) (999424) (32768) (16384) (-458752) (884736) (65536) (32768) t_130 = true := combine_splitX3 (by decide) c_128 c_129
private def t_131 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨7,-3⟩ 7) (.splitY2 (.leaf ⟨0,0⟩ ⟨192,-52⟩ ⟨3,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨6,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨3,-1⟩ 2)))
private theorem c_131 : checkTwoVarTree true (-98304) (1032192) (32768) (16384) (-458752) (884736) (65536) (32768) t_131 = true := by decide +kernel
private def t_132 : TwoVarTree := .splitY2 t_130 t_131
private theorem c_132 : checkTwoVarTree true (-98304) (1015808) (32768) (32768) (-458752) (884736) (65536) (32768) t_132 = true := combine_splitY2 (by decide) c_130 c_131
private def t_133 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨204,-4⟩ ⟨1,-1⟩ 5) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨204,-4⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨148,4⟩ ⟨1,0⟩ 5)))
private theorem c_133 : checkTwoVarTree true (-49152) (999424) (16384) (16384) (-491520) (884736) (32768) (32768) t_133 = true := by decide +kernel
private def t_134 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,4⟩ ⟨204,-20⟩ ⟨3,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨67,-3⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨204,-4⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨204,-12⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨148,4⟩ ⟨1,0⟩ 3))))
private theorem c_134 : checkTwoVarTree true (-16384) (999424) (16384) (16384) (-491520) (884736) (32768) (32768) t_134 = true := by decide +kernel
private def t_135 : TwoVarTree := .splitX2 t_133 t_134
private theorem c_135 : checkTwoVarTree true (-32768) (999424) (32768) (16384) (-491520) (884736) (32768) (32768) t_135 = true := combine_splitX2 (by decide) c_133 c_134
private def t_136 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨150,8⟩ ⟨1,-1⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨1,0⟩ 3)))
private theorem c_136 : checkTwoVarTree true (-32768) (999424) (32768) (16384) (-425984) (884736) (32768) (32768) t_136 = true := by decide +kernel
private def t_137 : TwoVarTree := .splitX3 t_135 t_136
private theorem c_137 : checkTwoVarTree true (-32768) (999424) (32768) (16384) (-458752) (884736) (65536) (32768) t_137 = true := combine_splitX3 (by decide) c_135 c_136
private def t_138 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨184,-68⟩ ⟨1,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨204,-52⟩ ⟨0,-1⟩ 6)) (.splitX2 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨5,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨148,16⟩ ⟨7,-3⟩ 4)))
private theorem c_138 : checkTwoVarTree true (-32768) (1032192) (32768) (16384) (-458752) (884736) (65536) (32768) t_138 = true := by decide +kernel
private def t_139 : TwoVarTree := .splitY2 t_137 t_138
private theorem c_139 : checkTwoVarTree true (-32768) (1015808) (32768) (32768) (-458752) (884736) (65536) (32768) t_139 = true := combine_splitY2 (by decide) c_137 c_138
private def t_140 : TwoVarTree := .splitX2 t_132 t_139
private theorem c_140 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (-458752) (884736) (65536) (32768) t_140 = true := combine_splitX2 (by decide) c_132 c_139
private def t_141 : TwoVarTree := .splitY2 t_127 t_140
private theorem c_141 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-458752) (884736) (65536) (32768) t_141 = true := combine_splitY2 (by decide) c_127 c_140
private def t_142 : TwoVarTree := .splitX2 t_112 t_141
private theorem c_142 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (-458752) (884736) (65536) (32768) t_142 = true := combine_splitX2 (by decide) c_112 c_141
private def t_143 : TwoVarTree := .splitY2 t_91 t_142
private theorem c_143 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-458752) (884736) (65536) (32768) t_143 = true := combine_splitY2 (by decide) c_91 c_142
private def t_144 : TwoVarTree := .splitY3 t_90 t_143
private theorem c_144 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-458752) (851968) (65536) (65536) t_144 = true := combine_splitY3 (by decide) c_90 c_143

def s3_tree_108 : TwoVarTree := t_144
theorem s3_cert_108 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-458752) (851968) (65536) (65536) s3_tree_108 = true := c_144

end DualSmale
