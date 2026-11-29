import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (65536) (819200) (65536) (32768) (-196608) (819200) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨-10,-29⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨-15,-54⟩ ⟨0,0⟩ 6)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,13⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY3 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 5) (.leaf ⟨-7,13⟩ ⟨176,32⟩ ⟨0,0⟩ 3)))))
private theorem c_1 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-196608) (819200) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨33,-5⟩ ⟨0,0⟩ 6)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨-1,12⟩ ⟨84,-12⟩ ⟨0,0⟩ 8)) (.leaf ⟨0,6⟩ ⟨67,-9⟩ ⟨0,0⟩ 5))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_2 : checkTwoVarTree true (98304) (868352) (32768) (16384) (-196608) (819200) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-4,7⟩ ⟨200,40⟩ ⟨0,0⟩ 6) (.leaf ⟨0,1⟩ ⟨64,-2⟩ ⟨0,0⟩ 7)) (.splitX2 (.leaf ⟨-3,7⟩ ⟨192,24⟩ ⟨0,0⟩ 3) (.leaf ⟨-3,7⟩ ⟨192,24⟩ ⟨0,0⟩ 3)))
private theorem c_3 : checkTwoVarTree true (98304) (901120) (32768) (16384) (-196608) (819200) (65536) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-196608) (819200) (65536) (32768) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitX2 t_1 t_4
private theorem c_5 : checkTwoVarTree true (65536) (884736) (65536) (32768) (-196608) (819200) (65536) (32768) t_5 = true := combine_splitX2 (by decide) c_1 c_4
private def t_6 : TwoVarTree := .splitY2 t_0 t_5
private theorem c_6 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-196608) (819200) (65536) (32768) t_6 = true := combine_splitY2 (by decide) c_0 c_5
private def t_7 : TwoVarTree := .skip
private theorem c_7 : checkTwoVarTree true (65536) (819200) (65536) (32768) (-229376) (884736) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨-1,12⟩ ⟨168,-32⟩ ⟨0,0⟩ 3)) .skip) (.splitY2 .skip (.splitX2 (.leaf ⟨-2,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))) (.splitY3 (.splitX2 (.splitX3 (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leafQ3 5)) (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨44,-16⟩ ⟨0,0⟩ 3))) .skip))
private theorem c_8 : checkTwoVarTree true (32768) (868352) (32768) (16384) (-229376) (868352) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨0,2⟩ ⟨55,-2⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨66,-3⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨64,-3⟩ ⟨0,0⟩ 5)) (.splitY2 (.splitX3 (.leaf ⟨0,4⟩ ⟨79,-14⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨33,-2⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4)))
private theorem c_9 : checkTwoVarTree true (32768) (901120) (32768) (16384) (-229376) (868352) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-229376) (868352) (32768) (16384) t_10 = true := combine_splitY2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 .skip (.splitY3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) .skip)) (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨73,-9⟩ ⟨0,0⟩ 3)))) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨66,-3⟩ ⟨0,0⟩ 3)))) .skip))
private theorem c_11 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-229376) (901120) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY3 t_10 t_11
private theorem c_12 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-229376) (884736) (32768) (32768) t_12 = true := combine_splitY3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,12⟩ ⟨110,-12⟩ ⟨0,0⟩ 3) (.leaf ⟨0,3⟩ ⟨28,-4⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,3⟩ ⟨32,0⟩ ⟨0,0⟩ 7))) .skip) (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨-2,23⟩ ⟨166,-18⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,23⟩ ⟨160,-16⟩ ⟨0,0⟩ 4))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,11⟩ ⟨112,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,11⟩ ⟨90,-16⟩ ⟨0,0⟩ 7)) (.leaf ⟨-1,12⟩ ⟨132,-16⟩ ⟨0,0⟩ 6)) .skip)))
private theorem c_13 : checkTwoVarTree true (98304) (868352) (32768) (16384) (-229376) (884736) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,12⟩ ⟨168,-32⟩ ⟨0,0⟩ 4) (.leaf ⟨0,2⟩ ⟨41,-10⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,6⟩ ⟨75,-16⟩ ⟨0,0⟩ 5)))) (.splitY3 (.leaf ⟨0,2⟩ ⟨71,-9⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨37,-6⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨19,-2⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨29,0⟩ ⟨0,0⟩ 6))))
private theorem c_14 : checkTwoVarTree true (81920) (901120) (16384) (16384) (-229376) (884736) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,3⟩ ⟨45,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨-6,11⟩ ⟨200,24⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,3⟩ ⟨38,-8⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,12⟩ ⟨152,-16⟩ ⟨0,0⟩ 5)))) (.splitY3 (.leaf ⟨0,2⟩ ⟨71,-9⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,4⟩ ⟨75,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨0,2⟩ ⟨39,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨28,0⟩ ⟨0,0⟩ 5))))
private theorem c_15 : checkTwoVarTree true (114688) (901120) (16384) (16384) (-229376) (884736) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (98304) (901120) (32768) (16384) (-229376) (884736) (32768) (32768) t_16 = true := combine_splitX2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitY2 t_13 t_16
private theorem c_17 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-229376) (884736) (32768) (32768) t_17 = true := combine_splitY2 (by decide) c_13 c_16
private def t_18 : TwoVarTree := .splitX2 t_12 t_17
private theorem c_18 : checkTwoVarTree true (65536) (884736) (65536) (32768) (-229376) (884736) (32768) (32768) t_18 = true := combine_splitX2 (by decide) c_12 c_17
private def t_19 : TwoVarTree := .splitY2 t_7 t_18
private theorem c_19 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-229376) (884736) (32768) (32768) t_19 = true := combine_splitY2 (by decide) c_7 c_18
private def t_20 : TwoVarTree := .skip
private theorem c_20 : checkTwoVarTree true (65536) (819200) (65536) (32768) (-163840) (868352) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 4) (.splitX3 (.leaf ⟨0,3⟩ ⟨40,-14⟩ ⟨0,0⟩ 4) (.leaf ⟨-3,5⟩ ⟨104,24⟩ ⟨0,0⟩ 4))) (.splitX2 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨176,-4⟩ ⟨11,-4⟩ 2)))
private theorem c_21 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-180224) (860160) (16384) (8192) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 4) (.splitX3 (.splitY3 (.leaf ⟨-1,12⟩ ⟨92,-2⟩ ⟨31,-10⟩ 4) .skip) (.leaf ⟨-9,22⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.splitX2 (.leafQ3 2) (.leaf ⟨0,2⟩ ⟨200,-28⟩ ⟨9,-4⟩ 3)))
private theorem c_22 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-180224) (876544) (16384) (8192) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY3 t_21 t_22
private theorem c_23 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-180224) (868352) (16384) (16384) t_23 = true := combine_splitY3 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leaf ⟨-3,7⟩ ⟨80,8⟩ ⟨14,-2⟩ 4)) (.leafQ3 4)) (.splitY2 (.splitX2 (.leafQ3 2) (.leaf ⟨-8,23⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.leafQ3 4)))
private theorem c_24 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-147456) (868352) (16384) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX3 t_23 t_24
private theorem c_25 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-163840) (868352) (32768) (16384) t_25 = true := combine_splitX3 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitX3 (.splitY2 .skip (.leaf ⟨-3,5⟩ ⟨70,16⟩ ⟨0,0⟩ 4)) (.splitY3 (.leaf ⟨-3,5⟩ ⟨112,32⟩ ⟨0,0⟩ 5) (.leaf ⟨-13,40⟩ ⟨0,0⟩ ⟨128,0⟩ 4)))
private theorem c_26 : checkTwoVarTree true (81920) (868352) (16384) (16384) (-163840) (868352) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-1,11⟩ ⟨84,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨0,11⟩ ⟨88,-16⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,12⟩ ⟨132,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨0,6⟩ ⟨63,-8⟩ ⟨0,0⟩ 3))) (.splitX3 (.leaf ⟨-6,11⟩ ⟨152,32⟩ ⟨0,0⟩ 4) (.leaf ⟨-6,11⟩ ⟨200,48⟩ ⟨0,0⟩ 3)))
private theorem c_27 : checkTwoVarTree true (114688) (868352) (16384) (16384) (-163840) (868352) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (98304) (868352) (32768) (16384) (-163840) (868352) (32768) (16384) t_28 = true := combine_splitX2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,2⟩ ⟨70,-9⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨192,-24⟩ ⟨5,-2⟩ 3)) (.leaf ⟨-6,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_29 : checkTwoVarTree true (98304) (901120) (32768) (16384) (-163840) (868352) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-163840) (868352) (32768) (16384) t_30 = true := combine_splitY2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitX2 t_25 t_30
private theorem c_31 : checkTwoVarTree true (65536) (884736) (65536) (32768) (-163840) (868352) (32768) (16384) t_31 = true := combine_splitX2 (by decide) c_25 c_30
private def t_32 : TwoVarTree := .splitY2 t_20 t_31
private theorem c_32 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-163840) (868352) (32768) (16384) t_32 = true := combine_splitY2 (by decide) c_20 c_31
private def t_33 : TwoVarTree := .skip
private theorem c_33 : checkTwoVarTree true (65536) (819200) (65536) (32768) (-163840) (901120) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.splitX3 (.leafQ3 5) (.leafQ3 3)))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.splitX3 (.leafQ3 4) (.leafQ3 2))))) (.splitY3 (.splitY2 .skip (.leafQ3 4)) (.splitY2 .skip (.leafQ3 4))))
private theorem c_34 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-163840) (901120) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 (.leaf ⟨0,1⟩ ⟨31,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) .skip))) (.splitY2 (.splitX2 (.leaf ⟨-6,11⟩ ⟨166,20⟩ ⟨0,0⟩ 3) (.leaf ⟨-3,5⟩ ⟨87,22⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,2⟩ ⟨70,-7⟩ ⟨0,0⟩ 3))))
private theorem c_35 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-180224) (901120) (16384) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-6,11⟩ ⟨180,40⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨0,2⟩ ⟨200,-24⟩ ⟨5,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4))) (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨0,2⟩ ⟨73,-9⟩ ⟨0,0⟩ 8) (.leafQ3 3)) (.splitY2 (.leaf ⟨0,2⟩ ⟨57,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))))
private theorem c_36 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-147456) (901120) (16384) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX3 t_35 t_36
private theorem c_37 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-163840) (901120) (32768) (16384) t_37 = true := combine_splitX3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .splitX2 t_34 t_37
private theorem c_38 : checkTwoVarTree true (65536) (884736) (65536) (32768) (-163840) (901120) (32768) (16384) t_38 = true := combine_splitX2 (by decide) c_34 c_37
private def t_39 : TwoVarTree := .splitY2 t_33 t_38
private theorem c_39 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-163840) (901120) (32768) (16384) t_39 = true := combine_splitY2 (by decide) c_33 c_38
private def t_40 : TwoVarTree := .splitY3 t_32 t_39
private theorem c_40 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-163840) (884736) (32768) (32768) t_40 = true := combine_splitY3 (by decide) c_32 c_39
private def t_41 : TwoVarTree := .splitX3 t_19 t_40
private theorem c_41 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-196608) (884736) (65536) (32768) t_41 = true := combine_splitX3 (by decide) c_19 c_40
private def t_42 : TwoVarTree := .splitY3 t_6 t_41
private theorem c_42 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-196608) (851968) (65536) (65536) t_42 = true := combine_splitY3 (by decide) c_6 c_41
private def t_43 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨-31,-124⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨128,0⟩ ⟨-23,-126⟩ ⟨0,0⟩ 3) (.leaf ⟨64,0⟩ ⟨-12,-63⟩ ⟨0,0⟩ 2))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_43 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-196608) (819200) (65536) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨-16,-127⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨-9,-128⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨38,0⟩ ⟨-22,-171⟩ ⟨0,0⟩ 3) (.leaf ⟨1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 7))) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,3⟩ ⟨200,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-2,5⟩ ⟨200,16⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,3⟩ ⟨200,0⟩ ⟨0,0⟩ 3))))
private theorem c_44 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-196608) (819200) (65536) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨-33,-124⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨-26,-125⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨1,6⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,2⟩ ⟨136,-28⟩ ⟨0,0⟩ 6))) (.splitX3 (.splitX2 (.leaf ⟨-1,3⟩ ⟨200,8⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨200,-60⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,1⟩ ⟨200,-60⟩ ⟨0,0⟩ 2) (.leaf ⟨2,3⟩ ⟨200,-52⟩ ⟨0,0⟩ 2))))
private theorem c_45 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-196608) (819200) (65536) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (196608) (884736) (65536) (32768) (-196608) (819200) (65536) (32768) t_46 = true := combine_splitX2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitY2 t_43 t_46
private theorem c_47 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-196608) (819200) (65536) (32768) t_47 = true := combine_splitY2 (by decide) c_43 c_46
private def t_48 : TwoVarTree := .skip
private theorem c_48 : checkTwoVarTree true (163840) (819200) (32768) (32768) (-229376) (884736) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .skip
private theorem c_49 : checkTwoVarTree true (229376) (802816) (32768) (16384) (-229376) (868352) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY2 .skip (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨2,23⟩ ⟨120,-8⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨48,0⟩ ⟨-50,-211⟩ ⟨0,0⟩ 6) (.leaf ⟨2,23⟩ ⟨120,-16⟩ ⟨0,0⟩ 5))))
private theorem c_50 : checkTwoVarTree true (212992) (835584) (16384) (16384) (-229376) (868352) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨1,39⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨3,23⟩ ⟨124,-18⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨0,11⟩ ⟨48,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨0,23⟩ ⟨136,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨3,23⟩ ⟨140,-8⟩ ⟨0,0⟩ 5) (.leaf ⟨1,23⟩ ⟨142,-8⟩ ⟨0,0⟩ 4))))
private theorem c_51 : checkTwoVarTree true (245760) (835584) (16384) (16384) (-229376) (868352) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX2 t_50 t_51
private theorem c_52 : checkTwoVarTree true (229376) (835584) (32768) (16384) (-229376) (868352) (32768) (16384) t_52 = true := combine_splitX2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitY2 t_49 t_52
private theorem c_53 : checkTwoVarTree true (229376) (819200) (32768) (32768) (-229376) (868352) (32768) (16384) t_53 = true := combine_splitY2 (by decide) c_49 c_52
private def t_54 : TwoVarTree := .skip
private theorem c_54 : checkTwoVarTree true (229376) (819200) (32768) (32768) (-229376) (901120) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY3 t_53 t_54
private theorem c_55 : checkTwoVarTree true (229376) (819200) (32768) (32768) (-229376) (884736) (32768) (32768) t_55 = true := combine_splitY3 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitX2 t_48 t_55
private theorem c_56 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-229376) (884736) (32768) (32768) t_56 = true := combine_splitX2 (by decide) c_48 c_55
private def t_57 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨1,23⟩ ⟨128,0⟩ ⟨0,0⟩ 8)) (.splitX2 (.leaf ⟨0,23⟩ ⟨160,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨1,24⟩ ⟨156,-32⟩ ⟨0,0⟩ 4))) (.splitX3 (.splitX2 (.leaf ⟨0,6⟩ ⟨51,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨0,3⟩ ⟨25,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,3⟩ ⟨33,-4⟩ ⟨0,0⟩ 4))) .skip)
private theorem c_57 : checkTwoVarTree true (147456) (868352) (16384) (16384) (-229376) (884736) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-2,23⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,23⟩ ⟨140,-16⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨1,11⟩ ⟨92,-2⟩ ⟨0,0⟩ 4) (.leaf ⟨0,12⟩ ⟨83,-16⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,12⟩ ⟨120,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨1,12⟩ ⟨132,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,12⟩ ⟨148,-18⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,6⟩ ⟨59,-6⟩ ⟨0,0⟩ 4))))))
private theorem c_58 : checkTwoVarTree true (180224) (868352) (16384) (16384) (-229376) (884736) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (163840) (868352) (32768) (16384) (-229376) (884736) (32768) (32768) t_59 = true := combine_splitX2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨-3,5⟩ ⟨80,24⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨34,-4⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨0,2⟩ ⟨25,-3⟩ ⟨0,0⟩ 4) (.leaf ⟨0,3⟩ ⟨37,-4⟩ ⟨0,0⟩ 4)))) (.splitY3 (.leaf ⟨-1,5⟩ ⟨204,24⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨35,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨0,3⟩ ⟨47,-8⟩ ⟨0,0⟩ 3)) (.leaf ⟨-2,9⟩ ⟨216,18⟩ ⟨0,0⟩ 4))))
private theorem c_60 : checkTwoVarTree true (147456) (901120) (16384) (16384) (-229376) (884736) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨-5,11⟩ ⟨184,56⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨-5,11⟩ ⟨128,36⟩ ⟨0,0⟩ 3)) (.leaf ⟨-5,11⟩ ⟨114,18⟩ ⟨0,0⟩ 7)) (.splitX2 (.leaf ⟨-3,11⟩ ⟨134,10⟩ ⟨0,0⟩ 4) (.leaf ⟨-5,11⟩ ⟨146,32⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨0,1⟩ ⟨70,-6⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨-5,11⟩ ⟨184,40⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,9⟩ ⟨216,16⟩ ⟨0,0⟩ 3))))
private theorem c_61 : checkTwoVarTree true (180224) (901120) (16384) (16384) (-229376) (884736) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX2 t_60 t_61
private theorem c_62 : checkTwoVarTree true (163840) (901120) (32768) (16384) (-229376) (884736) (32768) (32768) t_62 = true := combine_splitX2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .splitY2 t_59 t_62
private theorem c_63 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-229376) (884736) (32768) (32768) t_63 = true := combine_splitY2 (by decide) c_59 c_62
private def t_64 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,23⟩ ⟨134,-24⟩ ⟨0,0⟩ 4) (.leaf ⟨2,23⟩ ⟨138,-32⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨1,24⟩ ⟨172,-32⟩ ⟨0,0⟩ 3) (.leaf ⟨1,11⟩ ⟨94,-2⟩ ⟨0,0⟩ 3))) .skip)
private theorem c_64 : checkTwoVarTree true (212992) (860160) (16384) (8192) (-229376) (884736) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,6⟩ ⟨63,-4⟩ ⟨0,0⟩ 5) (.leaf ⟨1,12⟩ ⟨164,-32⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,11⟩ ⟨104,0⟩ ⟨0,0⟩ 6))) (.splitX2 (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨29,-2⟩ ⟨0,0⟩ 3)) (.splitY2 .skip (.leaf ⟨1,12⟩ ⟨118,-16⟩ ⟨0,0⟩ 3)))))
private theorem c_65 : checkTwoVarTree true (212992) (876544) (16384) (8192) (-229376) (884736) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitY2 t_64 t_65
private theorem c_66 : checkTwoVarTree true (212992) (868352) (16384) (16384) (-229376) (884736) (32768) (32768) t_66 = true := combine_splitY2 (by decide) c_64 c_65
private def t_67 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-5,11⟩ ⟨76,28⟩ ⟨0,0⟩ 3) (.leaf ⟨2,11⟩ ⟨86,-12⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,6⟩ ⟨54,-8⟩ ⟨0,0⟩ 5)) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨1,6⟩ ⟨58,-6⟩ ⟨0,0⟩ 3) .skip)))))
private theorem c_67 : checkTwoVarTree true (245760) (860160) (16384) (8192) (-229376) (884736) (32768) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY3 (.leaf ⟨1,12⟩ ⟨144,-12⟩ ⟨0,0⟩ 6) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,12⟩ ⟨100,-16⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨1,6⟩ ⟨58,-8⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨1,6⟩ ⟨54,-12⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨1,11⟩ ⟨92,-12⟩ ⟨0,0⟩ 3) (.leaf ⟨1,12⟩ ⟨140,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,6⟩ ⟨65,-8⟩ ⟨0,0⟩ 4))))
private theorem c_68 : checkTwoVarTree true (245760) (876544) (16384) (8192) (-229376) (884736) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitY2 t_67 t_68
private theorem c_69 : checkTwoVarTree true (245760) (868352) (16384) (16384) (-229376) (884736) (32768) (32768) t_69 = true := combine_splitY2 (by decide) c_67 c_68
private def t_70 : TwoVarTree := .splitX2 t_66 t_69
private theorem c_70 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-229376) (884736) (32768) (32768) t_70 = true := combine_splitX2 (by decide) c_66 c_69
private def t_71 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨20,-2⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,3⟩ ⟨32,-5⟩ ⟨0,0⟩ 5) (.leaf ⟨-5,11⟩ ⟨128,44⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨0,3⟩ ⟨40,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨-5,11⟩ ⟨168,64⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨-1,10⟩ ⟨216,16⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨32,1⟩ ⟨0,0⟩ 3))))
private theorem c_71 : checkTwoVarTree true (212992) (901120) (16384) (16384) (-229376) (884736) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,3⟩ ⟨82,-9⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨1,12⟩ ⟨146,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨-5,11⟩ ⟨140,52⟩ ⟨0,0⟩ 3)) (.leaf ⟨-5,11⟩ ⟨176,64⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,2⟩ ⟨55,2⟩ ⟨0,0⟩ 4)))
private theorem c_72 : checkTwoVarTree true (245760) (901120) (16384) (16384) (-229376) (884736) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-229376) (884736) (32768) (32768) t_73 = true := combine_splitX2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitY2 t_70 t_73
private theorem c_74 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-229376) (884736) (32768) (32768) t_74 = true := combine_splitY2 (by decide) c_70 c_73
private def t_75 : TwoVarTree := .splitX2 t_63 t_74
private theorem c_75 : checkTwoVarTree true (196608) (884736) (65536) (32768) (-229376) (884736) (32768) (32768) t_75 = true := combine_splitX2 (by decide) c_63 c_74
private def t_76 : TwoVarTree := .splitY2 t_56 t_75
private theorem c_76 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-229376) (884736) (32768) (32768) t_76 = true := combine_splitY2 (by decide) c_56 c_75
private def t_77 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX3 (.splitX2 (.leaf ⟨1,23⟩ ⟨144,-2⟩ ⟨0,0⟩ 4) (.leaf ⟨2,23⟩ ⟨138,-20⟩ ⟨0,0⟩ 3)) (.leaf ⟨2,23⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨1,38⟩ ⟨168,-32⟩ ⟨0,0⟩ 6)) (.splitX2 .skip (.leaf ⟨1,23⟩ ⟨122,-16⟩ ⟨0,0⟩ 4))) (.splitX3 (.splitX2 (.leaf ⟨3,23⟩ ⟨148,-24⟩ ⟨0,0⟩ 3) (.leaf ⟨-4,11⟩ ⟨73,16⟩ ⟨0,0⟩ 3)) (.leaf ⟨2,11⟩ ⟨88,-16⟩ ⟨0,0⟩ 5))))) .skip))
private theorem c_77 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-163840) (884736) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,11⟩ ⟨84,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨0,11⟩ ⟨92,-8⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,3⟩ ⟨29,-4⟩ ⟨0,0⟩ 5)) .skip) (.splitY3 (.leaf ⟨0,6⟩ ⟨83,-16⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨12,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨0,6⟩ ⟨69,-8⟩ ⟨0,0⟩ 5) (.leaf ⟨0,3⟩ ⟨34,-4⟩ ⟨0,0⟩ 4)))))
private theorem c_78 : checkTwoVarTree true (147456) (868352) (16384) (16384) (-163840) (884736) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,12⟩ ⟨104,-18⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨10,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,12⟩ ⟨136,-16⟩ ⟨0,0⟩ 4)) .skip) (.splitY3 (.leaf ⟨-5,11⟩ ⟨168,40⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,12⟩ ⟨142,-16⟩ ⟨0,0⟩ 3)) (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨35,-4⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨-5,11⟩ ⟨132,36⟩ ⟨0,0⟩ 4) (.leaf ⟨-5,11⟩ ⟨144,48⟩ ⟨0,0⟩ 4)))))
private theorem c_79 : checkTwoVarTree true (180224) (868352) (16384) (16384) (-163840) (884736) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitX2 t_78 t_79
private theorem c_80 : checkTwoVarTree true (163840) (868352) (32768) (16384) (-163840) (884736) (32768) (32768) t_80 = true := combine_splitX2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨-1,5⟩ ⟨204,36⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨-3,5⟩ ⟨86,40⟩ ⟨0,0⟩ 3) (.leaf ⟨-6,11⟩ ⟨170,40⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,2⟩ ⟨40,-7⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6) (.leaf ⟨0,2⟩ ⟨73,-6⟩ ⟨0,0⟩ 4)))
private theorem c_81 : checkTwoVarTree true (147456) (901120) (16384) (16384) (-163840) (884736) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨-1,3⟩ ⟨200,52⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨-3,11⟩ ⟨166,16⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,9⟩ ⟨212,34⟩ ⟨0,0⟩ 3))) (.leaf ⟨-1,7⟩ ⟨206,28⟩ ⟨0,0⟩ 6))
private theorem c_82 : checkTwoVarTree true (180224) (901120) (16384) (16384) (-163840) (884736) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitX2 t_81 t_82
private theorem c_83 : checkTwoVarTree true (163840) (901120) (32768) (16384) (-163840) (884736) (32768) (32768) t_83 = true := combine_splitX2 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitY2 t_80 t_83
private theorem c_84 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-163840) (884736) (32768) (32768) t_84 = true := combine_splitY2 (by decide) c_80 c_83
private def t_85 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,12⟩ ⟨152,-16⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,11⟩ ⟨112,0⟩ ⟨0,0⟩ 3))))) (.splitY3 (.leaf ⟨-4,11⟩ ⟨212,52⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,6⟩ ⟨61,-8⟩ ⟨0,0⟩ 5) (.leaf ⟨1,12⟩ ⟨144,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨0,3⟩ ⟨40,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨-5,11⟩ ⟨148,48⟩ ⟨0,0⟩ 3)))))
private theorem c_85 : checkTwoVarTree true (212992) (868352) (16384) (16384) (-163840) (884736) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitY3 (.leaf ⟨1,6⟩ ⟨71,-8⟩ ⟨0,0⟩ 6) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,11⟩ ⟨90,-12⟩ ⟨0,0⟩ 3)) (.splitY2 .skip (.leaf ⟨1,6⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨1,11⟩ ⟨92,-4⟩ ⟨0,0⟩ 4) (.leaf ⟨1,12⟩ ⟨126,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,6⟩ ⟨59,-8⟩ ⟨0,0⟩ 5))))
private theorem c_86 : checkTwoVarTree true (245760) (860160) (16384) (8192) (-163840) (884736) (32768) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitY3 (.leaf ⟨0,3⟩ ⟨80,-2⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨1,12⟩ ⟨136,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨-4,11⟩ ⟨132,32⟩ ⟨0,0⟩ 3)) (.leaf ⟨-5,11⟩ ⟨160,56⟩ ⟨0,0⟩ 5)))
private theorem c_87 : checkTwoVarTree true (245760) (876544) (16384) (8192) (-163840) (884736) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitY2 t_86 t_87
private theorem c_88 : checkTwoVarTree true (245760) (868352) (16384) (16384) (-163840) (884736) (32768) (32768) t_88 = true := combine_splitY2 (by decide) c_86 c_87
private def t_89 : TwoVarTree := .splitX2 t_85 t_88
private theorem c_89 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-163840) (884736) (32768) (32768) t_89 = true := combine_splitX2 (by decide) c_85 c_88
private def t_90 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨-1,2⟩ ⟨204,52⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,4⟩ ⟨76,-11⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨30,1⟩ ⟨0,0⟩ 3))) (.leaf ⟨-1,4⟩ ⟨160,56⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨-1,2⟩ ⟨200,72⟩ ⟨0,0⟩ 2) (.leaf ⟨-3,9⟩ ⟨212,64⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))
private theorem c_90 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-163840) (884736) (32768) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitY2 t_89 t_90
private theorem c_91 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-163840) (884736) (32768) (32768) t_91 = true := combine_splitY2 (by decide) c_89 c_90
private def t_92 : TwoVarTree := .splitX2 t_84 t_91
private theorem c_92 : checkTwoVarTree true (196608) (884736) (65536) (32768) (-163840) (884736) (32768) (32768) t_92 = true := combine_splitX2 (by decide) c_84 c_91
private def t_93 : TwoVarTree := .splitY2 t_77 t_92
private theorem c_93 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-163840) (884736) (32768) (32768) t_93 = true := combine_splitY2 (by decide) c_77 c_92
private def t_94 : TwoVarTree := .splitX3 t_76 t_93
private theorem c_94 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-196608) (884736) (65536) (32768) t_94 = true := combine_splitX3 (by decide) c_76 c_93
private def t_95 : TwoVarTree := .splitY3 t_47 t_94
private theorem c_95 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-196608) (851968) (65536) (65536) t_95 = true := combine_splitY3 (by decide) c_47 c_94
private def t_96 : TwoVarTree := .splitX2 t_42 t_95
private theorem c_96 : checkTwoVarTree true (131072) (851968) (131072) (65536) (-196608) (851968) (65536) (65536) t_96 = true := combine_splitX2 (by decide) c_42 c_95
private def t_97 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨3,-2⟩ 2) (.leaf ⟨0,0⟩ ⟨204,-16⟩ ⟨1,-1⟩ 2)) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨208,-16⟩ ⟨1,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨212,-28⟩ ⟨3,-2⟩ 2)))
private theorem c_97 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-196608) (819200) (65536) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨192,-28⟩ ⟨7,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨7,-3⟩ 3))
private theorem c_98 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-229376) (868352) (32768) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨204,-16⟩ ⟨3,-1⟩ 7) (.splitY2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))) (.splitY3 (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6)) (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨200,-20⟩ ⟨5,-2⟩ 3))))
private theorem c_99 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-229376) (901120) (32768) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitY3 t_98 t_99
private theorem c_100 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-229376) (884736) (32768) (32768) t_100 = true := combine_splitY3 (by decide) c_98 c_99
private def t_101 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨7,-3⟩ 4))
private theorem c_101 : checkTwoVarTree true (32768) (966656) (32768) (16384) (-229376) (884736) (32768) (32768) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitY2 t_100 t_101
private theorem c_102 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-229376) (884736) (32768) (32768) t_102 = true := combine_splitY2 (by decide) c_100 c_101
private def t_103 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨5,-2⟩ 3) (.leafQ3 4)) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨3,-1⟩ 2)) (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨176,-8⟩ ⟨11,-4⟩ 4) (.leafQ3 3)) (.splitY2 (.leafQ3 6) (.leafQ3 3))) (.leafQ3 5)))
private theorem c_103 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-163840) (884736) (32768) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitX3 t_102 t_103
private theorem c_104 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-196608) (884736) (65536) (32768) t_104 = true := combine_splitX3 (by decide) c_102 c_103
private def t_105 : TwoVarTree := .splitY3 t_97 t_104
private theorem c_105 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-196608) (851968) (65536) (65536) t_105 = true := combine_splitY3 (by decide) c_97 c_104
private def t_106 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨204,-16⟩ ⟨2,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨5,-3⟩ 3)) (.leaf ⟨-1,3⟩ ⟨200,16⟩ ⟨0,0⟩ 3))
private theorem c_106 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-196608) (819200) (65536) (32768) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨208,-4⟩ ⟨2,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 7)) (.leaf ⟨0,2⟩ ⟨150,-12⟩ ⟨1,-1⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6) (.leaf ⟨0,2⟩ ⟨73,-8⟩ ⟨0,0⟩ 4)) (.leaf ⟨-2,3⟩ ⟨204,4⟩ ⟨0,0⟩ 3)))
private theorem c_107 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-229376) (884736) (32768) (32768) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨3,-2⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨184,0⟩ ⟨11,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨176,-4⟩ ⟨11,-4⟩ 3))) (.splitY2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨192,-40⟩ ⟨5,-3⟩ 3)))
private theorem c_108 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-163840) (884736) (32768) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitX3 t_107 t_108
private theorem c_109 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-196608) (884736) (65536) (32768) t_109 = true := combine_splitX3 (by decide) c_107 c_108
private def t_110 : TwoVarTree := .splitY3 t_106 t_109
private theorem c_110 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-196608) (851968) (65536) (65536) t_110 = true := combine_splitY3 (by decide) c_106 c_109
private def t_111 : TwoVarTree := (.splitY3 (.leaf ⟨-7,14⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨6,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨140,0⟩ ⟨3,-1⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨1,-1⟩ 2))))
private theorem c_111 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-196608) (851968) (65536) (65536) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := .splitY2 t_110 t_111
private theorem c_112 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-196608) (851968) (65536) (65536) t_112 = true := combine_splitY2 (by decide) c_110 c_111
private def t_113 : TwoVarTree := .splitX2 t_105 t_112
private theorem c_113 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-196608) (851968) (65536) (65536) t_113 = true := combine_splitX2 (by decide) c_105 c_112
private def t_114 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨212,-28⟩ ⟨3,-2⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨3,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨1,-1⟩ 2))) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨0,0⟩ ⟨208,-28⟩ ⟨3,-2⟩ 3)))
private theorem c_114 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (-196608) (851968) (65536) (65536) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨208,-16⟩ ⟨1,-1⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨2,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨3,-2⟩ 2))) (.splitY3 (.leaf ⟨-7,13⟩ ⟨128,0⟩ ⟨0,0⟩ 1) (.leaf ⟨0,0⟩ ⟨208,-16⟩ ⟨1,-1⟩ 2)))
private theorem c_115 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (-196608) (851968) (65536) (65536) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := .splitX2 t_114 t_115
private theorem c_116 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-196608) (851968) (65536) (65536) t_116 = true := combine_splitX2 (by decide) c_114 c_115
private def t_117 : TwoVarTree := .splitY2 t_113 t_116
private theorem c_117 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-196608) (851968) (65536) (65536) t_117 = true := combine_splitY2 (by decide) c_113 c_116
private def t_118 : TwoVarTree := (.splitX3 (.leaf ⟨0,1⟩ ⟨200,20⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨200,36⟩ ⟨0,0⟩ 3))
private theorem c_118 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-196608) (819200) (65536) (32768) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,2⟩ ⟨148,-4⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨-2,7⟩ ⟨210,48⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,2⟩ ⟨148,12⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨0,2⟩ ⟨212,-4⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨192,-44⟩ ⟨4,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨144,-10⟩ ⟨1,-1⟩ 6)))
private theorem c_119 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-196608) (884736) (65536) (32768) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := .splitY3 t_118 t_119
private theorem c_120 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-196608) (851968) (65536) (65536) t_120 = true := combine_splitY3 (by decide) c_118 c_119
private def t_121 : TwoVarTree := (.splitY3 (.leaf ⟨-2,15⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨5,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨144,-10⟩ ⟨5,-3⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨5,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨1,-1⟩ 2))))
private theorem c_121 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-196608) (851968) (65536) (65536) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := .splitY2 t_120 t_121
private theorem c_122 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-196608) (851968) (65536) (65536) t_122 = true := combine_splitY2 (by decide) c_120 c_121
private def t_123 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨200,-24⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨1,-1⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨-1,4⟩ ⟨160,56⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,2⟩ ⟨208,76⟩ ⟨0,0⟩ 2)) (.leaf ⟨-1,1⟩ ⟨148,60⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨144,-10⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,2⟩ ⟨216,-16⟩ ⟨8,-5⟩ 6))))
private theorem c_123 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-196608) (851968) (65536) (65536) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨204,28⟩ ⟨2,-1⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,4⟩ ⟨4,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨184,84⟩ ⟨3,-1⟩ 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))
private theorem c_124 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-196608) (851968) (65536) (65536) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := .splitY2 t_123 t_124
private theorem c_125 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-196608) (851968) (65536) (65536) t_125 = true := combine_splitY2 (by decide) c_123 c_124
private def t_126 : TwoVarTree := .splitX2 t_122 t_125
private theorem c_126 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-196608) (851968) (65536) (65536) t_126 = true := combine_splitX2 (by decide) c_122 c_125
private def t_127 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨1,-1⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨5,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨208,-16⟩ ⟨2,-1⟩ 2))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨1,-1⟩ 2)))
private theorem c_127 : checkTwoVarTree true (163840) (1015808) (32768) (32768) (-196608) (851968) (65536) (65536) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨204,28⟩ ⟨2,-1⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨212,-20⟩ ⟨4,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨1,-1⟩ 2))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨204,28⟩ ⟨2,-1⟩ 2)))
private theorem c_128 : checkTwoVarTree true (229376) (1015808) (32768) (32768) (-196608) (851968) (65536) (65536) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := .splitX2 t_127 t_128
private theorem c_129 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-196608) (851968) (65536) (65536) t_129 = true := combine_splitX2 (by decide) c_127 c_128
private def t_130 : TwoVarTree := .splitY2 t_126 t_129
private theorem c_130 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-196608) (851968) (65536) (65536) t_130 = true := combine_splitY2 (by decide) c_126 c_129
private def t_131 : TwoVarTree := .splitX2 t_117 t_130
private theorem c_131 : checkTwoVarTree true (131072) (983040) (131072) (65536) (-196608) (851968) (65536) (65536) t_131 = true := combine_splitX2 (by decide) c_117 c_130
private def t_132 : TwoVarTree := .splitY2 t_96 t_131
private theorem c_132 : checkTwoVarTree true (131072) (917504) (131072) (131072) (-196608) (851968) (65536) (65536) t_132 = true := combine_splitY2 (by decide) c_96 c_131

def s3_tree_290 : TwoVarTree := t_132
theorem s3_cert_290 : checkTwoVarTree true (131072) (917504) (131072) (131072) (-196608) (851968) (65536) (65536) s3_tree_290 = true := c_132

end DualSmale
