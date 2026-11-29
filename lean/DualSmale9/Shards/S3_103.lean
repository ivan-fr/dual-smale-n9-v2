import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.leafQ3 3) (.leafQ3 2))) (.splitY2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_0 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (-229376) (950272) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 2)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 2)))
private theorem c_1 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (-163840) (933888) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.leafQ3 4) (.leafQ3 2)))
private theorem c_2 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (-163840) (966656) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (-163840) (950272) (32768) (32768) t_3 = true := combine_splitY3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitX3 t_0 t_3
private theorem c_4 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (-196608) (950272) (65536) (32768) t_4 = true := combine_splitX3 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitY2 .skip (.leafQ3 3)) .skip))
private theorem c_5 : checkTwoVarTree true (-589824) (589824) (65536) (65536) (-196608) (950272) (65536) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (-196608) (950272) (65536) (32768) t_6 = true := combine_splitX2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 2)) (.splitX2 (.leafQ3 4) (.leafQ3 2))) (.splitY2 (.leafQ3 4) (.leafQ3 4)))
private theorem c_7 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-229376) (950272) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 5)) (.leafQ3 3)) (.splitX2 (.splitX3 (.leafQ3 3) (.splitY3 (.leaf ⟨0,0⟩ ⟨29,-27⟩ ⟨128,0⟩ 8) (.leafQ3 3))) (.leafQ3 3)))
private theorem c_8 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-163840) (933888) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 6) (.leafQ3 2)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 2)))
private theorem c_9 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-163840) (966656) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY3 t_8 t_9
private theorem c_10 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-163840) (950272) (32768) (32768) t_10 = true := combine_splitY3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitX3 t_7 t_10
private theorem c_11 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-196608) (950272) (65536) (32768) t_11 = true := combine_splitX3 (by decide) c_7 c_10
private def t_12 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_12 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-196608) (950272) (65536) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (-196608) (950272) (65536) (32768) t_13 = true := combine_splitX2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitY2 t_6 t_13
private theorem c_14 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-196608) (950272) (65536) (32768) t_14 = true := combine_splitY2 (by decide) c_6 c_13
private def t_15 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) .skip) (.splitY3 (.splitY2 .skip (.leafQ3 4)) .skip)) .skip)
private theorem c_15 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (-196608) (1015808) (65536) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.splitY2 (.leafQ3 5) (.splitX2 (.leafQ3 3) (.leafQ3 2))) (.leafQ3 5))) (.splitX3 (.leafQ3 4) (.leafQ3 8)))
private theorem c_16 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (-196608) (1015808) (65536) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-196608) (1015808) (65536) (32768) t_17 = true := combine_splitY2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitY3 t_14 t_17
private theorem c_18 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-196608) (983040) (65536) (65536) t_18 = true := combine_splitY3 (by decide) c_14 c_17
private def t_19 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 4)) (.leafQ3 3)) (.splitX2 (.splitX3 (.leafQ3 5) (.splitY3 (.leaf ⟨1,1⟩ ⟨13,-12⟩ ⟨218,44⟩ 5) (.leafQ3 3))) (.leafQ3 4)))
private theorem c_19 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (-98304) (933888) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 6) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 2)))
private theorem c_20 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (-98304) (966656) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitY3 t_19 t_20
private theorem c_21 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (-98304) (950272) (32768) (32768) t_21 = true := combine_splitY3 (by decide) c_19 c_20
private def t_22 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 5) (.leafQ3 6)) (.leafQ3 4))
private theorem c_22 : checkTwoVarTree true (-720896) (557056) (65536) (32768) (-32768) (933888) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leaf ⟨1,1⟩ ⟨10,-9⟩ ⟨218,12⟩ 6)) (.leafQ3 4)) (.splitY3 (.splitY2 (.leafQ3 4) (.leaf ⟨1,1⟩ ⟨12,-10⟩ ⟨218,58⟩ 4)) (.leafQ3 4))) (.splitX3 (.leafQ3 2) (.leafQ3 3)))
private theorem c_23 : checkTwoVarTree true (-720896) (622592) (65536) (32768) (-32768) (933888) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (-32768) (933888) (32768) (16384) t_24 = true := combine_splitY2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 4)) (.leafQ3 3)))
private theorem c_25 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (-32768) (966656) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (-32768) (950272) (32768) (32768) t_26 = true := combine_splitY3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitX3 t_21 t_26
private theorem c_27 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (-65536) (950272) (65536) (32768) t_27 = true := combine_splitX3 (by decide) c_21 c_26
private def t_28 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 4)) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) .skip)) .skip))
private theorem c_28 : checkTwoVarTree true (-589824) (589824) (65536) (65536) (-65536) (950272) (65536) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (-65536) (950272) (65536) (32768) t_29 = true := combine_splitX2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leafQ3 4)) (.splitY3 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 8) (.leafQ3 8))) (.splitX3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_30 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (-98304) (933888) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨41,-50⟩ ⟨192,8⟩ 4) (.leaf ⟨1,1⟩ ⟨21,-35⟩ ⟨192,-40⟩ 3)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨137,152⟩ 7))) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨33,-42⟩ ⟨148,8⟩ 4) (.leaf ⟨1,1⟩ ⟨21,-27⟩ ⟨176,-16⟩ 3)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨36,-51⟩ ⟨128,0⟩ 3)))) (.splitX3 (.leafQ3 2) (.leafQ3 3)))
private theorem c_31 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (-98304) (933888) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-98304) (933888) (32768) (16384) t_32 = true := combine_splitY2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 4)) (.leafQ3 3)) (.splitX2 (.splitX3 (.leafQ3 5) (.splitY3 (.splitY2 (.leaf ⟨1,2⟩ ⟨21,-26⟩ ⟨212,-18⟩ 7) (.leaf ⟨0,0⟩ ⟨64,-2⟩ ⟨141,166⟩ 4)) (.leafQ3 4))) (.leafQ3 4)))
private theorem c_33 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-98304) (966656) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-98304) (950272) (32768) (32768) t_34 = true := combine_splitY3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨19,-16⟩ ⟨218,38⟩ 3) (.leaf ⟨1,1⟩ ⟨12,-14⟩ ⟨218,0⟩ 3)) (.leaf ⟨1,1⟩ ⟨21,-23⟩ ⟨216,16⟩ 4)) (.splitY2 (.leaf ⟨1,1⟩ ⟨11,-14⟩ ⟨218,-10⟩ 5) (.splitX2 (.leaf ⟨1,2⟩ ⟨16,-18⟩ ⟨194,-4⟩ 5) (.leaf ⟨1,2⟩ ⟨12,-14⟩ ⟨208,-20⟩ 5))))
private theorem c_35 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (-49152) (933888) (16384) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨8,-12⟩ ⟨146,-6⟩ 4) (.leaf ⟨1,1⟩ ⟨16,-19⟩ ⟨216,4⟩ 6)) (.leaf ⟨1,1⟩ ⟨13,-13⟩ ⟨218,14⟩ 7))
private theorem c_36 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (-16384) (933888) (16384) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX3 t_35 t_36
private theorem c_37 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (-32768) (933888) (32768) (16384) t_37 = true := combine_splitX3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitX3 (.leafQ3 3) (.leafQ3 4))
private theorem c_38 : checkTwoVarTree true (-688128) (688128) (32768) (32768) (-32768) (933888) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (-32768) (933888) (32768) (16384) t_39 = true := combine_splitX2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨37,-52⟩ ⟨160,0⟩ 4) (.leaf ⟨0,0⟩ ⟨11,-16⟩ ⟨56,6⟩ 5)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨40,-49⟩ ⟨128,0⟩ 3))) (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨28,-55⟩ ⟨152,-6⟩ 5) (.leaf ⟨0,0⟩ ⟨31,-44⟩ ⟨108,0⟩ 3)) (.splitY2 (.leaf ⟨1,1⟩ ⟨17,-22⟩ ⟨200,-12⟩ 4) (.leaf ⟨0,0⟩ ⟨31,-54⟩ ⟨154,0⟩ 4))))
private theorem c_40 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (-32768) (933888) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX3 (.leafQ3 6) (.splitY3 (.leaf ⟨1,1⟩ ⟨12,-19⟩ ⟨178,-34⟩ 5) (.leafQ3 3)))
private theorem c_41 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (-32768) (933888) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (-32768) (933888) (32768) (16384) t_42 = true := combine_splitX2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitY2 t_39 t_42
private theorem c_43 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-32768) (933888) (32768) (16384) t_43 = true := combine_splitY2 (by decide) c_39 c_42
private def t_44 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨12,-14⟩ ⟨218,-2⟩ 4) (.leafQ3 3)) (.splitY3 (.leaf ⟨1,1⟩ ⟨13,-12⟩ ⟨218,30⟩ 4) (.leafQ3 3))) (.leafQ3 5))
private theorem c_44 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (-32768) (966656) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨23,-33⟩ ⟨140,8⟩ 8) (.leaf ⟨1,1⟩ ⟨24,-31⟩ ⟨160,0⟩ 3)) (.leafQ3 8)) (.splitY3 (.splitY2 (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨1,1⟩ ⟨19,-26⟩ ⟨188,-20⟩ 3)) (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 5))) (.splitX3 (.leafQ3 2) (.leafQ3 3)))
private theorem c_45 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (-32768) (966656) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-32768) (966656) (32768) (16384) t_46 = true := combine_splitY2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitY3 t_43 t_46
private theorem c_47 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-32768) (950272) (32768) (32768) t_47 = true := combine_splitY3 (by decide) c_43 c_46
private def t_48 : TwoVarTree := .splitX3 t_34 t_47
private theorem c_48 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-65536) (950272) (65536) (32768) t_48 = true := combine_splitX3 (by decide) c_34 c_47
private def t_49 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.leafQ3 4))
private theorem c_49 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-98304) (950272) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 2)) (.splitX2 (.leafQ3 4) (.leafQ3 2))) (.splitY2 (.leafQ3 3) (.leafQ3 4)))
private theorem c_50 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-32768) (950272) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitX3 t_49 t_50
private theorem c_51 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-65536) (950272) (65536) (32768) t_51 = true := combine_splitX3 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitX2 t_48 t_51
private theorem c_52 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (-65536) (950272) (65536) (32768) t_52 = true := combine_splitX2 (by decide) c_48 c_51
private def t_53 : TwoVarTree := .splitY2 t_29 t_52
private theorem c_53 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-65536) (950272) (65536) (32768) t_53 = true := combine_splitY2 (by decide) c_29 c_52
private def t_54 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) .skip)) (.splitY2 .skip (.leafQ3 4))) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.leafQ3 5) .skip)) (.splitY2 .skip (.leafQ3 6)))) .skip)
private theorem c_54 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (-65536) (1015808) (65536) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 6) (.leafQ3 2)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 2))) (.splitY2 (.leafQ3 5) (.splitX2 (.leafQ3 3) (.leafQ3 2))))
private theorem c_55 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-98304) (1015808) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3)) (.splitX2 (.splitX3 (.leafQ3 4) (.splitY3 (.leaf ⟨1,1⟩ ⟨11,-19⟩ ⟨214,-52⟩ 4) (.leafQ3 3))) (.leafQ3 3)))
private theorem c_56 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-32768) (999424) (32768) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 2)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 2)))
private theorem c_57 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-32768) (1032192) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY3 t_56 t_57
private theorem c_58 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-32768) (1015808) (32768) (32768) t_58 = true := combine_splitY3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitX3 t_55 t_58
private theorem c_59 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-65536) (1015808) (65536) (32768) t_59 = true := combine_splitX3 (by decide) c_55 c_58
private def t_60 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_60 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-65536) (1015808) (65536) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitX2 t_59 t_60
private theorem c_61 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (-65536) (1015808) (65536) (32768) t_61 = true := combine_splitX2 (by decide) c_59 c_60
private def t_62 : TwoVarTree := .splitY2 t_54 t_61
private theorem c_62 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-65536) (1015808) (65536) (32768) t_62 = true := combine_splitY2 (by decide) c_54 c_61
private def t_63 : TwoVarTree := .splitY3 t_53 t_62
private theorem c_63 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-65536) (983040) (65536) (65536) t_63 = true := combine_splitY3 (by decide) c_53 c_62
private def t_64 : TwoVarTree := .splitX3 t_18 t_63
private theorem c_64 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-131072) (983040) (131072) (65536) t_64 = true := combine_splitX3 (by decide) c_18 c_63

def s3_tree_103 : TwoVarTree := t_64
theorem s3_cert_103 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-131072) (983040) (131072) (65536) s3_tree_103 = true := c_64

end DualSmale
