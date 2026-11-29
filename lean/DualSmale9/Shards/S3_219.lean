import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (131072) (655360) (131072) (131072) (-655360) (393216) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip)
private theorem c_1 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-655360) (327680) (131072) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .skip
private theorem c_2 : checkTwoVarTree true (393216) (589824) (131072) (65536) (-720896) (458752) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_3 : checkTwoVarTree true (327680) (720896) (65536) (65536) (-720896) (458752) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_4 : checkTwoVarTree true (458752) (688128) (65536) (32768) (-720896) (458752) (65536) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨128,0⟩ ⟨23,-85⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))))
private theorem c_5 : checkTwoVarTree true (425984) (753664) (32768) (32768) (-720896) (458752) (65536) (65536) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨63,-10⟩ ⟨4,-64⟩ ⟨0,0⟩ 8) (.leaf ⟨25,110⟩ ⟨136,-4⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨15,-127⟩ ⟨0,0⟩ 3)) (.leaf ⟨25,96⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_6 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-720896) (458752) (65536) (65536) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (458752) (753664) (65536) (32768) (-720896) (458752) (65536) (65536) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitY2 t_4 t_7
private theorem c_8 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-720896) (458752) (65536) (65536) t_8 = true := combine_splitY2 (by decide) c_4 c_7
private def t_9 : TwoVarTree := .splitX2 t_3 t_8
private theorem c_9 : checkTwoVarTree true (393216) (720896) (131072) (65536) (-720896) (458752) (65536) (65536) t_9 = true := combine_splitX2 (by decide) c_3 c_8
private def t_10 : TwoVarTree := .splitY2 t_2 t_9
private theorem c_10 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-720896) (458752) (65536) (65536) t_10 = true := combine_splitY2 (by decide) c_2 c_9
private def t_11 : TwoVarTree := .skip
private theorem c_11 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-589824) (458752) (65536) (65536) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX3 t_10 t_11
private theorem c_12 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-655360) (458752) (131072) (65536) t_12 = true := combine_splitX3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitY3 t_1 t_12
private theorem c_13 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-655360) (393216) (131072) (131072) t_13 = true := combine_splitY3 (by decide) c_1 c_12
private def t_14 : TwoVarTree := .splitX2 t_0 t_13
private theorem c_14 : checkTwoVarTree true (262144) (655360) (262144) (131072) (-655360) (393216) (131072) (131072) t_14 = true := combine_splitX2 (by decide) c_0 c_13
private def t_15 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_15 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-655360) (327680) (131072) (65536) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .skip
private theorem c_16 : checkTwoVarTree true (65536) (819200) (65536) (32768) (-720896) (458752) (65536) (65536) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 8))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_17 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-720896) (458752) (65536) (65536) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_18 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-720896) (425984) (65536) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨-5,-13⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨-4,-13⟩ ⟨0,0⟩ 4))
private theorem c_19 : checkTwoVarTree true (98304) (868352) (32768) (16384) (-753664) (491520) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨-5,-13⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨-5,-12⟩ ⟨0,0⟩ 5))
private theorem c_20 : checkTwoVarTree true (81920) (901120) (16384) (16384) (-753664) (491520) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY3 (.leaf ⟨64,0⟩ ⟨-2,-7⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨64,0⟩ ⟨-2,-7⟩ ⟨0,0⟩ 1)))
private theorem c_21 : checkTwoVarTree true (114688) (892928) (16384) (8192) (-753664) (491520) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨198,64⟩ ⟨1,-5⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨11,39⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨0,3⟩ ⟨166,62⟩ ⟨0,-3⟩ 2))) (.leaf ⟨128,0⟩ ⟨-4,-13⟩ ⟨0,0⟩ 1)))
private theorem c_22 : checkTwoVarTree true (114688) (909312) (16384) (8192) (-753664) (491520) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (114688) (901120) (16384) (16384) (-753664) (491520) (32768) (32768) t_23 = true := combine_splitY2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitX2 t_20 t_23
private theorem c_24 : checkTwoVarTree true (98304) (901120) (32768) (16384) (-753664) (491520) (32768) (32768) t_24 = true := combine_splitX2 (by decide) c_20 c_23
private def t_25 : TwoVarTree := .splitY2 t_19 t_24
private theorem c_25 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-753664) (491520) (32768) (32768) t_25 = true := combine_splitY2 (by decide) c_19 c_24
private def t_26 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_26 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-688128) (491520) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX3 t_25 t_26
private theorem c_27 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-720896) (491520) (65536) (32768) t_27 = true := combine_splitX3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitY3 t_18 t_27
private theorem c_28 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-720896) (458752) (65536) (65536) t_28 = true := combine_splitY3 (by decide) c_18 c_27
private def t_29 : TwoVarTree := .splitX2 t_17 t_28
private theorem c_29 : checkTwoVarTree true (65536) (884736) (65536) (32768) (-720896) (458752) (65536) (65536) t_29 = true := combine_splitX2 (by decide) c_17 c_28
private def t_30 : TwoVarTree := .splitY2 t_16 t_29
private theorem c_30 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-720896) (458752) (65536) (65536) t_30 = true := combine_splitY2 (by decide) c_16 c_29
private def t_31 : TwoVarTree := .skip
private theorem c_31 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-589824) (458752) (65536) (65536) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX3 t_30 t_31
private theorem c_32 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-655360) (458752) (131072) (65536) t_32 = true := combine_splitX3 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitY3 t_15 t_32
private theorem c_33 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-655360) (393216) (131072) (131072) t_33 = true := combine_splitY3 (by decide) c_15 c_32
private def t_34 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_34 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-655360) (327680) (131072) (65536) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))))) .skip)
private theorem c_35 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-655360) (458752) (131072) (65536) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.splitY3 (.leaf ⟨64,0⟩ ⟨-2,-7⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.splitY2 (.leaf ⟨64,0⟩ ⟨-3,-14⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨-6,-27⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_36 : checkTwoVarTree true (163840) (868352) (32768) (16384) (-720896) (458752) (65536) (65536) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨-7,-30⟩ ⟨0,0⟩ 3)
private theorem c_37 : checkTwoVarTree true (163840) (901120) (32768) (16384) (-720896) (425984) (65536) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨128,0⟩ ⟨-7,-27⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨-8,-29⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨1,1⟩ ⟨218,76⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,1⟩ ⟨154,46⟩ ⟨1,-2⟩ 4)))
private theorem c_38 : checkTwoVarTree true (147456) (901120) (16384) (16384) (-753664) (491520) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY2 (.leaf ⟨128,0⟩ ⟨-6,-27⟩ ⟨0,0⟩ 7) (.splitY3 (.leaf ⟨0,7⟩ ⟨148,-16⟩ ⟨0,-1⟩ 6) (.splitX3 (.splitX2 (.leaf ⟨1,3⟩ ⟨144,-14⟩ ⟨-1,-2⟩ 3) (.leaf ⟨0,3⟩ ⟨182,88⟩ ⟨0,-5⟩ 3)) (.leaf ⟨0,1⟩ ⟨218,88⟩ ⟨1,-3⟩ 3))))
private theorem c_39 : checkTwoVarTree true (180224) (901120) (16384) (16384) (-753664) (491520) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (163840) (901120) (32768) (16384) (-753664) (491520) (32768) (32768) t_40 = true := combine_splitX2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨-7,-31⟩ ⟨0,0⟩ 1)
private theorem c_41 : checkTwoVarTree true (163840) (901120) (32768) (16384) (-688128) (491520) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (163840) (901120) (32768) (16384) (-720896) (491520) (65536) (32768) t_42 = true := combine_splitX3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitY3 t_37 t_42
private theorem c_43 : checkTwoVarTree true (163840) (901120) (32768) (16384) (-720896) (458752) (65536) (65536) t_43 = true := combine_splitY3 (by decide) c_37 c_42
private def t_44 : TwoVarTree := .splitY2 t_36 t_43
private theorem c_44 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-720896) (458752) (65536) (65536) t_44 = true := combine_splitY2 (by decide) c_36 c_43
private def t_45 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_45 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-720896) (425984) (65536) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 .skip (.leaf ⟨64,0⟩ ⟨-4,-27⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨32,0⟩ ⟨-2,-13⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨17,42⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨-7,-49⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨-8,-53⟩ ⟨0,0⟩ 2))))
private theorem c_46 : checkTwoVarTree true (212992) (868352) (16384) (16384) (-753664) (491520) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨36,123⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨27,125⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨-7,-83⟩ ⟨0,0⟩ 3)) (.leaf ⟨64,0⟩ ⟨-4,-45⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨2,49⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨24,89⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨3,66⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))
private theorem c_47 : checkTwoVarTree true (245760) (868352) (16384) (16384) (-753664) (491520) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-753664) (491520) (32768) (32768) t_48 = true := combine_splitX2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_49 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-688128) (491520) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-720896) (491520) (65536) (32768) t_50 = true := combine_splitX3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitY3 t_45 t_50
private theorem c_51 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-720896) (458752) (65536) (65536) t_51 = true := combine_splitY3 (by decide) c_45 c_50
private def t_52 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨-9,-53⟩ ⟨0,0⟩ 3) (.leaf ⟨1,72⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_52 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-720896) (425984) (65536) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨-2,5⟩ ⟨218,90⟩ ⟨1,-2⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨23,58⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-2,3⟩ ⟨152,80⟩ ⟨1,-4⟩ 4)) (.leaf ⟨-2,4⟩ ⟨218,74⟩ ⟨0,-3⟩ 3))) (.leaf ⟨-2,5⟩ ⟨218,76⟩ ⟨1,-2⟩ 4)) (.splitY2 (.leaf ⟨2,65⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.leaf ⟨0,21⟩ ⟨64,0⟩ ⟨0,0⟩ 4)))
private theorem c_53 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-753664) (491520) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨204,64⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨192,8⟩ ⟨-1,-1⟩ 6))
private theorem c_54 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-688128) (491520) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX3 t_53 t_54
private theorem c_55 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-720896) (491520) (65536) (32768) t_55 = true := combine_splitX3 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitY3 t_52 t_55
private theorem c_56 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-720896) (458752) (65536) (65536) t_56 = true := combine_splitY3 (by decide) c_52 c_55
private def t_57 : TwoVarTree := .splitY2 t_51 t_56
private theorem c_57 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-720896) (458752) (65536) (65536) t_57 = true := combine_splitY2 (by decide) c_51 c_56
private def t_58 : TwoVarTree := .splitX2 t_44 t_57
private theorem c_58 : checkTwoVarTree true (196608) (884736) (65536) (32768) (-720896) (458752) (65536) (65536) t_58 = true := combine_splitX2 (by decide) c_44 c_57
private def t_59 : TwoVarTree := .skip
private theorem c_59 : checkTwoVarTree true (196608) (884736) (65536) (32768) (-589824) (458752) (65536) (65536) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (196608) (884736) (65536) (32768) (-655360) (458752) (131072) (65536) t_60 = true := combine_splitX3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitY2 t_35 t_60
private theorem c_61 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-655360) (458752) (131072) (65536) t_61 = true := combine_splitY2 (by decide) c_35 c_60
private def t_62 : TwoVarTree := .splitY3 t_34 t_61
private theorem c_62 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-655360) (393216) (131072) (131072) t_62 = true := combine_splitY3 (by decide) c_34 c_61
private def t_63 : TwoVarTree := .splitX2 t_33 t_62
private theorem c_63 : checkTwoVarTree true (131072) (851968) (131072) (65536) (-655360) (393216) (131072) (131072) t_63 = true := combine_splitX2 (by decide) c_33 c_62
private def t_64 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_64 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-655360) (327680) (131072) (65536) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨88,0⟩ ⟨-3,-15⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,1⟩ ⟨218,72⟩ ⟨3,-4⟩ 5)) (.leaf ⟨1,1⟩ ⟨218,44⟩ ⟨2,-3⟩ 3)) (.splitY2 (.leaf ⟨2,3⟩ ⟨218,-10⟩ ⟨1,-4⟩ 4) (.leaf ⟨1,3⟩ ⟨140,-18⟩ ⟨0,-1⟩ 5))) (.leaf ⟨128,0⟩ ⟨-3,-15⟩ ⟨0,0⟩ 1)))
private theorem c_65 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-720896) (458752) (65536) (65536) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨-6,-13⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨150,-2⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,2⟩ ⟨218,-34⟩ ⟨1,-2⟩ 2)) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨1,-3⟩ 3)) (.leaf ⟨0,1⟩ ⟨210,36⟩ ⟨1,-1⟩ 5)) (.leaf ⟨1,8⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_66 : checkTwoVarTree true (32768) (966656) (32768) (16384) (-720896) (458752) (65536) (65536) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY2 t_65 t_66
private theorem c_67 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-720896) (458752) (65536) (65536) t_67 = true := combine_splitY2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨-5,-14⟩ ⟨0,0⟩ 2)
private theorem c_68 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-720896) (425984) (65536) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨218,28⟩ ⟨1,-2⟩ 6) (.splitY3 (.leaf ⟨0,1⟩ ⟨218,84⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,1⟩ ⟨218,40⟩ ⟨1,-3⟩ 3))) (.splitY2 (.leaf ⟨0,5⟩ ⟨202,64⟩ ⟨0,-2⟩ 4) (.splitY3 (.leaf ⟨0,1⟩ ⟨218,64⟩ ⟨1,-2⟩ 2) (.leaf ⟨0,1⟩ ⟨218,76⟩ ⟨0,-3⟩ 4)))) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-56⟩ ⟨0,-1⟩ 2)))
private theorem c_69 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-720896) (491520) (65536) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitY3 t_68 t_69
private theorem c_70 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-720896) (458752) (65536) (65536) t_70 = true := combine_splitY3 (by decide) c_68 c_69
private def t_71 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨218,48⟩ ⟨1,-2⟩ 4) (.leaf ⟨6,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨3,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_71 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-720896) (458752) (65536) (65536) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitY2 t_70 t_71
private theorem c_72 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-720896) (458752) (65536) (65536) t_72 = true := combine_splitY2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .splitX2 t_67 t_72
private theorem c_73 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-720896) (458752) (65536) (65536) t_73 = true := combine_splitX2 (by decide) c_67 c_72
private def t_74 : TwoVarTree := .skip
private theorem c_74 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-589824) (458752) (65536) (65536) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX3 t_73 t_74
private theorem c_75 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-655360) (458752) (131072) (65536) t_75 = true := combine_splitX3 (by decide) c_73 c_74
private def t_76 : TwoVarTree := .splitY3 t_64 t_75
private theorem c_76 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-655360) (393216) (131072) (131072) t_76 = true := combine_splitY3 (by decide) c_64 c_75
private def t_77 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_77 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-655360) (327680) (131072) (65536) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨64,0⟩ ⟨-3,-6⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))
private theorem c_78 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (-720896) (458752) (65536) (65536) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,6⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.leaf ⟨0,13⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_79 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (-720896) (458752) (65536) (65536) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitX2 t_78 t_79
private theorem c_80 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-720896) (458752) (65536) (65536) t_80 = true := combine_splitX2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := .skip
private theorem c_81 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-589824) (458752) (65536) (65536) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX3 t_80 t_81
private theorem c_82 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-655360) (458752) (131072) (65536) t_82 = true := combine_splitX3 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .splitY3 t_77 t_82
private theorem c_83 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-655360) (393216) (131072) (131072) t_83 = true := combine_splitY3 (by decide) c_77 c_82
private def t_84 : TwoVarTree := .splitY2 t_76 t_83
private theorem c_84 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-655360) (393216) (131072) (131072) t_84 = true := combine_splitY2 (by decide) c_76 c_83
private def t_85 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_85 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-655360) (327680) (131072) (65536) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨192,48⟩ ⟨0,-1⟩ 4) (.splitY2 (.leaf ⟨0,0⟩ ⟨188,56⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-1⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_86 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-720896) (425984) (65536) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨210,72⟩ ⟨1,-1⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,3⟩ ⟨218,28⟩ ⟨-1,-3⟩ 3) (.leaf ⟨1,1⟩ ⟨218,60⟩ ⟨1,-2⟩ 2)) (.leaf ⟨0,1⟩ ⟨218,84⟩ ⟨1,-2⟩ 2))) (.leaf ⟨0,1⟩ ⟨210,86⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,4⟩ ⟨166,-16⟩ ⟨0,-1⟩ 8)) (.splitX2 (.leaf ⟨0,0⟩ ⟨212,32⟩ ⟨0,-1⟩ 2) (.leaf ⟨1,13⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_87 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-720896) (491520) (65536) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitY3 t_86 t_87
private theorem c_88 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-720896) (458752) (65536) (65536) t_88 = true := combine_splitY3 (by decide) c_86 c_87
private def t_89 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨34,-123⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨212,-64⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨212,48⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_89 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-720896) (458752) (65536) (65536) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitY2 t_88 t_89
private theorem c_90 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-720896) (458752) (65536) (65536) t_90 = true := combine_splitY2 (by decide) c_88 c_89
private def t_91 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitX2 (.leaf ⟨-1,4⟩ ⟨184,16⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,1⟩ ⟨180,32⟩ ⟨0,-1⟩ 4)) (.leaf ⟨1,13⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_91 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-720896) (458752) (65536) (65536) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitY3 (.leaf ⟨1,14⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨212,64⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨204,84⟩ ⟨0,-1⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_92 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-720896) (458752) (65536) (65536) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitY2 t_91 t_92
private theorem c_93 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-720896) (458752) (65536) (65536) t_93 = true := combine_splitY2 (by decide) c_91 c_92
private def t_94 : TwoVarTree := .splitX2 t_90 t_93
private theorem c_94 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-720896) (458752) (65536) (65536) t_94 = true := combine_splitX2 (by decide) c_90 c_93
private def t_95 : TwoVarTree := .skip
private theorem c_95 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-589824) (458752) (65536) (65536) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitX3 t_94 t_95
private theorem c_96 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-655360) (458752) (131072) (65536) t_96 = true := combine_splitX3 (by decide) c_94 c_95
private def t_97 : TwoVarTree := .splitY3 t_85 t_96
private theorem c_97 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-655360) (393216) (131072) (131072) t_97 = true := combine_splitY3 (by decide) c_85 c_96
private def t_98 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_98 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-655360) (327680) (131072) (65536) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.leaf ⟨1,14⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,15⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))) .skip)
private theorem c_99 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-655360) (458752) (131072) (65536) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitY3 t_98 t_99
private theorem c_100 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-655360) (393216) (131072) (131072) t_100 = true := combine_splitY3 (by decide) c_98 c_99
private def t_101 : TwoVarTree := .splitY2 t_97 t_100
private theorem c_101 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-655360) (393216) (131072) (131072) t_101 = true := combine_splitY2 (by decide) c_97 c_100
private def t_102 : TwoVarTree := .splitX2 t_84 t_101
private theorem c_102 : checkTwoVarTree true (131072) (983040) (131072) (65536) (-655360) (393216) (131072) (131072) t_102 = true := combine_splitX2 (by decide) c_84 c_101
private def t_103 : TwoVarTree := .splitY2 t_63 t_102
private theorem c_103 : checkTwoVarTree true (131072) (917504) (131072) (131072) (-655360) (393216) (131072) (131072) t_103 = true := combine_splitY2 (by decide) c_63 c_102
private def t_104 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_104 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-655360) (327680) (131072) (65536) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_105 : checkTwoVarTree true (294912) (802816) (32768) (16384) (-720896) (458752) (65536) (65536) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨-2,-87⟩ ⟨0,0⟩ 4) (.leaf ⟨32,0⟩ ⟨-1,-32⟩ ⟨0,0⟩ 6)) (.splitY2 (.splitY3 (.leaf ⟨-7,126⟩ ⟨128,8⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨112,0⟩ ⟨3,-128⟩ ⟨0,0⟩ 3))) (.leaf ⟨128,0⟩ ⟨3,-128⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_106 : checkTwoVarTree true (294912) (835584) (32768) (16384) (-720896) (458752) (65536) (65536) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitY2 t_105 t_106
private theorem c_107 : checkTwoVarTree true (294912) (819200) (32768) (32768) (-720896) (458752) (65536) (65536) t_107 = true := combine_splitY2 (by decide) c_105 c_106
private def t_108 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨64,0⟩ ⟨4,-43⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨128,0⟩ ⟨13,-86⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨6,117⟩ ⟨128,8⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨18,-127⟩ ⟨0,0⟩ 4)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_108 : checkTwoVarTree true (360448) (802816) (32768) (16384) (-720896) (458752) (65536) (65536) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨4,123⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨104,4⟩ ⟨9,-144⟩ ⟨0,0⟩ 7)) (.leaf ⟨128,0⟩ ⟨16,-127⟩ ⟨0,0⟩ 7)) (.leaf ⟨9,102⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_109 : checkTwoVarTree true (360448) (835584) (32768) (16384) (-720896) (458752) (65536) (65536) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitY2 t_108 t_109
private theorem c_110 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-720896) (458752) (65536) (65536) t_110 = true := combine_splitY2 (by decide) c_108 c_109
private def t_111 : TwoVarTree := .splitX2 t_107 t_110
private theorem c_111 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-720896) (458752) (65536) (65536) t_111 = true := combine_splitX2 (by decide) c_107 c_110
private def t_112 : TwoVarTree := .skip
private theorem c_112 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-589824) (458752) (65536) (65536) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitX3 t_111 t_112
private theorem c_113 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-655360) (458752) (131072) (65536) t_113 = true := combine_splitX3 (by decide) c_111 c_112
private def t_114 : TwoVarTree := .splitY3 t_104 t_113
private theorem c_114 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-655360) (393216) (131072) (131072) t_114 = true := combine_splitY3 (by decide) c_104 c_113
private def t_115 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_115 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-655360) (327680) (131072) (65536) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨-3,-128⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨-5,-128⟩ ⟨0,0⟩ 3) (.leaf ⟨64,0⟩ ⟨-3,-64⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨1,-128⟩ ⟨0,0⟩ 6)) (.leaf ⟨128,0⟩ ⟨-1,-128⟩ ⟨0,0⟩ 2)))
private theorem c_116 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-720896) (458752) (65536) (65536) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨-5,-128⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨-7,-128⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨-1,-128⟩ ⟨0,0⟩ 2)) (.leaf ⟨32,0⟩ ⟨-1,-32⟩ ⟨0,0⟩ 2)))
private theorem c_117 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-720896) (458752) (65536) (65536) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := .splitY2 t_116 t_117
private theorem c_118 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-720896) (458752) (65536) (65536) t_118 = true := combine_splitY2 (by decide) c_116 c_117
private def t_119 : TwoVarTree := (.splitY3 (.leaf ⟨64,0⟩ ⟨5,-64⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨16,0⟩ ⟨1,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨6,67⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨64,0⟩ ⟨5,-64⟩ ⟨0,0⟩ 2)))
private theorem c_119 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-720896) (458752) (65536) (65536) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨208,56⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 3)) (.leaf ⟨2,13⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_120 : checkTwoVarTree true (360448) (901120) (32768) (16384) (-720896) (458752) (65536) (65536) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := .splitY2 t_119 t_120
private theorem c_121 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-720896) (458752) (65536) (65536) t_121 = true := combine_splitY2 (by decide) c_119 c_120
private def t_122 : TwoVarTree := .splitX2 t_118 t_121
private theorem c_122 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-720896) (458752) (65536) (65536) t_122 = true := combine_splitX2 (by decide) c_118 c_121
private def t_123 : TwoVarTree := .skip
private theorem c_123 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-589824) (458752) (65536) (65536) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := .splitX3 t_122 t_123
private theorem c_124 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-655360) (458752) (131072) (65536) t_124 = true := combine_splitX3 (by decide) c_122 c_123
private def t_125 : TwoVarTree := .splitY3 t_115 t_124
private theorem c_125 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-655360) (393216) (131072) (131072) t_125 = true := combine_splitY3 (by decide) c_115 c_124
private def t_126 : TwoVarTree := .splitY2 t_114 t_125
private theorem c_126 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-655360) (393216) (131072) (131072) t_126 = true := combine_splitY2 (by decide) c_114 c_125
private def t_127 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_127 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-655360) (327680) (131072) (65536) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨22,121⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨25,-125⟩ ⟨0,0⟩ 5)) (.leaf ⟨64,-4⟩ ⟨4,-79⟩ ⟨0,0⟩ 7)) (.leaf ⟨128,0⟩ ⟨-3,-127⟩ ⟨0,0⟩ 3)) (.leaf ⟨17,98⟩ ⟨128,0⟩ ⟨0,0⟩ 6)))
private theorem c_128 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-720896) (458752) (65536) (65536) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := (.splitY3 (.leaf ⟨64,0⟩ ⟨12,-63⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨1,94⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨-7,-128⟩ ⟨0,0⟩ 2)) (.leaf ⟨64,0⟩ ⟨12,-63⟩ ⟨0,0⟩ 2)))
private theorem c_129 : checkTwoVarTree true (425984) (835584) (32768) (16384) (-720896) (458752) (65536) (65536) t_129 = true := by decide +kernel
private def t_130 : TwoVarTree := .splitY2 t_128 t_129
private theorem c_130 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-720896) (458752) (65536) (65536) t_130 = true := combine_splitY2 (by decide) c_128 c_129
private def t_131 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨64,0⟩ ⟨19,-61⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨7,93⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨14,25⟩ ⟨218,4⟩ ⟨1,-1⟩ 7)) (.leaf ⟨64,0⟩ ⟨19,-61⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨128,0⟩ ⟨35,-123⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨11,24⟩ ⟨218,16⟩ ⟨1,0⟩ 3) (.leaf ⟨8,21⟩ ⟨78,-10⟩ ⟨0,0⟩ 3)) (.leaf ⟨8,25⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_131 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-720896) (458752) (65536) (65536) t_131 = true := by decide +kernel
private def t_132 : TwoVarTree := .splitX2 t_130 t_131
private theorem c_132 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-720896) (458752) (65536) (65536) t_132 = true := combine_splitX2 (by decide) c_130 c_131
private def t_133 : TwoVarTree := .skip
private theorem c_133 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-589824) (458752) (65536) (65536) t_133 = true := by decide +kernel
private def t_134 : TwoVarTree := .splitX3 t_132 t_133
private theorem c_134 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-655360) (458752) (131072) (65536) t_134 = true := combine_splitX3 (by decide) c_132 c_133
private def t_135 : TwoVarTree := .splitY3 t_127 t_134
private theorem c_135 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-655360) (393216) (131072) (131072) t_135 = true := combine_splitY3 (by decide) c_127 c_134
private def t_136 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_136 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-655360) (327680) (131072) (65536) t_136 = true := by decide +kernel
private def t_137 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨21,-126⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨-18,-127⟩ ⟨0,0⟩ 2) (.leaf ⟨3,4⟩ ⟨214,-36⟩ ⟨0,-1⟩ 8)) (.leaf ⟨7,26⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨4,13⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨188,56⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨200,84⟩ ⟨0,-1⟩ 3)) (.leaf ⟨3,7⟩ ⟨64,0⟩ ⟨0,0⟩ 2))))
private theorem c_137 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-720896) (458752) (65536) (65536) t_137 = true := by decide +kernel
private def t_138 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨32,0⟩ ⟨8,-31⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨192,24⟩ ⟨0,-1⟩ 6) (.leaf ⟨0,0⟩ ⟨200,52⟩ ⟨0,-1⟩ 3)) (.leaf ⟨7,14⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.leaf ⟨5,13⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_138 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-720896) (458752) (65536) (65536) t_138 = true := by decide +kernel
private def t_139 : TwoVarTree := .splitX2 t_137 t_138
private theorem c_139 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-720896) (458752) (65536) (65536) t_139 = true := combine_splitX2 (by decide) c_137 c_138
private def t_140 : TwoVarTree := .skip
private theorem c_140 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-589824) (458752) (65536) (65536) t_140 = true := by decide +kernel
private def t_141 : TwoVarTree := .splitX3 t_139 t_140
private theorem c_141 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-655360) (458752) (131072) (65536) t_141 = true := combine_splitX3 (by decide) c_139 c_140
private def t_142 : TwoVarTree := .splitY3 t_136 t_141
private theorem c_142 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-655360) (393216) (131072) (131072) t_142 = true := combine_splitY3 (by decide) c_136 c_141
private def t_143 : TwoVarTree := .splitY2 t_135 t_142
private theorem c_143 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-655360) (393216) (131072) (131072) t_143 = true := combine_splitY2 (by decide) c_135 c_142
private def t_144 : TwoVarTree := .splitX2 t_126 t_143
private theorem c_144 : checkTwoVarTree true (393216) (851968) (131072) (65536) (-655360) (393216) (131072) (131072) t_144 = true := combine_splitX2 (by decide) c_126 c_143
private def t_145 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_145 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-655360) (327680) (131072) (65536) t_145 = true := by decide +kernel
private def t_146 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨-7,-128⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,56⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨208,72⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-1⟩ 3))) (.splitY3 (.leaf ⟨-4,13⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨-5,12⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_146 : checkTwoVarTree true (294912) (950272) (32768) (32768) (-720896) (458752) (65536) (65536) t_146 = true := by decide +kernel
private def t_147 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨4,13⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨204,84⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,90⟩ ⟨0,-1⟩ 2)) (.leaf ⟨3,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨-2,7⟩ ⟨64,0⟩ ⟨0,0⟩ 5))
private theorem c_147 : checkTwoVarTree true (360448) (950272) (32768) (32768) (-720896) (458752) (65536) (65536) t_147 = true := by decide +kernel
private def t_148 : TwoVarTree := .splitX2 t_146 t_147
private theorem c_148 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-720896) (458752) (65536) (65536) t_148 = true := combine_splitX2 (by decide) c_146 c_147
private def t_149 : TwoVarTree := .skip
private theorem c_149 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-589824) (458752) (65536) (65536) t_149 = true := by decide +kernel
private def t_150 : TwoVarTree := .splitX3 t_148 t_149
private theorem c_150 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-655360) (458752) (131072) (65536) t_150 = true := combine_splitX3 (by decide) c_148 c_149
private def t_151 : TwoVarTree := .splitY3 t_145 t_150
private theorem c_151 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-655360) (393216) (131072) (131072) t_151 = true := combine_splitY3 (by decide) c_145 c_150
private def t_152 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨-1,15⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-4,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) .skip)) .skip))
private theorem c_152 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-655360) (393216) (131072) (131072) t_152 = true := by decide +kernel
private def t_153 : TwoVarTree := .splitY2 t_151 t_152
private theorem c_153 : checkTwoVarTree true (327680) (983040) (65536) (65536) (-655360) (393216) (131072) (131072) t_153 = true := combine_splitY2 (by decide) c_151 c_152
private def t_154 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 8) (.leaf ⟨-3,13⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨-3,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨-1,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip)) .skip)) .skip)
private theorem c_154 : checkTwoVarTree true (458752) (983040) (65536) (65536) (-655360) (393216) (131072) (131072) t_154 = true := by decide +kernel
private def t_155 : TwoVarTree := .splitX2 t_153 t_154
private theorem c_155 : checkTwoVarTree true (393216) (983040) (131072) (65536) (-655360) (393216) (131072) (131072) t_155 = true := combine_splitX2 (by decide) c_153 c_154
private def t_156 : TwoVarTree := .splitY2 t_144 t_155
private theorem c_156 : checkTwoVarTree true (393216) (917504) (131072) (131072) (-655360) (393216) (131072) (131072) t_156 = true := combine_splitY2 (by decide) c_144 c_155
private def t_157 : TwoVarTree := .splitX2 t_103 t_156
private theorem c_157 : checkTwoVarTree true (262144) (917504) (262144) (131072) (-655360) (393216) (131072) (131072) t_157 = true := combine_splitX2 (by decide) c_103 c_156
private def t_158 : TwoVarTree := .splitY2 t_14 t_157
private theorem c_158 : checkTwoVarTree true (262144) (786432) (262144) (262144) (-655360) (393216) (131072) (131072) t_158 = true := combine_splitY2 (by decide) c_14 c_157

def s3_tree_219 : TwoVarTree := t_158
theorem s3_cert_219 : checkTwoVarTree true (262144) (786432) (262144) (262144) (-655360) (393216) (131072) (131072) s3_tree_219 = true := c_158

end DualSmale
