import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (-983040) (589824) (65536) (65536) (-131072) (851968) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_1 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-196608) (819200) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.leaf ⟨63,-2⟩ ⟨-1,1⟩ ⟨0,0⟩ 2)
private theorem c_2 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (-229376) (868352) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨15,-42⟩ ⟨64,0⟩ 5) (.splitY3 (.leaf ⟨0,0⟩ ⟨39,-53⟩ ⟨134,14⟩ 3) (.leaf ⟨1,0⟩ ⟨19,-28⟩ ⟨204,-40⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨43,-79⟩ ⟨128,-16⟩ 4) (.splitY3 (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨99,152⟩ 2) (.leaf ⟨0,0⟩ ⟨80,-4⟩ ⟨107,142⟩ 3))))
private theorem c_3 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (-245760) (901120) (16384) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨63,112⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨112,8⟩ ⟨71,126⟩ 4) (.leaf ⟨0,0⟩ ⟨48,-77⟩ ⟨128,0⟩ 5)))
private theorem c_4 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (-212992) (901120) (16384) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (-229376) (901120) (32768) (16384) t_5 = true := combine_splitX3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leafQ3 4)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)))
private theorem c_6 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (-229376) (901120) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (-229376) (901120) (32768) (16384) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitY3 t_2 t_7
private theorem c_8 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (-229376) (884736) (32768) (32768) t_8 = true := combine_splitY3 (by decide) c_2 c_7
private def t_9 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨5,6⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨41,-63⟩ ⟨136,-4⟩ 6) (.leaf ⟨0,0⟩ ⟨24,-1⟩ ⟨21,31⟩ 4)))) .skip)
private theorem c_9 : checkTwoVarTree true (-884736) (622592) (32768) (32768) (-229376) (884736) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.leaf ⟨32,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)
private theorem c_10 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (-229376) (868352) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.leafQ3 6) (.leafQ3 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨36,-51⟩ ⟨128,0⟩ 4) (.leafQ3 2))) (.splitY2 (.splitY3 (.leaf ⟨64,7⟩ ⟨-2,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨23,-34⟩ ⟨212,-36⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨96,4⟩ ⟨115,145⟩ 8) (.leafQ3 3))))
private theorem c_11 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (-229376) (901120) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY3 t_10 t_11
private theorem c_12 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (-229376) (884736) (32768) (32768) t_12 = true := combine_splitY3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitX2 t_9 t_12
private theorem c_13 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (-229376) (884736) (32768) (32768) t_13 = true := combine_splitX2 (by decide) c_9 c_12
private def t_14 : TwoVarTree := .splitY2 t_8 t_13
private theorem c_14 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-229376) (884736) (32768) (32768) t_14 = true := combine_splitY2 (by decide) c_8 c_13
private def t_15 : TwoVarTree := (.splitY2 (.leaf ⟨62,0⟩ ⟨-1,1⟩ ⟨0,0⟩ 4) (.splitX2 (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨46,-2⟩ ⟨35,56⟩ 4) (.leaf ⟨0,0⟩ ⟨92,10⟩ ⟨46,115⟩ 4)))) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_15 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-163840) (884736) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX3 t_14 t_15
private theorem c_16 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-196608) (884736) (65536) (32768) t_16 = true := combine_splitX3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitY3 t_1 t_16
private theorem c_17 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-196608) (851968) (65536) (65536) t_17 = true := combine_splitY3 (by decide) c_1 c_16
private def t_18 : TwoVarTree := (.splitY2 (.leaf ⟨64,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 6) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)))
private theorem c_18 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-65536) (851968) (65536) (65536) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-131072) (851968) (131072) (65536) t_19 = true := combine_splitX3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitX2 t_0 t_19
private theorem c_20 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (-131072) (851968) (131072) (65536) t_20 = true := combine_splitX2 (by decide) c_0 c_19
private def t_21 : TwoVarTree := .skip
private theorem c_21 : checkTwoVarTree true (-983040) (720896) (65536) (65536) (-131072) (851968) (131072) (65536) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .skip
private theorem c_22 : checkTwoVarTree true (-884736) (688128) (32768) (32768) (-196608) (851968) (65536) (65536) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitY3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨11,10⟩ 3)) (.splitX3 (.splitX2 .skip (.leafQ3 2)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨129,151⟩ 8)))) (.splitX2 .skip (.splitY3 (.leaf ⟨-2,0⟩ ⟨200,0⟩ ⟨10,11⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨36,-49⟩ ⟨130,0⟩ 8) (.leaf ⟨0,0⟩ ⟨41,-81⟩ ⟨128,0⟩ 3))))))
private theorem c_23 : checkTwoVarTree true (-819200) (671744) (32768) (16384) (-196608) (851968) (65536) (65536) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨43,-46⟩ ⟨192,-8⟩ 4) (.leaf ⟨0,0⟩ ⟨54,0⟩ ⟨86,95⟩ 3))) .skip)) (.splitX2 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨9,12⟩ 5) .skip))))
private theorem c_24 : checkTwoVarTree true (-819200) (704512) (32768) (16384) (-196608) (851968) (65536) (65536) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (-196608) (851968) (65536) (65536) t_25 = true := combine_splitY2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitX2 t_22 t_25
private theorem c_26 : checkTwoVarTree true (-851968) (688128) (65536) (32768) (-196608) (851968) (65536) (65536) t_26 = true := combine_splitX2 (by decide) c_22 c_25
private def t_27 : TwoVarTree := (.splitX2 .skip (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨8,13⟩ 5) .skip)) (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨65,-126⟩ ⟨144,0⟩ 2) (.leaf ⟨0,0⟩ ⟨59,-120⟩ ⟨176,0⟩ 3))) .skip))))))
private theorem c_27 : checkTwoVarTree true (-851968) (688128) (65536) (32768) (-65536) (851968) (65536) (65536) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX3 t_26 t_27
private theorem c_28 : checkTwoVarTree true (-851968) (688128) (65536) (32768) (-131072) (851968) (131072) (65536) t_28 = true := combine_splitX3 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .skip
private theorem c_29 : checkTwoVarTree true (-851968) (753664) (65536) (32768) (-131072) (851968) (131072) (65536) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (-131072) (851968) (131072) (65536) t_30 = true := combine_splitY2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitX2 t_21 t_30
private theorem c_31 : checkTwoVarTree true (-917504) (720896) (131072) (65536) (-131072) (851968) (131072) (65536) t_31 = true := combine_splitX2 (by decide) c_21 c_30
private def t_32 : TwoVarTree := .splitY2 t_20 t_31
private theorem c_32 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (-131072) (851968) (131072) (65536) t_32 = true := combine_splitY2 (by decide) c_20 c_31
private def t_33 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)
private theorem c_33 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-196608) (819200) (65536) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 2)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 2))))
private theorem c_34 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (-229376) (884736) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitX3 (.leafQ3 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leafQ3 4))))
private theorem c_35 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (-163840) (884736) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX3 t_34 t_35
private theorem c_36 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (-196608) (884736) (65536) (32768) t_36 = true := combine_splitX3 (by decide) c_34 c_35
private def t_37 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.leafQ3 2))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.leafQ3 4))))
private theorem c_37 : checkTwoVarTree true (-589824) (589824) (65536) (65536) (-196608) (884736) (65536) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (-196608) (884736) (65536) (32768) t_38 = true := combine_splitX2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leafQ3 3)))
private theorem c_39 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-229376) (868352) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 2)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 4)) (.leafQ3 2)))
private theorem c_40 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-229376) (901120) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY3 t_39 t_40
private theorem c_41 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-229376) (884736) (32768) (32768) t_41 = true := combine_splitY3 (by decide) c_39 c_40
private def t_42 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_42 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-163840) (868352) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leafQ3 8))) (.leafQ3 5))
private theorem c_43 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (-163840) (901120) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨45,-44⟩ ⟨128,0⟩ 6) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6) (.leaf ⟨0,0⟩ ⟨39,-49⟩ ⟨128,0⟩ 3))) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨11,11⟩ 3))) (.splitX3 (.leafQ3 2) (.leafQ3 3)))
private theorem c_44 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (-163840) (901120) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitY2 t_43 t_44
private theorem c_45 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-163840) (901120) (32768) (16384) t_45 = true := combine_splitY2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitY3 t_42 t_45
private theorem c_46 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-163840) (884736) (32768) (32768) t_46 = true := combine_splitY3 (by decide) c_42 c_45
private def t_47 : TwoVarTree := .splitX3 t_41 t_46
private theorem c_47 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-196608) (884736) (65536) (32768) t_47 = true := combine_splitX3 (by decide) c_41 c_46
private def t_48 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leafQ3 5)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leafQ3 3) (.leafQ3 3))))
private theorem c_48 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-196608) (884736) (65536) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX2 t_47 t_48
private theorem c_49 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (-196608) (884736) (65536) (32768) t_49 = true := combine_splitX2 (by decide) c_47 c_48
private def t_50 : TwoVarTree := .splitY2 t_38 t_49
private theorem c_50 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-196608) (884736) (65536) (32768) t_50 = true := combine_splitY2 (by decide) c_38 c_49
private def t_51 : TwoVarTree := .splitY3 t_33 t_50
private theorem c_51 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-196608) (851968) (65536) (65536) t_51 = true := combine_splitY3 (by decide) c_33 c_50
private def t_52 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_52 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-65536) (819200) (65536) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)))
private theorem c_53 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (-65536) (884736) (65536) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_54 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-98304) (868352) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨10,-26⟩ ⟨134,-32⟩ 4) (.leaf ⟨1,1⟩ ⟨10,-18⟩ ⟨192,-50⟩ 4)) (.leaf ⟨0,0⟩ ⟨39,-51⟩ ⟨184,2⟩ 5)))
private theorem c_55 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (-114688) (901120) (16384) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨10,-18⟩ ⟨144,-24⟩ 5) (.leaf ⟨1,1⟩ ⟨10,-18⟩ ⟨184,-36⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨32,0⟩ ⟨45,60⟩ 3) (.leaf ⟨1,1⟩ ⟨21,-26⟩ ⟨204,-8⟩ 3))))
private theorem c_56 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (-81920) (901120) (16384) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitX3 t_55 t_56
private theorem c_57 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (-98304) (901120) (32768) (16384) t_57 = true := combine_splitX3 (by decide) c_55 c_56
private def t_58 : TwoVarTree := (.splitX3 (.leafQ3 3) (.leafQ3 5))
private theorem c_58 : checkTwoVarTree true (-688128) (688128) (32768) (32768) (-98304) (901120) (32768) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (-98304) (901120) (32768) (16384) t_59 = true := combine_splitX2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨5,6⟩ 2) (.leaf ⟨0,0⟩ ⟨72,6⟩ ⟨101,154⟩ 8)) (.splitX2 (.leaf ⟨0,0⟩ ⟨120,0⟩ ⟨5,6⟩ 2) (.leaf ⟨0,0⟩ ⟨33,-50⟩ ⟨128,0⟩ 4))) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨5,6⟩ 3)))
private theorem c_60 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (-98304) (901120) (32768) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitX3 (.leafQ3 5) (.splitY3 (.splitY2 (.leafQ3 4) (.leaf ⟨0,0⟩ ⟨24,-29⟩ ⟨136,-8⟩ 4)) (.leafQ3 4)))
private theorem c_61 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (-98304) (901120) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX2 t_60 t_61
private theorem c_62 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (-98304) (901120) (32768) (16384) t_62 = true := combine_splitX2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .splitY2 t_59 t_62
private theorem c_63 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-98304) (901120) (32768) (16384) t_63 = true := combine_splitY2 (by decide) c_59 c_62
private def t_64 : TwoVarTree := .splitY3 t_54 t_63
private theorem c_64 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-98304) (884736) (32768) (32768) t_64 = true := combine_splitY3 (by decide) c_54 c_63
private def t_65 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)
private theorem c_65 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (-32768) (884736) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨51,-73⟩ ⟨128,0⟩ 3) (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨68,109⟩ 4))) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨5,6⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨65,110⟩ 3) (.leaf ⟨0,0⟩ ⟨43,-80⟩ ⟨128,0⟩ 3)))) (.splitX2 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨184,0⟩ ⟨8,13⟩ 5) .skip)))
private theorem c_66 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (-32768) (884736) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_67 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (-32768) (868352) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨25,-30⟩ ⟨128,0⟩ 6) (.leaf ⟨0,0⟩ ⟨42,0⟩ ⟨84,97⟩ 4)) (.splitY2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨52,16⟩ ⟨77,181⟩ 4))) (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨0,0⟩ ⟨33,-51⟩ ⟨168,-16⟩ 4)) (.splitY2 (.leafQ3 7) (.leaf ⟨1,2⟩ ⟨21,-26⟩ ⟨178,-10⟩ 4))))
private theorem c_68 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (-32768) (901120) (32768) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitY3 t_67 t_68
private theorem c_69 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (-32768) (884736) (32768) (32768) t_69 = true := combine_splitY3 (by decide) c_67 c_68
private def t_70 : TwoVarTree := .splitX2 t_66 t_69
private theorem c_70 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (-32768) (884736) (32768) (32768) t_70 = true := combine_splitX2 (by decide) c_66 c_69
private def t_71 : TwoVarTree := .splitY2 t_65 t_70
private theorem c_71 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-32768) (884736) (32768) (32768) t_71 = true := combine_splitY2 (by decide) c_65 c_70
private def t_72 : TwoVarTree := .splitX3 t_64 t_71
private theorem c_72 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-65536) (884736) (65536) (32768) t_72 = true := combine_splitX3 (by decide) c_64 c_71
private def t_73 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 2)) (.splitX2 (.leafQ3 4) (.leafQ3 2))))
private theorem c_73 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-98304) (884736) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 3)) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3))))
private theorem c_74 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-32768) (884736) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX3 t_73 t_74
private theorem c_75 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-65536) (884736) (65536) (32768) t_75 = true := combine_splitX3 (by decide) c_73 c_74
private def t_76 : TwoVarTree := .splitX2 t_72 t_75
private theorem c_76 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (-65536) (884736) (65536) (32768) t_76 = true := combine_splitX2 (by decide) c_72 c_75
private def t_77 : TwoVarTree := .splitY2 t_53 t_76
private theorem c_77 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-65536) (884736) (65536) (32768) t_77 = true := combine_splitY2 (by decide) c_53 c_76
private def t_78 : TwoVarTree := .splitY3 t_52 t_77
private theorem c_78 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-65536) (851968) (65536) (65536) t_78 = true := combine_splitY3 (by decide) c_52 c_77
private def t_79 : TwoVarTree := .splitX3 t_51 t_78
private theorem c_79 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-131072) (851968) (131072) (65536) t_79 = true := combine_splitX3 (by decide) c_51 c_78
private def t_80 : TwoVarTree := .splitX2 t_32 t_79
private theorem c_80 : checkTwoVarTree true (-786432) (655360) (262144) (131072) (-131072) (851968) (131072) (65536) t_80 = true := combine_splitX2 (by decide) c_32 c_79

def s3_tree_100 : TwoVarTree := t_80
theorem s3_cert_100 : checkTwoVarTree true (-786432) (655360) (262144) (131072) (-131072) (851968) (131072) (65536) s3_tree_100 = true := c_80

end DualSmale
