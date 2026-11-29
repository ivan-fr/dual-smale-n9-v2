import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (-983040) (589824) (65536) (65536) (-458752) (819200) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 5) (.leafQ3 3)) (.leafQ3 7))
private theorem c_1 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-491520) (819200) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.splitY2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨96,-85⟩ ⟨128,0⟩ 3))) (.leafQ3 2)) (.splitX2 (.splitY2 (.splitX2 .skip (.leafQ3 2)) .skip) (.leafQ3 2))))
private theorem c_2 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-425984) (819200) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-458752) (819200) (65536) (32768) t_3 = true := combine_splitX3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitX2 t_0 t_3
private theorem c_4 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (-458752) (819200) (65536) (32768) t_4 = true := combine_splitX2 (by decide) c_0 c_3
private def t_5 : TwoVarTree := .skip
private theorem c_5 : checkTwoVarTree true (-983040) (589824) (65536) (65536) (-458752) (884736) (65536) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY3 (.leafQ3 4) (.leafQ3 3))
private theorem c_6 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-491520) (884736) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 2)) (.splitX2 (.leafQ3 4) (.leafQ3 2))) (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 5)))
private theorem c_7 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-425984) (884736) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-458752) (884736) (65536) (32768) t_8 = true := combine_splitX3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitX2 t_5 t_8
private theorem c_9 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (-458752) (884736) (65536) (32768) t_9 = true := combine_splitX2 (by decide) c_5 c_8
private def t_10 : TwoVarTree := .splitY3 t_4 t_9
private theorem c_10 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (-458752) (851968) (65536) (65536) t_10 = true := combine_splitY3 (by decide) c_4 c_9
private def t_11 : TwoVarTree := .skip
private theorem c_11 : checkTwoVarTree true (-983040) (589824) (65536) (65536) (-327680) (851968) (65536) (65536) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY2 (.leaf ⟨64,-2⟩ ⟨-1,1⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_12 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-327680) (819200) (65536) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leafQ3 5) (.leafQ3 4)) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨32,-2⟩ ⟨39,40⟩ 4) (.leaf ⟨0,0⟩ ⟨39,-51⟩ ⟨128,0⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨68,-69⟩ ⟨160,0⟩ 3) (.leaf ⟨0,0⟩ ⟨21,-24⟩ ⟨76,0⟩ 5)))) (.splitX3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_13 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (-360448) (868352) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨45,-44⟩ ⟨148,0⟩ 4))) .skip) (.leafQ3 4))
private theorem c_14 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (-360448) (868352) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-360448) (868352) (32768) (16384) t_15 = true := combine_splitY2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.splitY3 (.leafQ3 6) (.leafQ3 3))) (.leafQ3 3)) (.splitX2 (.splitX3 (.leafQ3 3) (.splitY2 (.leafQ3 5) .skip)) (.leafQ3 3)))
private theorem c_16 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-360448) (901120) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY3 t_15 t_16
private theorem c_17 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-360448) (884736) (32768) (32768) t_17 = true := combine_splitY3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitY2 (.leaf ⟨64,-2⟩ ⟨-1,1⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leafQ3 4) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨80,8⟩ ⟨102,137⟩ 6) (.leafQ3 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨54,0⟩ ⟨109,120⟩ 8))))))
private theorem c_18 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-294912) (868352) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨40,-65⟩ ⟨144,-16⟩ 2) (.leaf ⟨0,0⟩ ⟨39,-59⟩ ⟨152,-2⟩ 3)) (.leafQ3 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨48,-63⟩ ⟨144,-2⟩ 4) (.leafQ3 3)))
private theorem c_19 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (-311296) (901120) (16384) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨46,-79⟩ ⟨128,0⟩ 3) (.splitY3 (.leaf ⟨0,0⟩ ⟨17,-27⟩ ⟨74,4⟩ 3) (.leaf ⟨1,0⟩ ⟨20,-32⟩ ⟨212,-48⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨88,16⟩ ⟨67,121⟩ 4) (.splitY3 (.leaf ⟨0,0⟩ ⟨80,-2⟩ ⟨99,138⟩ 3) (.leaf ⟨0,0⟩ ⟨18,-27⟩ ⟨82,0⟩ 3))))
private theorem c_20 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (-278528) (901120) (16384) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX3 t_19 t_20
private theorem c_21 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (-294912) (901120) (32768) (16384) t_21 = true := combine_splitX3 (by decide) c_19 c_20
private def t_22 : TwoVarTree := (.splitX3 (.leafQ3 3) (.leafQ3 4))
private theorem c_22 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (-294912) (901120) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (-294912) (901120) (32768) (16384) t_23 = true := combine_splitX2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨131,143⟩ 6)) .skip) (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨29,-48⟩ ⟨112,-14⟩ 5)) .skip)) (.splitX3 (.leafQ3 2) (.leafQ3 4)))
private theorem c_24 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (-294912) (901120) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-294912) (901120) (32768) (16384) t_25 = true := combine_splitY2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitY3 t_18 t_25
private theorem c_26 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-294912) (884736) (32768) (32768) t_26 = true := combine_splitY3 (by decide) c_18 c_25
private def t_27 : TwoVarTree := .splitX3 t_17 t_26
private theorem c_27 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-327680) (884736) (65536) (32768) t_27 = true := combine_splitX3 (by decide) c_17 c_26
private def t_28 : TwoVarTree := .splitY3 t_12 t_27
private theorem c_28 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-327680) (851968) (65536) (65536) t_28 = true := combine_splitY3 (by decide) c_12 c_27
private def t_29 : TwoVarTree := .splitX2 t_11 t_28
private theorem c_29 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (-327680) (851968) (65536) (65536) t_29 = true := combine_splitX2 (by decide) c_11 c_28
private def t_30 : TwoVarTree := .splitX3 t_10 t_29
private theorem c_30 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (-393216) (851968) (131072) (65536) t_30 = true := combine_splitX3 (by decide) c_10 c_29
private def t_31 : TwoVarTree := .skip
private theorem c_31 : checkTwoVarTree true (-983040) (720896) (65536) (65536) (-393216) (851968) (131072) (65536) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 .skip (.splitY2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,5⟩ 4) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))) (.splitX3 (.leafQ3 3) (.splitY3 (.splitX2 .skip (.leafQ3 2)) (.leafQ3 3)))) .skip)
private theorem c_32 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (-458752) (851968) (65536) (65536) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leafQ3 2) (.leafQ3 4)))))) .skip)
private theorem c_33 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (-327680) (851968) (65536) (65536) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (-393216) (851968) (131072) (65536) t_34 = true := combine_splitX3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitX2 t_31 t_34
private theorem c_35 : checkTwoVarTree true (-917504) (720896) (131072) (65536) (-393216) (851968) (131072) (65536) t_35 = true := combine_splitX2 (by decide) c_31 c_34
private def t_36 : TwoVarTree := .splitY2 t_30 t_35
private theorem c_36 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (-393216) (851968) (131072) (65536) t_36 = true := combine_splitY2 (by decide) c_30 c_35
private def t_37 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.leafQ3 4) (.leafQ3 3))) (.splitX3 (.splitY3 (.leafQ3 2) .skip) (.splitY3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_37 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (-458752) (819200) (65536) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 3))
private theorem c_38 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-491520) (819200) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY2 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leafQ3 2) (.leaf ⟨0,1⟩ ⟨134,-90⟩ ⟨0,0⟩ 3))))
private theorem c_39 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-425984) (819200) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX3 t_38 t_39
private theorem c_40 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-458752) (819200) (65536) (32768) t_40 = true := combine_splitX3 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 4)))
private theorem c_41 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-458752) (819200) (65536) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (-458752) (819200) (65536) (32768) t_42 = true := combine_splitX2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitY2 t_37 t_42
private theorem c_43 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-458752) (819200) (65536) (32768) t_43 = true := combine_splitY2 (by decide) c_37 c_42
private def t_44 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.splitY3 (.leafQ3 2) (.leafQ3 2))) .skip)
private theorem c_44 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (-458752) (884736) (65536) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.splitY3 (.leafQ3 3) (.leafQ3 2))) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.splitY3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_45 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (-458752) (884736) (65536) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-458752) (884736) (65536) (32768) t_46 = true := combine_splitY2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitY3 t_43 t_46
private theorem c_47 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-458752) (851968) (65536) (65536) t_47 = true := combine_splitY3 (by decide) c_43 c_46
private def t_48 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_48 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (-327680) (819200) (65536) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leafQ3 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_49 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (-327680) (819200) (65536) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX3 (.leafQ3 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)))
private theorem c_50 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (-327680) (819200) (65536) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-327680) (819200) (65536) (32768) t_51 = true := combine_splitY2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leafQ3 2) (.leafQ3 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_52 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-327680) (819200) (65536) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX2 t_51 t_52
private theorem c_53 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (-327680) (819200) (65536) (32768) t_53 = true := combine_splitX2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitY2 t_48 t_53
private theorem c_54 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-327680) (819200) (65536) (32768) t_54 = true := combine_splitY2 (by decide) c_48 c_53
private def t_55 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY2 (.leafQ3 4) (.leafQ3 4)))) (.splitX3 (.splitY3 (.leafQ3 3) .skip) (.splitY3 (.leafQ3 5) (.leafQ3 3))))
private theorem c_55 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (-327680) (884736) (65536) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 3))
private theorem c_56 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-360448) (884736) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 2)) (.splitX2 (.leafQ3 3) (.leafQ3 2))) (.splitY2 (.leafQ3 4) (.leafQ3 3)))
private theorem c_57 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-294912) (884736) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX3 t_56 t_57
private theorem c_58 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-327680) (884736) (65536) (32768) t_58 = true := combine_splitX3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 2)) (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_59 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-327680) (884736) (65536) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX2 t_58 t_59
private theorem c_60 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (-327680) (884736) (65536) (32768) t_60 = true := combine_splitX2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitY2 t_55 t_60
private theorem c_61 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-327680) (884736) (65536) (32768) t_61 = true := combine_splitY2 (by decide) c_55 c_60
private def t_62 : TwoVarTree := .splitY3 t_54 t_61
private theorem c_62 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-327680) (851968) (65536) (65536) t_62 = true := combine_splitY3 (by decide) c_54 c_61
private def t_63 : TwoVarTree := .splitX3 t_47 t_62
private theorem c_63 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-393216) (851968) (131072) (65536) t_63 = true := combine_splitX3 (by decide) c_47 c_62
private def t_64 : TwoVarTree := .splitX2 t_36 t_63
private theorem c_64 : checkTwoVarTree true (-786432) (655360) (262144) (131072) (-393216) (851968) (131072) (65536) t_64 = true := combine_splitX2 (by decide) c_36 c_63
private def t_65 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 3) (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 4)))) (.splitX2 .skip (.splitX3 (.leafQ3 3) (.splitY3 (.leafQ3 4) (.leafQ3 3))))) .skip)
private theorem c_65 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (-458752) (983040) (65536) (65536) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .skip
private theorem c_66 : checkTwoVarTree true (-983040) (589824) (65536) (65536) (-327680) (950272) (65536) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 2)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 2)))
private theorem c_67 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-360448) (933888) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 2)) (.splitX2 (.leafQ3 4) (.leafQ3 2)))
private theorem c_68 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-360448) (966656) (32768) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitY3 t_67 t_68
private theorem c_69 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-360448) (950272) (32768) (32768) t_69 = true := combine_splitY3 (by decide) c_67 c_68
private def t_70 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 3)) (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨11,-18⟩ ⟨44,0⟩ 3) (.leaf ⟨1,0⟩ ⟨20,-39⟩ ⟨208,-60⟩ 3))) (.splitY2 (.leaf ⟨1,0⟩ ⟨20,-30⟩ ⟨218,-28⟩ 4) (.leaf ⟨1,0⟩ ⟨20,-35⟩ ⟨212,-64⟩ 4)))) (.leafQ3 6))
private theorem c_70 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (-294912) (933888) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leafQ3 6) .skip) (.splitY2 (.splitX2 .skip (.leafQ3 3)) .skip)) (.leafQ3 6))
private theorem c_71 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (-294912) (933888) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitY2 t_70 t_71
private theorem c_72 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-294912) (933888) (32768) (16384) t_72 = true := combine_splitY2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 8)) (.leafQ3 3)) (.splitX2 (.splitX3 (.leafQ3 3) (.splitY3 (.leafQ3 4) (.leafQ3 3))) (.leafQ3 3)))
private theorem c_73 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-294912) (966656) (32768) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitY3 t_72 t_73
private theorem c_74 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-294912) (950272) (32768) (32768) t_74 = true := combine_splitY3 (by decide) c_72 c_73
private def t_75 : TwoVarTree := .splitX3 t_69 t_74
private theorem c_75 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-327680) (950272) (65536) (32768) t_75 = true := combine_splitX3 (by decide) c_69 c_74
private def t_76 : TwoVarTree := .splitX2 t_66 t_75
private theorem c_76 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (-327680) (950272) (65536) (32768) t_76 = true := combine_splitX2 (by decide) c_66 c_75
private def t_77 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 4)) .skip) (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 2)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 2))) .skip)))
private theorem c_77 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (-327680) (1015808) (65536) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY3 t_76 t_77
private theorem c_78 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (-327680) (983040) (65536) (65536) t_78 = true := combine_splitY3 (by decide) c_76 c_77
private def t_79 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 2)) .skip) (.splitY2 (.splitX2 .skip (.leafQ3 2)) .skip)) (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 6)) .skip) (.splitY2 (.splitX2 .skip (.leafQ3 3)) .skip))) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) .skip) .skip) (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 2)) .skip) .skip))))
private theorem c_79 : checkTwoVarTree true (-917504) (720896) (131072) (65536) (-327680) (983040) (65536) (65536) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitY2 t_78 t_79
private theorem c_80 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (-327680) (983040) (65536) (65536) t_80 = true := combine_splitY2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := .splitX3 t_65 t_80
private theorem c_81 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (-393216) (983040) (131072) (65536) t_81 = true := combine_splitX3 (by decide) c_65 c_80
private def t_82 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 .skip (.leafQ3 2)) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 4)) (.splitX3 .skip (.leafQ3 3)))) .skip)
private theorem c_82 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-458752) (983040) (65536) (65536) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.splitY3 (.leafQ3 4) (.leafQ3 3))) .skip)
private theorem c_83 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (-327680) (950272) (65536) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.splitY3 (.leafQ3 4) (.leafQ3 3))) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.splitY3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_84 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (-327680) (950272) (65536) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitY2 t_83 t_84
private theorem c_85 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-327680) (950272) (65536) (32768) t_85 = true := combine_splitY2 (by decide) c_83 c_84
private def t_86 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 .skip (.leafQ3 3)) .skip) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.splitX3 .skip (.leafQ3 3))))
private theorem c_86 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-327680) (1015808) (65536) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitY3 t_85 t_86
private theorem c_87 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-327680) (983040) (65536) (65536) t_87 = true := combine_splitY3 (by decide) c_85 c_86
private def t_88 : TwoVarTree := .splitX3 t_82 t_87
private theorem c_88 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-393216) (983040) (131072) (65536) t_88 = true := combine_splitX3 (by decide) c_82 c_87
private def t_89 : TwoVarTree := .splitX2 t_81 t_88
private theorem c_89 : checkTwoVarTree true (-786432) (655360) (262144) (131072) (-393216) (983040) (131072) (65536) t_89 = true := combine_splitX2 (by decide) c_81 c_88
private def t_90 : TwoVarTree := .splitY3 t_64 t_89
private theorem c_90 : checkTwoVarTree true (-786432) (655360) (262144) (131072) (-393216) (917504) (131072) (131072) t_90 = true := combine_splitY3 (by decide) c_64 c_89

def s3_tree_99 : TwoVarTree := t_90
theorem s3_cert_99 : checkTwoVarTree true (-786432) (655360) (262144) (131072) (-393216) (917504) (131072) (131072) s3_tree_99 = true := c_90

end DualSmale
