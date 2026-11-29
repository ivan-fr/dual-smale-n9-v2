import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitX2 .skip (.splitX3 (.leafQ3 3) (.splitY3 (.leafQ3 2) (.leafQ3 2)))) (.splitX2 .skip (.splitX3 (.leafQ3 2) (.leafQ3 4)))))
private theorem c_0 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (-917504) (589824) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitX3 .skip (.splitY3 (.splitX2 .skip (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX3 (.leafQ3 2) (.leafQ3 3)))) .skip))
private theorem c_1 : checkTwoVarTree true (-917504) (720896) (131072) (65536) (-917504) (589824) (131072) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (-917504) (589824) (131072) (65536) t_2 = true := combine_splitY2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := .skip
private theorem c_3 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-983040) (589824) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 4)) .skip)
private theorem c_4 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (-851968) (557056) (65536) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_5 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-851968) (557056) (65536) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 4) .skip)) (.splitY2 .skip (.splitX2 (.leafQ3 3) .skip)))
private theorem c_6 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-884736) (557056) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) .skip) (.splitX2 (.leafQ3 4) (.splitX3 (.leafQ3 6) (.leafQ3 5)))) (.splitY2 (.splitX2 (.leafQ3 2) .skip) (.splitX2 (.leafQ3 2) (.splitX3 .skip (.leafQ3 3)))))
private theorem c_7 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-819200) (557056) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-851968) (557056) (65536) (32768) t_8 = true := combine_splitX3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitX2 t_5 t_8
private theorem c_9 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (-851968) (557056) (65536) (32768) t_9 = true := combine_splitX2 (by decide) c_5 c_8
private def t_10 : TwoVarTree := .splitY2 t_4 t_9
private theorem c_10 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-851968) (557056) (65536) (32768) t_10 = true := combine_splitY2 (by decide) c_4 c_9
private def t_11 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 .skip (.leafQ3 3)) .skip) (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 5)) (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 .skip (.leafQ3 4))))))
private theorem c_11 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-851968) (622592) (65536) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY3 t_10 t_11
private theorem c_12 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-851968) (589824) (65536) (65536) t_12 = true := combine_splitY3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitX3 t_3 t_12
private theorem c_13 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-917504) (589824) (131072) (65536) t_13 = true := combine_splitX3 (by decide) c_3 c_12
private def t_14 : TwoVarTree := .splitX2 t_2 t_13
private theorem c_14 : checkTwoVarTree true (-786432) (655360) (262144) (131072) (-917504) (589824) (131072) (65536) t_14 = true := combine_splitX2 (by decide) c_2 c_13
private def t_15 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY2 (.splitY3 (.splitX2 .skip (.splitX3 .skip (.leafQ3 2))) .skip) (.splitX2 .skip (.splitY2 (.splitY3 (.splitX2 .skip (.splitX3 .skip (.leafQ3 1))) .skip) .skip)))) (.splitX3 .skip (.splitY3 (.splitY2 (.splitX2 (.splitX3 .skip (.leafQ3 2)) .skip) (.splitX2 (.splitX3 .skip (.leafQ3 3)) (.splitX3 .skip (.splitY3 (.leafQ3 4) .skip)))) .skip)))
private theorem c_15 : checkTwoVarTree true (-786432) (655360) (262144) (131072) (-917504) (720896) (131072) (65536) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY3 t_14 t_15
private theorem c_16 : checkTwoVarTree true (-786432) (655360) (262144) (131072) (-917504) (655360) (131072) (131072) t_16 = true := combine_splitY3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .skip
private theorem c_17 : checkTwoVarTree true (-983040) (589824) (65536) (65536) (-655360) (589824) (131072) (65536) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,1⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 7)) (.splitX3 (.leafQ3 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_18 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (-720896) (557056) (65536) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip) (.splitY2 (.splitX3 (.leafQ3 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))))
private theorem c_19 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (-720896) (557056) (65536) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-720896) (557056) (65536) (32768) t_20 = true := combine_splitY2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leafQ3 2)) (.splitX2 (.leafQ3 4) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5))))
private theorem c_21 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-720896) (622592) (65536) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-720896) (589824) (65536) (65536) t_22 = true := combine_splitY3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_23 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-589824) (589824) (65536) (65536) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX3 t_22 t_23
private theorem c_24 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-655360) (589824) (131072) (65536) t_24 = true := combine_splitX3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitX2 t_17 t_24
private theorem c_25 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (-655360) (589824) (131072) (65536) t_25 = true := combine_splitX2 (by decide) c_17 c_24
private def t_26 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨206,-52⟩ ⟨1,0⟩ 2) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 1))) (.splitY3 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip))
private theorem c_26 : checkTwoVarTree true (-917504) (720896) (131072) (65536) (-655360) (589824) (131072) (65536) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY2 t_25 t_26
private theorem c_27 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (-655360) (589824) (131072) (65536) t_27 = true := combine_splitY2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_28 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (-720896) (557056) (65536) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,1⟩ ⟨184,-24⟩ ⟨3,-1⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.splitX3 (.leafQ3 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_29 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (-720896) (557056) (65536) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX3 (.leaf ⟨0,1⟩ ⟨182,-32⟩ ⟨4,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 1))))
private theorem c_30 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (-720896) (557056) (65536) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitY2 t_29 t_30
private theorem c_31 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-720896) (557056) (65536) (32768) t_31 = true := combine_splitY2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨64,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 4) (.leaf ⟨64,-2⟩ ⟨-1,0⟩ ⟨0,0⟩ 1)))) (.splitY2 (.leafQ3 6) (.splitX2 (.leafQ3 2) (.leafQ3 7)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_32 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-720896) (557056) (65536) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (-720896) (557056) (65536) (32768) t_33 = true := combine_splitX2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitY2 t_28 t_33
private theorem c_34 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-720896) (557056) (65536) (32768) t_34 = true := combine_splitY2 (by decide) c_28 c_33
private def t_35 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.splitY3 (.leafQ3 3) (.leafQ3 3))) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))
private theorem c_35 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (-720896) (622592) (65536) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leafQ3 2)) (.splitX2 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_36 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-720896) (622592) (65536) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.leafQ3 6)) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.leafQ3 4)))
private theorem c_37 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-720896) (622592) (65536) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (-720896) (622592) (65536) (32768) t_38 = true := combine_splitX2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitY2 t_35 t_38
private theorem c_39 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-720896) (622592) (65536) (32768) t_39 = true := combine_splitY2 (by decide) c_35 c_38
private def t_40 : TwoVarTree := .splitY3 t_34 t_39
private theorem c_40 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-720896) (589824) (65536) (65536) t_40 = true := combine_splitY3 (by decide) c_34 c_39
private def t_41 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_41 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-589824) (589824) (65536) (65536) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-655360) (589824) (131072) (65536) t_42 = true := combine_splitX3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitX2 t_27 t_42
private theorem c_43 : checkTwoVarTree true (-786432) (655360) (262144) (131072) (-655360) (589824) (131072) (65536) t_43 = true := combine_splitX2 (by decide) c_27 c_42
private def t_44 : TwoVarTree := .skip
private theorem c_44 : checkTwoVarTree true (-983040) (589824) (65536) (65536) (-655360) (720896) (131072) (65536) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY3 (.splitX3 (.leafQ3 7) (.splitY3 (.leafQ3 3) (.leafQ3 2))) (.splitX3 (.leafQ3 2) (.leafQ3 6)))
private theorem c_45 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-720896) (720896) (65536) (65536) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.splitX3 (.leafQ3 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_46 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (-589824) (688128) (65536) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip) (.splitY2 (.splitX3 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 6)))
private theorem c_47 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (-589824) (688128) (65536) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-589824) (688128) (65536) (32768) t_48 = true := combine_splitY2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY2 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leafQ3 2))))
private theorem c_49 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-589824) (753664) (65536) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-589824) (720896) (65536) (65536) t_50 = true := combine_splitY3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitX3 t_45 t_50
private theorem c_51 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (-655360) (720896) (131072) (65536) t_51 = true := combine_splitX3 (by decide) c_45 c_50
private def t_52 : TwoVarTree := .splitX2 t_44 t_51
private theorem c_52 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (-655360) (720896) (131072) (65536) t_52 = true := combine_splitX2 (by decide) c_44 c_51
private def t_53 : TwoVarTree := .skip
private theorem c_53 : checkTwoVarTree true (-983040) (720896) (65536) (65536) (-655360) (720896) (131072) (65536) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.leafQ3 2) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.leafQ3 1) (.leafQ3 2))))
private theorem c_54 : checkTwoVarTree true (-851968) (688128) (65536) (32768) (-720896) (720896) (65536) (65536) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,1⟩ ⟨160,-90⟩ ⟨0,0⟩ 2) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 1) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 6))))
private theorem c_55 : checkTwoVarTree true (-851968) (688128) (65536) (32768) (-589824) (720896) (65536) (65536) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitX3 t_54 t_55
private theorem c_56 : checkTwoVarTree true (-851968) (688128) (65536) (32768) (-655360) (720896) (131072) (65536) t_56 = true := combine_splitX3 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .skip
private theorem c_57 : checkTwoVarTree true (-851968) (753664) (65536) (32768) (-655360) (720896) (131072) (65536) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY2 t_56 t_57
private theorem c_58 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (-655360) (720896) (131072) (65536) t_58 = true := combine_splitY2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitX2 t_53 t_58
private theorem c_59 : checkTwoVarTree true (-917504) (720896) (131072) (65536) (-655360) (720896) (131072) (65536) t_59 = true := combine_splitX2 (by decide) c_53 c_58
private def t_60 : TwoVarTree := .splitY2 t_52 t_59
private theorem c_60 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (-655360) (720896) (131072) (65536) t_60 = true := combine_splitY2 (by decide) c_52 c_59
private def t_61 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.splitY3 (.leafQ3 2) (.leafQ3 2))) (.splitX3 .skip (.leafQ3 5)))
private theorem c_61 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (-720896) (688128) (65536) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.splitY3 (.leafQ3 3) (.leafQ3 3))) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_62 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (-720896) (688128) (65536) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY2 t_61 t_62
private theorem c_63 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-720896) (688128) (65536) (32768) t_63 = true := combine_splitY2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.splitY3 (.leafQ3 2) (.leafQ3 2))) (.splitX3 (.leafQ3 3) (.leafQ3 4))))
private theorem c_64 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-720896) (753664) (65536) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitY3 t_63 t_64
private theorem c_65 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-720896) (720896) (65536) (65536) t_65 = true := combine_splitY3 (by decide) c_63 c_64
private def t_66 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_66 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (-589824) (688128) (65536) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,1⟩ ⟨136,-56⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leafQ3 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_67 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (-589824) (688128) (65536) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitX2 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX3 (.leaf ⟨0,1⟩ ⟨130,-70⟩ ⟨0,0⟩ 2) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_68 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (-589824) (688128) (65536) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitY2 t_67 t_68
private theorem c_69 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-589824) (688128) (65536) (32768) t_69 = true := combine_splitY2 (by decide) c_67 c_68
private def t_70 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_70 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-589824) (688128) (65536) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitX2 t_69 t_70
private theorem c_71 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (-589824) (688128) (65536) (32768) t_71 = true := combine_splitX2 (by decide) c_69 c_70
private def t_72 : TwoVarTree := .splitY2 t_66 t_71
private theorem c_72 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-589824) (688128) (65536) (32768) t_72 = true := combine_splitY2 (by decide) c_66 c_71
private def t_73 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.splitY3 (.leafQ3 3) (.leafQ3 2))) (.splitX3 .skip (.splitY3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_73 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (-589824) (753664) (65536) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY2 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leafQ3 3))))
private theorem c_74 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-589824) (753664) (65536) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_75 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-589824) (753664) (65536) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX2 t_74 t_75
private theorem c_76 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (-589824) (753664) (65536) (32768) t_76 = true := combine_splitX2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .splitY2 t_73 t_76
private theorem c_77 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-589824) (753664) (65536) (32768) t_77 = true := combine_splitY2 (by decide) c_73 c_76
private def t_78 : TwoVarTree := .splitY3 t_72 t_77
private theorem c_78 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-589824) (720896) (65536) (65536) t_78 = true := combine_splitY3 (by decide) c_72 c_77
private def t_79 : TwoVarTree := .splitX3 t_65 t_78
private theorem c_79 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-655360) (720896) (131072) (65536) t_79 = true := combine_splitX3 (by decide) c_65 c_78
private def t_80 : TwoVarTree := .splitX2 t_60 t_79
private theorem c_80 : checkTwoVarTree true (-786432) (655360) (262144) (131072) (-655360) (720896) (131072) (65536) t_80 = true := combine_splitX2 (by decide) c_60 c_79
private def t_81 : TwoVarTree := .splitY3 t_43 t_80
private theorem c_81 : checkTwoVarTree true (-786432) (655360) (262144) (131072) (-655360) (655360) (131072) (131072) t_81 = true := combine_splitY3 (by decide) c_43 c_80
private def t_82 : TwoVarTree := .splitX3 t_16 t_81
private theorem c_82 : checkTwoVarTree true (-786432) (655360) (262144) (131072) (-786432) (655360) (262144) (131072) t_82 = true := combine_splitX3 (by decide) c_16 c_81
private def t_83 : TwoVarTree := .skip
private theorem c_83 : checkTwoVarTree true (-917504) (917504) (131072) (131072) (-786432) (655360) (262144) (131072) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .skip
private theorem c_84 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (-983040) (589824) (65536) (65536) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitY2 (.splitX3 (.splitY3 (.splitX2 .skip (.leafQ3 4)) (.leafQ3 4)) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 2) (.leafQ3 2)))) .skip)
private theorem c_85 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (-851968) (557056) (65536) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 2) (.splitY3 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨29,-12⟩ 3) (.leaf ⟨0,0⟩ ⟨45,24⟩ ⟨38,4⟩ 3))))
private theorem c_86 : checkTwoVarTree true (-622592) (819200) (32768) (32768) (-884736) (557056) (32768) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨48,0⟩ ⟨7,-3⟩ 3)) .skip) .skip) (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨50,0⟩ ⟨17,-7⟩ 5)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨180,-24⟩ ⟨9,-8⟩ 3)) .skip) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-6⟩ 6))))
private theorem c_87 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (-884736) (557056) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitX2 t_86 t_87
private theorem c_88 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (-884736) (557056) (32768) (32768) t_88 = true := combine_splitX2 (by decide) c_86 c_87
private def t_89 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨6,-3⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨7,-3⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨140,32⟩ ⟨7,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨7,-3⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨7,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 2))))
private theorem c_89 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (-819200) (540672) (32768) (16384) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨40,0⟩ ⟨7,-3⟩ 2))) (.leafQ3 4)) (.splitY2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨12,-5⟩ 3))))
private theorem c_90 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (-819200) (573440) (32768) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitY3 t_89 t_90
private theorem c_91 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (-819200) (557056) (32768) (32768) t_91 = true := combine_splitY3 (by decide) c_89 c_90
private def t_92 : TwoVarTree := .splitX3 t_88 t_91
private theorem c_92 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (-851968) (557056) (65536) (32768) t_92 = true := combine_splitX3 (by decide) c_88 c_91
private def t_93 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨120,0⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨2,-1⟩ 2)) .skip)
private theorem c_93 : checkTwoVarTree true (-622592) (884736) (32768) (32768) (-851968) (557056) (65536) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨29,-13⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-7⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨5,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨7,-3⟩ 2))) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-7⟩ 2)) (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨5,-3⟩ 3)))
private theorem c_94 : checkTwoVarTree true (-557056) (884736) (32768) (32768) (-851968) (557056) (65536) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitX2 t_93 t_94
private theorem c_95 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (-851968) (557056) (65536) (32768) t_95 = true := combine_splitX2 (by decide) c_93 c_94
private def t_96 : TwoVarTree := .splitY2 t_92 t_95
private theorem c_96 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (-851968) (557056) (65536) (32768) t_96 = true := combine_splitY2 (by decide) c_92 c_95
private def t_97 : TwoVarTree := .splitX2 t_85 t_96
private theorem c_97 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (-851968) (557056) (65536) (32768) t_97 = true := combine_splitX2 (by decide) c_85 c_96
private def t_98 : TwoVarTree := (.splitY2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) .skip)
private theorem c_98 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (-851968) (622592) (65536) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitX3 (.splitY3 (.splitX2 (.leafQ3 3) (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨116,4⟩ ⟨85,-35⟩ 3) .skip))) .skip) (.splitY3 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 4) (.leafQ3 3))) (.splitX2 (.leafQ3 2) (.leafQ3 5))))
private theorem c_99 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (-851968) (622592) (65536) (32768) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨148,-56⟩ ⟨86,-76⟩ 2)) (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨7,-3⟩ 2)) .skip)
private theorem c_100 : checkTwoVarTree true (-622592) (884736) (32768) (32768) (-851968) (622592) (65536) (32768) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨116,0⟩ ⟨86,-35⟩ 3) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨92,47⟩ ⟨48,0⟩ 3) .skip)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨118,-49⟩ 5) (.splitY3 (.leaf ⟨0,0⟩ ⟨116,0⟩ ⟨51,-24⟩ 2) .skip)))
private theorem c_101 : checkTwoVarTree true (-557056) (884736) (32768) (32768) (-884736) (622592) (32768) (32768) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 2)) (.splitX3 (.leaf ⟨0,0⟩ ⟨70,27⟩ ⟨64,0⟩ 5) (.leafQ3 2))) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨120,0⟩ ⟨7,-3⟩ 2)))
private theorem c_102 : checkTwoVarTree true (-557056) (884736) (32768) (32768) (-819200) (622592) (32768) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitX3 t_101 t_102
private theorem c_103 : checkTwoVarTree true (-557056) (884736) (32768) (32768) (-851968) (622592) (65536) (32768) t_103 = true := combine_splitX3 (by decide) c_101 c_102
private def t_104 : TwoVarTree := .splitX2 t_100 t_103
private theorem c_104 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (-851968) (622592) (65536) (32768) t_104 = true := combine_splitX2 (by decide) c_100 c_103
private def t_105 : TwoVarTree := .splitY2 t_99 t_104
private theorem c_105 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (-851968) (622592) (65536) (32768) t_105 = true := combine_splitY2 (by decide) c_99 c_104
private def t_106 : TwoVarTree := .splitX2 t_98 t_105
private theorem c_106 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (-851968) (622592) (65536) (32768) t_106 = true := combine_splitX2 (by decide) c_98 c_105
private def t_107 : TwoVarTree := .splitY3 t_97 t_106
private theorem c_107 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (-851968) (589824) (65536) (65536) t_107 = true := combine_splitY3 (by decide) c_97 c_106
private def t_108 : TwoVarTree := .splitX3 t_84 t_107
private theorem c_108 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (-917504) (589824) (131072) (65536) t_108 = true := combine_splitX3 (by decide) c_84 c_107
private def t_109 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitX2 (.splitY2 (.splitX2 .skip (.splitX3 .skip (.leafQ3 2))) .skip) (.splitX3 .skip (.splitY3 (.splitY2 (.leafQ3 5) (.splitX2 (.leafQ3 2) (.splitX3 .skip (.leafQ3 2)))) (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 2) (.leafQ3 3)))))) .skip))
private theorem c_109 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (-917504) (720896) (131072) (65536) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitY3 t_108 t_109
private theorem c_110 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (-917504) (655360) (131072) (131072) t_110 = true := combine_splitY3 (by decide) c_108 c_109
private def t_111 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨156,-26⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) .skip)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_111 : checkTwoVarTree true (-720896) (819200) (65536) (32768) (-655360) (589824) (131072) (65536) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY3 (.splitX3 (.leafQ3 2) (.leaf ⟨0,1⟩ ⟨144,-74⟩ ⟨0,0⟩ 5)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,1⟩ ⟨142,-90⟩ ⟨0,0⟩ 4)) .skip)))
private theorem c_112 : checkTwoVarTree true (-720896) (819200) (65536) (32768) (-655360) (720896) (131072) (65536) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitY3 t_111 t_112
private theorem c_113 : checkTwoVarTree true (-720896) (819200) (65536) (32768) (-655360) (655360) (131072) (131072) t_113 = true := combine_splitY3 (by decide) c_111 c_112
private def t_114 : TwoVarTree := .skip
private theorem c_114 : checkTwoVarTree true (-720896) (884736) (65536) (32768) (-655360) (655360) (131072) (131072) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := .splitY2 t_113 t_114
private theorem c_115 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (-655360) (655360) (131072) (131072) t_115 = true := combine_splitY2 (by decide) c_113 c_114
private def t_116 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨0,1⟩ ⟨188,-48⟩ ⟨2,-1⟩ 6) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)))
private theorem c_116 : checkTwoVarTree true (-622592) (819200) (32768) (32768) (-720896) (557056) (65536) (32768) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨6,-3⟩ 4) (.splitX3 (.leafQ3 3) (.leaf ⟨0,1⟩ ⟨152,-16⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨0,1⟩ ⟨180,-40⟩ ⟨7,-5⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨6,-3⟩ 2))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_117 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (-720896) (557056) (65536) (32768) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := .splitX2 t_116 t_117
private theorem c_118 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (-720896) (557056) (65536) (32768) t_118 = true := combine_splitX2 (by decide) c_116 c_117
private def t_119 : TwoVarTree := (.splitX3 (.splitY3 (.splitX2 (.leafQ3 2) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitX2 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leafQ3 4) (.leafQ3 2))))
private theorem c_119 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (-720896) (622592) (65536) (32768) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := .splitY3 t_118 t_119
private theorem c_120 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (-720896) (589824) (65536) (65536) t_120 = true := combine_splitY3 (by decide) c_118 c_119
private def t_121 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_121 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (-589824) (589824) (65536) (65536) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := .splitX3 t_120 t_121
private theorem c_122 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (-655360) (589824) (131072) (65536) t_122 = true := combine_splitX3 (by decide) c_120 c_121
private def t_123 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨160,-48⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 1))) .skip)
private theorem c_123 : checkTwoVarTree true (-622592) (884736) (32768) (32768) (-720896) (589824) (65536) (65536) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 3) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitY3 (.splitX2 (.leaf ⟨0,1⟩ ⟨172,-52⟩ ⟨0,0⟩ 2) (.leaf ⟨0,1⟩ ⟨192,-64⟩ ⟨6,-5⟩ 2)) (.leafQ3 4)) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_124 : checkTwoVarTree true (-557056) (868352) (32768) (16384) (-720896) (589824) (65536) (65536) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := (.splitY3 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-5⟩ 3) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_125 : checkTwoVarTree true (-557056) (901120) (32768) (16384) (-720896) (589824) (65536) (65536) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := .splitY2 t_124 t_125
private theorem c_126 : checkTwoVarTree true (-557056) (884736) (32768) (32768) (-720896) (589824) (65536) (65536) t_126 = true := combine_splitY2 (by decide) c_124 c_125
private def t_127 : TwoVarTree := .splitX2 t_123 t_126
private theorem c_127 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (-720896) (589824) (65536) (65536) t_127 = true := combine_splitX2 (by decide) c_123 c_126
private def t_128 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_128 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (-589824) (589824) (65536) (65536) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := .splitX3 t_127 t_128
private theorem c_129 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (-655360) (589824) (131072) (65536) t_129 = true := combine_splitX3 (by decide) c_127 c_128
private def t_130 : TwoVarTree := .splitY2 t_122 t_129
private theorem c_130 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (-655360) (589824) (131072) (65536) t_130 = true := combine_splitY2 (by decide) c_122 c_129
private def t_131 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.leafQ3 6)) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.leafQ3 3)))
private theorem c_131 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (-720896) (688128) (65536) (32768) t_131 = true := by decide +kernel
private def t_132 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_132 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (-720896) (753664) (65536) (32768) t_132 = true := by decide +kernel
private def t_133 : TwoVarTree := .splitY3 t_131 t_132
private theorem c_133 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (-720896) (720896) (65536) (65536) t_133 = true := combine_splitY3 (by decide) c_131 c_132
private def t_134 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,1⟩ ⟨120,-90⟩ ⟨0,0⟩ 2) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX3 (.leafQ3 2) (.leaf ⟨0,1⟩ ⟨64,-16⟩ ⟨0,0⟩ 7)) (.splitX3 (.leaf ⟨0,1⟩ ⟨112,-78⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 2))))
private theorem c_134 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (-589824) (688128) (65536) (32768) t_134 = true := by decide +kernel
private def t_135 : TwoVarTree := (.splitX2 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_135 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (-589824) (688128) (65536) (32768) t_135 = true := by decide +kernel
private def t_136 : TwoVarTree := .splitY2 t_134 t_135
private theorem c_136 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (-589824) (688128) (65536) (32768) t_136 = true := combine_splitY2 (by decide) c_134 c_135
private def t_137 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) (.splitX2 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 1) (.leaf ⟨0,1⟩ ⟨104,-88⟩ ⟨0,0⟩ 8))) (.leafQ3 3)) (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 3)) (.splitX2 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 1) (.leaf ⟨0,1⟩ ⟨102,-90⟩ ⟨0,0⟩ 3))))
private theorem c_137 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (-589824) (753664) (65536) (32768) t_137 = true := by decide +kernel
private def t_138 : TwoVarTree := .splitY3 t_136 t_137
private theorem c_138 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (-589824) (720896) (65536) (65536) t_138 = true := combine_splitY3 (by decide) c_136 c_137
private def t_139 : TwoVarTree := .splitX3 t_133 t_138
private theorem c_139 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (-655360) (720896) (131072) (65536) t_139 = true := combine_splitX3 (by decide) c_133 c_138
private def t_140 : TwoVarTree := .splitY3 t_130 t_139
private theorem c_140 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (-655360) (655360) (131072) (131072) t_140 = true := combine_splitY3 (by decide) c_130 c_139
private def t_141 : TwoVarTree := .splitX2 t_115 t_140
private theorem c_141 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (-655360) (655360) (131072) (131072) t_141 = true := combine_splitX2 (by decide) c_115 c_140
private def t_142 : TwoVarTree := .splitX3 t_110 t_141
private theorem c_142 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (-786432) (655360) (262144) (131072) t_142 = true := combine_splitX3 (by decide) c_110 c_141
private def t_143 : TwoVarTree := .skip
private theorem c_143 : checkTwoVarTree true (-655360) (983040) (131072) (65536) (-786432) (655360) (262144) (131072) t_143 = true := by decide +kernel
private def t_144 : TwoVarTree := .splitY2 t_142 t_143
private theorem c_144 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (-786432) (655360) (262144) (131072) t_144 = true := combine_splitY2 (by decide) c_142 c_143
private def t_145 : TwoVarTree := .splitX2 t_83 t_144
private theorem c_145 : checkTwoVarTree true (-786432) (917504) (262144) (131072) (-786432) (655360) (262144) (131072) t_145 = true := combine_splitX2 (by decide) c_83 c_144
private def t_146 : TwoVarTree := .splitY2 t_82 t_145
private theorem c_146 : checkTwoVarTree true (-786432) (786432) (262144) (262144) (-786432) (655360) (262144) (131072) t_146 = true := combine_splitY2 (by decide) c_82 c_145
private def t_147 : TwoVarTree := .skip
private theorem c_147 : checkTwoVarTree true (-786432) (786432) (262144) (262144) (-917504) (917504) (131072) (131072) t_147 = true := by decide +kernel
private def t_148 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY3 (.splitX3 .skip (.leafQ3 2)) .skip)) (.splitY3 (.splitX2 .skip (.splitX3 (.leafQ3 4) (.splitY3 (.leafQ3 2) (.leafQ3 2)))) (.splitX2 .skip (.splitX3 (.leafQ3 2) (.leafQ3 3)))))
private theorem c_148 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (-655360) (851968) (131072) (65536) t_148 = true := by decide +kernel
private def t_149 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitX3 (.splitY3 (.splitX3 .skip (.leafQ3 2)) .skip) (.splitY3 (.splitX2 .skip (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) .skip))
private theorem c_149 : checkTwoVarTree true (-917504) (720896) (131072) (65536) (-655360) (851968) (131072) (65536) t_149 = true := by decide +kernel
private def t_150 : TwoVarTree := .splitY2 t_148 t_149
private theorem c_150 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (-655360) (851968) (131072) (65536) t_150 = true := combine_splitY2 (by decide) c_148 c_149
private def t_151 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 .skip (.leafQ3 2)) .skip) (.splitX2 (.splitX3 .skip (.leafQ3 3)) (.splitX3 .skip (.leafQ3 2)))) .skip)
private theorem c_151 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-720896) (851968) (65536) (65536) t_151 = true := by decide +kernel
private def t_152 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 6)) .skip)
private theorem c_152 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (-589824) (819200) (65536) (32768) t_152 = true := by decide +kernel
private def t_153 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.splitY3 (.leafQ3 3) (.leafQ3 2))) (.splitX3 (.leafQ3 3) (.splitY3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_153 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (-589824) (819200) (65536) (32768) t_153 = true := by decide +kernel
private def t_154 : TwoVarTree := .splitY2 t_152 t_153
private theorem c_154 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-589824) (819200) (65536) (32768) t_154 = true := combine_splitY2 (by decide) c_152 c_153
private def t_155 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 .skip (.leafQ3 2)) .skip) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 4)) (.splitX3 .skip (.leafQ3 3))))
private theorem c_155 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-589824) (884736) (65536) (32768) t_155 = true := by decide +kernel
private def t_156 : TwoVarTree := .splitY3 t_154 t_155
private theorem c_156 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-589824) (851968) (65536) (65536) t_156 = true := combine_splitY3 (by decide) c_154 c_155
private def t_157 : TwoVarTree := .splitX3 t_151 t_156
private theorem c_157 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-655360) (851968) (131072) (65536) t_157 = true := combine_splitX3 (by decide) c_151 c_156
private def t_158 : TwoVarTree := .splitX2 t_150 t_157
private theorem c_158 : checkTwoVarTree true (-786432) (655360) (262144) (131072) (-655360) (851968) (131072) (65536) t_158 = true := combine_splitX2 (by decide) c_150 c_157
private def t_159 : TwoVarTree := .skip
private theorem c_159 : checkTwoVarTree true (-786432) (655360) (262144) (131072) (-655360) (983040) (131072) (65536) t_159 = true := by decide +kernel
private def t_160 : TwoVarTree := .splitY3 t_158 t_159
private theorem c_160 : checkTwoVarTree true (-786432) (655360) (262144) (131072) (-655360) (917504) (131072) (131072) t_160 = true := combine_splitY3 (by decide) c_158 c_159
private def t_161 : TwoVarTree := .skip
private theorem c_161 : checkTwoVarTree true (-917504) (917504) (131072) (131072) (-655360) (917504) (131072) (131072) t_161 = true := by decide +kernel
private def t_162 : TwoVarTree := (.splitY3 (.splitX2 (.splitY2 (.splitX3 .skip (.leafQ3 2)) .skip) (.splitX3 .skip (.leafQ3 4))) .skip)
private theorem c_162 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (-720896) (851968) (65536) (65536) t_162 = true := by decide +kernel
private def t_163 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leafQ3 3) (.splitX2 .skip (.leafQ3 2))) .skip) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3))))
private theorem c_163 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (-589824) (819200) (65536) (32768) t_163 = true := by decide +kernel
private def t_164 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) .skip) (.splitX3 (.leafQ3 3) (.splitY3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_164 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (-589824) (884736) (65536) (32768) t_164 = true := by decide +kernel
private def t_165 : TwoVarTree := .splitY3 t_163 t_164
private theorem c_165 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (-589824) (851968) (65536) (65536) t_165 = true := combine_splitY3 (by decide) c_163 c_164
private def t_166 : TwoVarTree := .splitX3 t_162 t_165
private theorem c_166 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (-655360) (851968) (131072) (65536) t_166 = true := combine_splitX3 (by decide) c_162 c_165
private def t_167 : TwoVarTree := .skip
private theorem c_167 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (-655360) (983040) (131072) (65536) t_167 = true := by decide +kernel
private def t_168 : TwoVarTree := .splitY3 t_166 t_167
private theorem c_168 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (-655360) (917504) (131072) (131072) t_168 = true := combine_splitY3 (by decide) c_166 c_167
private def t_169 : TwoVarTree := .skip
private theorem c_169 : checkTwoVarTree true (-655360) (983040) (131072) (65536) (-655360) (917504) (131072) (131072) t_169 = true := by decide +kernel
private def t_170 : TwoVarTree := .splitY2 t_168 t_169
private theorem c_170 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (-655360) (917504) (131072) (131072) t_170 = true := combine_splitY2 (by decide) c_168 c_169
private def t_171 : TwoVarTree := .splitX2 t_161 t_170
private theorem c_171 : checkTwoVarTree true (-786432) (917504) (262144) (131072) (-655360) (917504) (131072) (131072) t_171 = true := combine_splitX2 (by decide) c_161 c_170
private def t_172 : TwoVarTree := .splitY2 t_160 t_171
private theorem c_172 : checkTwoVarTree true (-786432) (786432) (262144) (262144) (-655360) (917504) (131072) (131072) t_172 = true := combine_splitY2 (by decide) c_160 c_171
private def t_173 : TwoVarTree := .splitX3 t_147 t_172
private theorem c_173 : checkTwoVarTree true (-786432) (786432) (262144) (262144) (-786432) (917504) (262144) (131072) t_173 = true := combine_splitX3 (by decide) c_147 c_172
private def t_174 : TwoVarTree := .splitY3 t_146 t_173
private theorem c_174 : checkTwoVarTree true (-786432) (786432) (262144) (262144) (-786432) (786432) (262144) (262144) t_174 = true := combine_splitY3 (by decide) c_146 c_173

def s3_tree_83 : TwoVarTree := t_174
theorem s3_cert_83 : checkTwoVarTree true (-786432) (786432) (262144) (262144) (-786432) (786432) (262144) (262144) s3_tree_83 = true := c_174

end DualSmale
