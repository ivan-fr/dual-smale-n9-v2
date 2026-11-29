import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-917504) (-917504) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-655360) (-983040) (131072) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨9,-10⟩ ⟨0,0⟩ 3))))) (.splitX2 .skip (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨9,-10⟩ ⟨0,0⟩ 3)))))
private theorem c_2 : checkTwoVarTree false (655360) (589824) (131072) (65536) (-655360) (-851968) (131072) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 .skip (.splitX3 .skip (.splitY3 .skip (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨84,0⟩ ⟨11,-22⟩ ⟨0,0⟩ 5)))))))))
private theorem c_3 : checkTwoVarTree false (589824) (720896) (65536) (65536) (-720896) (-851968) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨172,36⟩ ⟨7,-7⟩ ⟨1,0⟩ 3)))) (.splitY2 (.splitX3 .skip (.leaf ⟨212,4⟩ ⟨0,0⟩ ⟨1,0⟩ 3)) (.splitX2 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 .skip (.splitX3 .skip (.leaf ⟨72,0⟩ ⟨5,-12⟩ ⟨0,0⟩ 2))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitY2 (.leaf ⟨128,0⟩ ⟨6,-11⟩ ⟨0,0⟩ 7) (.splitX2 (.leaf ⟨128,0⟩ ⟨10,-23⟩ ⟨0,0⟩ 3) (.leaf ⟨88,4⟩ ⟨11,-22⟩ ⟨0,0⟩ 8))) (.leaf ⟨196,36⟩ ⟨11,-11⟩ ⟨1,0⟩ 3)))))
private theorem c_4 : checkTwoVarTree false (589824) (720896) (65536) (65536) (-589824) (-851968) (65536) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX3 t_3 t_4
private theorem c_5 : checkTwoVarTree false (589824) (720896) (65536) (65536) (-655360) (-851968) (131072) (65536) t_5 = true := combine_splitX3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitY3 .skip (.splitX3 .skip (.splitY2 (.splitX2 .skip (.splitY2 (.leaf ⟨26,0⟩ ⟨4,-5⟩ ⟨0,0⟩ 4) (.leaf ⟨64,-8⟩ ⟨9,-20⟩ ⟨0,0⟩ 6))) (.splitY3 .skip (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨13,-21⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨10,-41⟩ ⟨0,0⟩ 6)) (.splitY2 (.splitX2 (.leaf ⟨32,-2⟩ ⟨5,-13⟩ ⟨0,0⟩ 2) (.leaf ⟨20,41⟩ ⟨24,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨25,76⟩ ⟨48,2⟩ ⟨0,0⟩ 5)))))))
private theorem c_6 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-720896) (-851968) (65536) (65536) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 8) (.splitX3 (.leaf ⟨128,0⟩ ⟨7,-11⟩ ⟨0,0⟩ 8) (.leaf ⟨128,0⟩ ⟨7,-11⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitX3 (.leaf ⟨32,0⟩ ⟨4,-5⟩ ⟨0,0⟩ 6) (.leaf ⟨170,-16⟩ ⟨14,-18⟩ ⟨1,0⟩ 5)) (.splitX3 (.leaf ⟨32,0⟩ ⟨4,-5⟩ ⟨0,0⟩ 5) (.leaf ⟨106,4⟩ ⟨16,-21⟩ ⟨0,0⟩ 6))))
private theorem c_7 : checkTwoVarTree false (720896) (688128) (65536) (32768) (-589824) (-851968) (65536) (65536) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 .skip (.splitY2 (.leaf ⟨156,56⟩ ⟨9,-4⟩ ⟨1,0⟩ 2) (.splitX2 (.leaf ⟨142,0⟩ ⟨21,-39⟩ ⟨0,0⟩ 3) (.leaf ⟨112,10⟩ ⟨22,-37⟩ ⟨0,0⟩ 2)))) (.leaf ⟨174,38⟩ ⟨9,-8⟩ ⟨1,0⟩ 4)) (.splitX3 (.splitY2 (.leaf ⟨128,0⟩ ⟨13,-22⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨128,10⟩ ⟨21,-38⟩ ⟨0,0⟩ 4) (.leaf ⟨51,-9⟩ ⟨6,-20⟩ ⟨0,0⟩ 3))) (.leaf ⟨128,0⟩ ⟨13,-22⟩ ⟨0,0⟩ 4)))
private theorem c_8 : checkTwoVarTree false (688128) (753664) (32768) (32768) (-589824) (-851968) (65536) (65536) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨142,22⟩ ⟨21,-16⟩ ⟨1,0⟩ 3) (.leaf ⟨134,-12⟩ ⟨23,-63⟩ ⟨0,0⟩ 5)) (.leaf ⟨128,0⟩ ⟨16,-39⟩ ⟨0,0⟩ 5)) (.splitX3 (.splitY2 (.leaf ⟨110,-8⟩ ⟨18,-43⟩ ⟨0,0⟩ 7) (.leaf ⟨90,151⟩ ⟨96,-8⟩ ⟨0,0⟩ 7)) (.leaf ⟨128,0⟩ ⟨17,-40⟩ ⟨0,0⟩ 3)))
private theorem c_9 : checkTwoVarTree false (753664) (753664) (32768) (32768) (-589824) (-851968) (65536) (65536) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX2 t_8 t_9
private theorem c_10 : checkTwoVarTree false (720896) (753664) (65536) (32768) (-589824) (-851968) (65536) (65536) t_10 = true := combine_splitX2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitY2 t_7 t_10
private theorem c_11 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-589824) (-851968) (65536) (65536) t_11 = true := combine_splitY2 (by decide) c_7 c_10
private def t_12 : TwoVarTree := .splitX3 t_6 t_11
private theorem c_12 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-655360) (-851968) (131072) (65536) t_12 = true := combine_splitX3 (by decide) c_6 c_11
private def t_13 : TwoVarTree := .splitX2 t_5 t_12
private theorem c_13 : checkTwoVarTree false (655360) (720896) (131072) (65536) (-655360) (-851968) (131072) (65536) t_13 = true := combine_splitX2 (by decide) c_5 c_12
private def t_14 : TwoVarTree := .splitY2 t_2 t_13
private theorem c_14 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-655360) (-851968) (131072) (65536) t_14 = true := combine_splitY2 (by decide) c_2 c_13
private def t_15 : TwoVarTree := .splitY3 t_1 t_14
private theorem c_15 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-655360) (-917504) (131072) (131072) t_15 = true := combine_splitY3 (by decide) c_1 c_14
private def t_16 : TwoVarTree := .splitX3 t_0 t_15
private theorem c_16 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-786432) (-917504) (262144) (131072) t_16 = true := combine_splitX3 (by decide) c_0 c_15
private def t_17 : TwoVarTree := .skip
private theorem c_17 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-983040) (-720896) (65536) (65536) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .skip
private theorem c_18 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-851968) (-753664) (65536) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX2 .skip (.splitX3 .skip (.splitY3 .skip (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)))))
private theorem c_19 : checkTwoVarTree false (655360) (589824) (131072) (65536) (-851968) (-688128) (65536) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX3 .skip (.splitY3 .skip (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.splitY3 .skip (.leafQ3 4)))))))
private theorem c_20 : checkTwoVarTree false (589824) (720896) (65536) (65536) (-851968) (-688128) (65536) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .skip
private theorem c_21 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-884736) (-688128) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 .skip (.splitY3 .skip (.splitY2 (.leaf ⟨32,0⟩ ⟨5,-10⟩ ⟨0,0⟩ 4) (.splitX2 .skip (.leaf ⟨64,4⟩ ⟨15,-31⟩ ⟨0,0⟩ 2)))))) (.splitX2 (.splitX3 .skip (.splitY3 .skip (.splitY2 .skip (.leafQ3 6)))) (.splitX3 .skip (.splitY3 .skip (.splitY2 (.leaf ⟨128,0⟩ ⟨25,-62⟩ ⟨0,0⟩ 3) (.leaf ⟨60,-4⟩ ⟨15,-45⟩ ⟨0,0⟩ 7))))))
private theorem c_22 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-819200) (-704512) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX2 .skip (.splitX3 .skip (.splitY3 (.splitY2 (.leaf ⟨32,0⟩ ⟨5,-10⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨98,0⟩ ⟨17,-40⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨31,-62⟩ ⟨0,0⟩ 2))) (.splitY2 (.leaf ⟨32,0⟩ ⟨5,-10⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨94,0⟩ ⟨17,-39⟩ ⟨0,0⟩ 3) (.leaf ⟨124,2⟩ ⟨31,-62⟩ ⟨0,0⟩ 2))))))
private theorem c_23 : checkTwoVarTree false (720896) (688128) (65536) (32768) (-819200) (-671744) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 4)) (.leafQ3 4)) (.leafQ3 7))) (.splitX3 .skip (.splitY3 (.splitY2 (.leaf ⟨128,0⟩ ⟨26,-61⟩ ⟨0,0⟩ 3) (.leaf ⟨60,0⟩ ⟨17,-45⟩ ⟨0,0⟩ 7)) (.splitY2 (.leaf ⟨128,0⟩ ⟨26,-61⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨34,-89⟩ ⟨0,0⟩ 4)))))
private theorem c_24 : checkTwoVarTree false (720896) (753664) (65536) (32768) (-819200) (-671744) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY2 t_23 t_24
private theorem c_25 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-819200) (-671744) (32768) (16384) t_25 = true := combine_splitY2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitY3 t_22 t_25
private theorem c_26 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-819200) (-688128) (32768) (32768) t_26 = true := combine_splitY3 (by decide) c_22 c_25
private def t_27 : TwoVarTree := .splitX3 t_21 t_26
private theorem c_27 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-851968) (-688128) (65536) (32768) t_27 = true := combine_splitX3 (by decide) c_21 c_26
private def t_28 : TwoVarTree := .splitX2 t_20 t_27
private theorem c_28 : checkTwoVarTree false (655360) (720896) (131072) (65536) (-851968) (-688128) (65536) (32768) t_28 = true := combine_splitX2 (by decide) c_20 c_27
private def t_29 : TwoVarTree := .splitY2 t_19 t_28
private theorem c_29 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-851968) (-688128) (65536) (32768) t_29 = true := combine_splitY2 (by decide) c_19 c_28
private def t_30 : TwoVarTree := .splitY3 t_18 t_29
private theorem c_30 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-851968) (-720896) (65536) (65536) t_30 = true := combine_splitY3 (by decide) c_18 c_29
private def t_31 : TwoVarTree := .splitX3 t_17 t_30
private theorem c_31 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-917504) (-720896) (131072) (65536) t_31 = true := combine_splitX3 (by decide) c_17 c_30
private def t_32 : TwoVarTree := .skip
private theorem c_32 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-983040) (-589824) (65536) (65536) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitX2 .skip (.splitX3 .skip (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)))))
private theorem c_33 : checkTwoVarTree false (655360) (589824) (131072) (65536) (-851968) (-622592) (65536) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.leafQ3 5)))) (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 4))))))
private theorem c_34 : checkTwoVarTree false (589824) (720896) (65536) (65536) (-851968) (-622592) (65536) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY3 .skip (.splitY2 (.splitX2 .skip (.splitX3 .skip (.leafQ3 4))) (.splitX2 (.leafQ3 6) (.splitX3 .skip (.leafQ3 3)))))
private theorem c_35 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-884736) (-622592) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY3 (.splitY2 .skip (.leafQ3 5)) (.splitY2 .skip (.leafQ3 4)))) (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨32,0⟩ ⟨5,-10⟩ ⟨0,0⟩ 3) (.leafQ3 4)) (.leafQ3 5)) (.splitY2 (.leaf ⟨32,0⟩ ⟨5,-10⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨122,-8⟩ ⟨17,-55⟩ ⟨0,0⟩ 3) (.leaf ⟨61,154⟩ ⟨96,8⟩ ⟨0,0⟩ 2)))))
private theorem c_36 : checkTwoVarTree false (720896) (688128) (65536) (32768) (-819200) (-638976) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 4) (.splitY3 (.leafQ3 4) (.leafQ3 4))) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 4)) (.splitY2 (.splitX2 (.leaf ⟨56,0⟩ ⟨14,-31⟩ ⟨0,0⟩ 3) (.leaf ⟨64,-8⟩ ⟨17,-45⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨36,139⟩ ⟨112,4⟩ ⟨0,0⟩ 3) .skip))))
private theorem c_37 : checkTwoVarTree false (720896) (753664) (65536) (32768) (-819200) (-638976) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY2 t_36 t_37
private theorem c_38 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-819200) (-638976) (32768) (16384) t_38 = true := combine_splitY2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 4) (.leaf ⟨128,0⟩ ⟨15,-22⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 4)) (.leaf ⟨32,0⟩ ⟨5,-10⟩ ⟨0,0⟩ 3)))
private theorem c_39 : checkTwoVarTree false (720896) (688128) (65536) (32768) (-819200) (-606208) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 5)) (.splitX3 (.leafQ3 4) (.splitY2 (.leaf ⟨52,-3⟩ ⟨13,-32⟩ ⟨0,0⟩ 3) (.leaf ⟨116,-4⟩ ⟨39,-94⟩ ⟨0,0⟩ 3))))
private theorem c_40 : checkTwoVarTree false (720896) (753664) (65536) (32768) (-819200) (-606208) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY2 t_39 t_40
private theorem c_41 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-819200) (-606208) (32768) (16384) t_41 = true := combine_splitY2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .splitY3 t_38 t_41
private theorem c_42 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-819200) (-622592) (32768) (32768) t_42 = true := combine_splitY3 (by decide) c_38 c_41
private def t_43 : TwoVarTree := .splitX3 t_35 t_42
private theorem c_43 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-851968) (-622592) (65536) (32768) t_43 = true := combine_splitX3 (by decide) c_35 c_42
private def t_44 : TwoVarTree := .splitX2 t_34 t_43
private theorem c_44 : checkTwoVarTree false (655360) (720896) (131072) (65536) (-851968) (-622592) (65536) (32768) t_44 = true := combine_splitX2 (by decide) c_34 c_43
private def t_45 : TwoVarTree := .splitY2 t_33 t_44
private theorem c_45 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-851968) (-622592) (65536) (32768) t_45 = true := combine_splitY2 (by decide) c_33 c_44
private def t_46 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.leafQ3 4)))) (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.leafQ3 3))))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))))
private theorem c_46 : checkTwoVarTree false (655360) (589824) (131072) (65536) (-851968) (-557056) (65536) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY3 (.splitY2 .skip (.leafQ3 5)) (.splitY2 .skip (.leafQ3 4)))
private theorem c_47 : checkTwoVarTree false (589824) (720896) (65536) (65536) (-884736) (-557056) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 .skip (.leafQ3 4))) (.splitX2 (.splitX3 .skip (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leafQ3 5) (.splitX3 (.leafQ3 2) (.leafQ3 3)))))
private theorem c_48 : checkTwoVarTree false (589824) (720896) (65536) (65536) (-819200) (-557056) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX3 t_47 t_48
private theorem c_49 : checkTwoVarTree false (589824) (720896) (65536) (65536) (-851968) (-557056) (65536) (32768) t_49 = true := combine_splitX3 (by decide) c_47 c_48
private def t_50 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 .skip (.leafQ3 3)) (.splitX3 (.leafQ3 2) (.leafQ3 3))) (.splitX2 (.leafQ3 4) (.splitX3 (.leafQ3 2) (.leafQ3 3))))
private theorem c_50 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-884736) (-573440) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 4) (.splitX3 (.leafQ3 2) (.leafQ3 3))) (.splitX2 (.leafQ3 3) (.leafQ3 4)))
private theorem c_51 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-884736) (-540672) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitY3 t_50 t_51
private theorem c_52 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-884736) (-557056) (32768) (32768) t_52 = true := combine_splitY3 (by decide) c_50 c_51
private def t_53 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leaf ⟨128,0⟩ ⟨15,-23⟩ ⟨0,0⟩ 2)) (.splitX3 (.leafQ3 4) (.leaf ⟨118,0⟩ ⟨33,-42⟩ ⟨0,0⟩ 4))) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 4)) (.splitX3 (.leafQ3 3) (.leaf ⟨128,-34⟩ ⟨27,-100⟩ ⟨0,0⟩ 4))))
private theorem c_53 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-819200) (-573440) (32768) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.splitX3 (.leafQ3 3) (.leaf ⟨36,2⟩ ⟨10,-17⟩ ⟨0,0⟩ 4)) (.splitX3 (.leafQ3 3) (.leaf ⟨128,0⟩ ⟨67,-95⟩ ⟨0,0⟩ 3))))
private theorem c_54 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-819200) (-540672) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY3 t_53 t_54
private theorem c_55 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-819200) (-557056) (32768) (32768) t_55 = true := combine_splitY3 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitX3 t_52 t_55
private theorem c_56 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-851968) (-557056) (65536) (32768) t_56 = true := combine_splitX3 (by decide) c_52 c_55
private def t_57 : TwoVarTree := .splitX2 t_49 t_56
private theorem c_57 : checkTwoVarTree false (655360) (720896) (131072) (65536) (-851968) (-557056) (65536) (32768) t_57 = true := combine_splitX2 (by decide) c_49 c_56
private def t_58 : TwoVarTree := .splitY2 t_46 t_57
private theorem c_58 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-851968) (-557056) (65536) (32768) t_58 = true := combine_splitY2 (by decide) c_46 c_57
private def t_59 : TwoVarTree := .splitY3 t_45 t_58
private theorem c_59 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-851968) (-589824) (65536) (65536) t_59 = true := combine_splitY3 (by decide) c_45 c_58
private def t_60 : TwoVarTree := .splitX3 t_32 t_59
private theorem c_60 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-917504) (-589824) (131072) (65536) t_60 = true := combine_splitX3 (by decide) c_32 c_59
private def t_61 : TwoVarTree := .splitY3 t_31 t_60
private theorem c_61 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-917504) (-655360) (131072) (131072) t_61 = true := combine_splitY3 (by decide) c_31 c_60
private def t_62 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 .skip (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitY3 (.leaf ⟨128,0⟩ ⟨9,-10⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))))) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))
private theorem c_62 : checkTwoVarTree false (655360) (589824) (131072) (65536) (-655360) (-720896) (131072) (65536) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_63 : checkTwoVarTree false (655360) (589824) (131072) (65536) (-655360) (-589824) (131072) (65536) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitY3 t_62 t_63
private theorem c_64 : checkTwoVarTree false (655360) (589824) (131072) (65536) (-655360) (-655360) (131072) (131072) t_64 = true := combine_splitY3 (by decide) c_62 c_63
private def t_65 : TwoVarTree := (.splitX2 (.splitY3 .skip (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨64,0⟩ ⟨3,-6⟩ ⟨0,0⟩ 6))) (.splitX3 (.splitY2 .skip (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨6,-11⟩ ⟨0,0⟩ 7))) (.leaf ⟨128,0⟩ ⟨7,-12⟩ ⟨0,0⟩ 2))))
private theorem c_65 : checkTwoVarTree false (589824) (688128) (65536) (32768) (-720896) (-720896) (65536) (65536) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY3 .skip (.splitX2 .skip (.splitX3 .skip (.splitY3 .skip (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.leaf ⟨67,0⟩ ⟨10,-20⟩ ⟨0,0⟩ 3))))))))
private theorem c_66 : checkTwoVarTree false (589824) (753664) (65536) (32768) (-753664) (-753664) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX2 .skip (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨9,-24⟩ ⟨0,0⟩ 3)))) (.splitY2 (.splitX2 (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨11,-24⟩ ⟨0,0⟩ 6)) (.leaf ⟨128,0⟩ ⟨12,-23⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY3 (.leaf ⟨128,0⟩ ⟨10,-23⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨10,-23⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitX3 (.splitY3 .skip (.leaf ⟨140,0⟩ ⟨20,-39⟩ ⟨0,0⟩ 5)) (.leaf ⟨126,-16⟩ ⟨11,-38⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,-36⟩ ⟨-3,-49⟩ ⟨0,0⟩ 6)))))
private theorem c_67 : checkTwoVarTree false (589824) (753664) (65536) (32768) (-688128) (-753664) (32768) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitX3 t_66 t_67
private theorem c_68 : checkTwoVarTree false (589824) (753664) (65536) (32768) (-720896) (-753664) (65536) (32768) t_68 = true := combine_splitX3 (by decide) c_66 c_67
private def t_69 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 .skip (.splitY2 .skip (.splitX2 .skip (.leafQ3 6)))) (.splitY2 (.splitX2 .skip (.leaf ⟨96,0⟩ ⟨12,-23⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨128,0⟩ ⟨10,-23⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨20,-39⟩ ⟨0,0⟩ 4)))))
private theorem c_69 : checkTwoVarTree false (589824) (753664) (65536) (32768) (-753664) (-704512) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitX2 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨5,-13⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 6)) (.splitY2 (.leaf ⟨32,0⟩ ⟨3,-6⟩ ⟨0,0⟩ 3) (.leafQ3 4))) (.leaf ⟨128,0⟩ ⟨11,-24⟩ ⟨0,0⟩ 3)))
private theorem c_70 : checkTwoVarTree false (589824) (753664) (65536) (32768) (-753664) (-671744) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitY3 t_69 t_70
private theorem c_71 : checkTwoVarTree false (589824) (753664) (65536) (32768) (-753664) (-688128) (32768) (32768) t_71 = true := combine_splitY3 (by decide) c_69 c_70
private def t_72 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)
private theorem c_72 : checkTwoVarTree false (589824) (753664) (65536) (32768) (-688128) (-688128) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX3 t_71 t_72
private theorem c_73 : checkTwoVarTree false (589824) (753664) (65536) (32768) (-720896) (-688128) (65536) (32768) t_73 = true := combine_splitX3 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitY3 t_68 t_73
private theorem c_74 : checkTwoVarTree false (589824) (753664) (65536) (32768) (-720896) (-720896) (65536) (65536) t_74 = true := combine_splitY3 (by decide) c_68 c_73
private def t_75 : TwoVarTree := .splitY2 t_65 t_74
private theorem c_75 : checkTwoVarTree false (589824) (720896) (65536) (65536) (-720896) (-720896) (65536) (65536) t_75 = true := combine_splitY2 (by decide) c_65 c_74
private def t_76 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨72,2⟩ ⟨6,-13⟩ ⟨0,0⟩ 2))))
private theorem c_76 : checkTwoVarTree false (589824) (720896) (65536) (65536) (-589824) (-720896) (65536) (65536) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitX3 t_75 t_76
private theorem c_77 : checkTwoVarTree false (589824) (720896) (65536) (65536) (-655360) (-720896) (131072) (65536) t_77 = true := combine_splitX3 (by decide) c_75 c_76
private def t_78 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.splitX3 (.splitY3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨6,-13⟩ ⟨0,0⟩ 2))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_78 : checkTwoVarTree false (589824) (720896) (65536) (65536) (-655360) (-589824) (131072) (65536) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitY3 t_77 t_78
private theorem c_79 : checkTwoVarTree false (589824) (720896) (65536) (65536) (-655360) (-655360) (131072) (131072) t_79 = true := combine_splitY3 (by decide) c_77 c_78
private def t_80 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 .skip (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7))) (.splitY2 (.leaf ⟨128,0⟩ ⟨7,-11⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨58,0⟩ ⟨7,-11⟩ ⟨0,0⟩ 5) (.leaf ⟨32,0⟩ ⟨5,-7⟩ ⟨0,0⟩ 3)))) (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨52,0⟩ ⟨7,-11⟩ ⟨0,0⟩ 8) (.leaf ⟨130,-6⟩ ⟨15,-42⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_80 : checkTwoVarTree false (688128) (688128) (32768) (32768) (-720896) (-720896) (65536) (65536) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 .skip (.splitY3 .skip (.splitY2 (.leaf ⟨144,-8⟩ ⟨20,-41⟩ ⟨0,0⟩ 4) (.leaf ⟨106,-2⟩ ⟨18,-39⟩ ⟨0,0⟩ 4)))) (.splitY2 (.leaf ⟨142,-16⟩ ⟨20,-41⟩ ⟨0,0⟩ 8) (.leaf ⟨128,0⟩ ⟨18,-39⟩ ⟨0,0⟩ 3))) (.splitY2 (.leaf ⟨90,-12⟩ ⟨12,-23⟩ ⟨0,0⟩ 6) (.leaf ⟨128,0⟩ ⟨18,-39⟩ ⟨0,0⟩ 3)))
private theorem c_81 : checkTwoVarTree false (753664) (688128) (32768) (32768) (-720896) (-753664) (65536) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨124,-32⟩ ⟨11,-39⟩ ⟨0,0⟩ 3) (.leaf ⟨120,-4⟩ ⟨23,-43⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨18,-39⟩ ⟨0,0⟩ 3)) (.leaf ⟨70,2⟩ ⟨15,-19⟩ ⟨0,0⟩ 5))
private theorem c_82 : checkTwoVarTree false (753664) (688128) (32768) (32768) (-720896) (-688128) (65536) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitY3 t_81 t_82
private theorem c_83 : checkTwoVarTree false (753664) (688128) (32768) (32768) (-720896) (-720896) (65536) (65536) t_83 = true := combine_splitY3 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitX2 t_80 t_83
private theorem c_84 : checkTwoVarTree false (720896) (688128) (65536) (32768) (-720896) (-720896) (65536) (65536) t_84 = true := combine_splitX2 (by decide) c_80 c_83
private def t_85 : TwoVarTree := (.splitX3 .skip (.splitY3 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨112,-20⟩ ⟨13,-41⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨104,12⟩ ⟨21,-37⟩ ⟨0,0⟩ 3) (.leaf ⟨130,-2⟩ ⟨18,-65⟩ ⟨0,0⟩ 3)))))
private theorem c_85 : checkTwoVarTree false (688128) (753664) (32768) (32768) (-753664) (-770048) (32768) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨102,-12⟩ ⟨13,-41⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨146,-2⟩ ⟨15,-68⟩ ⟨0,0⟩ 4) (.leaf ⟨124,-8⟩ ⟨18,-65⟩ ⟨0,0⟩ 3)))) (.splitY2 (.splitX2 (.leaf ⟨116,-8⟩ ⟨13,-37⟩ ⟨0,0⟩ 4) (.leaf ⟨106,-14⟩ ⟨13,-41⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨96,-10⟩ ⟨9,-41⟩ ⟨0,0⟩ 4) (.leaf ⟨130,-12⟩ ⟨18,-65⟩ ⟨0,0⟩ 3))))
private theorem c_86 : checkTwoVarTree false (688128) (753664) (32768) (32768) (-753664) (-737280) (32768) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitY3 t_85 t_86
private theorem c_87 : checkTwoVarTree false (688128) (753664) (32768) (32768) (-753664) (-753664) (32768) (32768) t_87 = true := combine_splitY3 (by decide) c_85 c_86
private def t_88 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨84,8⟩ ⟨13,-22⟩ ⟨0,0⟩ 5) (.leaf ⟨112,-8⟩ ⟨14,-41⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨59,10⟩ ⟨12,-21⟩ ⟨0,0⟩ 5) (.leaf ⟨100,175⟩ ⟨96,-14⟩ ⟨0,0⟩ 3)))
private theorem c_88 : checkTwoVarTree false (688128) (753664) (32768) (32768) (-688128) (-753664) (32768) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitX3 t_87 t_88
private theorem c_89 : checkTwoVarTree false (688128) (753664) (32768) (32768) (-720896) (-753664) (65536) (32768) t_89 = true := combine_splitX3 (by decide) c_87 c_88
private def t_90 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨11,-42⟩ ⟨0,0⟩ 3) (.leaf ⟨108,-8⟩ ⟨15,-45⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨146,-10⟩ ⟨15,-68⟩ ⟨0,0⟩ 5) (.leaf ⟨96,-16⟩ ⟨10,-41⟩ ⟨0,0⟩ 3)) (.leaf ⟨72,-5⟩ ⟨8,-34⟩ ⟨0,0⟩ 4)) (.leaf ⟨65,157⟩ ⟨96,-8⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))
private theorem c_90 : checkTwoVarTree false (688128) (753664) (32768) (32768) (-720896) (-688128) (65536) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitY3 t_89 t_90
private theorem c_91 : checkTwoVarTree false (688128) (753664) (32768) (32768) (-720896) (-720896) (65536) (65536) t_91 = true := combine_splitY3 (by decide) c_89 c_90
private def t_92 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 .skip (.splitY3 .skip (.splitY2 (.leaf ⟨128,-8⟩ ⟨26,-63⟩ ⟨0,0⟩ 8) (.leaf ⟨74,2⟩ ⟨19,-46⟩ ⟨0,0⟩ 4)))) (.splitY2 (.splitX2 (.leaf ⟨136,-6⟩ ⟨25,-64⟩ ⟨0,0⟩ 3) (.leaf ⟨112,2⟩ ⟨33,-61⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨78,0⟩ ⟨16,-47⟩ ⟨0,0⟩ 2) .skip))) (.splitY2 (.splitX2 (.leaf ⟨150,-8⟩ ⟨25,-65⟩ ⟨0,0⟩ 3) (.leaf ⟨20,37⟩ ⟨24,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨56,0⟩ ⟨11,-31⟩ ⟨0,0⟩ 2) .skip)))
private theorem c_92 : checkTwoVarTree false (753664) (753664) (32768) (32768) (-720896) (-753664) (65536) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨64,0⟩ ⟨13,-31⟩ ⟨0,0⟩ 8) (.splitX2 (.leaf ⟨71,147⟩ ⟨112,-14⟩ ⟨0,0⟩ 3) .skip)) (.leaf ⟨64,0⟩ ⟨14,-33⟩ ⟨0,0⟩ 4))
private theorem c_93 : checkTwoVarTree false (753664) (753664) (32768) (32768) (-720896) (-688128) (65536) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitY3 t_92 t_93
private theorem c_94 : checkTwoVarTree false (753664) (753664) (32768) (32768) (-720896) (-720896) (65536) (65536) t_94 = true := combine_splitY3 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitX2 t_91 t_94
private theorem c_95 : checkTwoVarTree false (720896) (753664) (65536) (32768) (-720896) (-720896) (65536) (65536) t_95 = true := combine_splitX2 (by decide) c_91 c_94
private def t_96 : TwoVarTree := .splitY2 t_84 t_95
private theorem c_96 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-720896) (-720896) (65536) (65536) t_96 = true := combine_splitY2 (by decide) c_84 c_95
private def t_97 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨7,-11⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨17,-21⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨53,0⟩ ⟨7,-12⟩ ⟨0,0⟩ 2)) (.leaf ⟨64,0⟩ ⟨7,-12⟩ ⟨0,0⟩ 1)) (.splitY3 (.splitX3 (.leaf ⟨144,-16⟩ ⟨28,-67⟩ ⟨0,0⟩ 7) (.leaf ⟨128,0⟩ ⟨27,-39⟩ ⟨0,0⟩ 1)) (.leaf ⟨128,0⟩ ⟨27,-39⟩ ⟨0,0⟩ 1))))
private theorem c_97 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-589824) (-720896) (65536) (65536) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitX3 t_96 t_97
private theorem c_98 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-655360) (-720896) (131072) (65536) t_98 = true := combine_splitX3 (by decide) c_96 c_97
private def t_99 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨27,0⟩ ⟨4,-6⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨128,0⟩ ⟨31,-39⟩ ⟨0,0⟩ 2)))
private theorem c_99 : checkTwoVarTree false (720896) (688128) (65536) (32768) (-720896) (-589824) (65536) (65536) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨128,0⟩ ⟨24,-39⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨100,10⟩ ⟨24,-43⟩ ⟨0,0⟩ 2) (.leaf ⟨22,75⟩ ⟨48,4⟩ ⟨0,0⟩ 2))) (.leaf ⟨128,0⟩ ⟨25,-43⟩ ⟨0,0⟩ 2)) (.leaf ⟨112,0⟩ ⟨27,-46⟩ ⟨0,0⟩ 5))
private theorem c_100 : checkTwoVarTree false (688128) (753664) (32768) (32768) (-720896) (-589824) (65536) (65536) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨116,145⟩ ⟨112,-18⟩ ⟨0,0⟩ 3) (.leaf ⟨128,-8⟩ ⟨39,-96⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨45,-65⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨44,-63⟩ ⟨0,0⟩ 2))
private theorem c_101 : checkTwoVarTree false (753664) (753664) (32768) (32768) (-720896) (-589824) (65536) (65536) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitX2 t_100 t_101
private theorem c_102 : checkTwoVarTree false (720896) (753664) (65536) (32768) (-720896) (-589824) (65536) (65536) t_102 = true := combine_splitX2 (by decide) c_100 c_101
private def t_103 : TwoVarTree := .splitY2 t_99 t_102
private theorem c_103 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-720896) (-589824) (65536) (65536) t_103 = true := combine_splitY2 (by decide) c_99 c_102
private def t_104 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_104 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-589824) (-589824) (65536) (65536) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitX3 t_103 t_104
private theorem c_105 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-655360) (-589824) (131072) (65536) t_105 = true := combine_splitX3 (by decide) c_103 c_104
private def t_106 : TwoVarTree := .splitY3 t_98 t_105
private theorem c_106 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-655360) (-655360) (131072) (131072) t_106 = true := combine_splitY3 (by decide) c_98 c_105
private def t_107 : TwoVarTree := .splitX2 t_79 t_106
private theorem c_107 : checkTwoVarTree false (655360) (720896) (131072) (65536) (-655360) (-655360) (131072) (131072) t_107 = true := combine_splitX2 (by decide) c_79 c_106
private def t_108 : TwoVarTree := .splitY2 t_64 t_107
private theorem c_108 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-655360) (-655360) (131072) (131072) t_108 = true := combine_splitY2 (by decide) c_64 c_107
private def t_109 : TwoVarTree := .splitX3 t_61 t_108
private theorem c_109 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-786432) (-655360) (262144) (131072) t_109 = true := combine_splitX3 (by decide) c_61 c_108
private def t_110 : TwoVarTree := .splitY3 t_16 t_109
private theorem c_110 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-786432) (-786432) (262144) (262144) t_110 = true := combine_splitY3 (by decide) c_16 c_109
private def t_111 : TwoVarTree := .skip
private theorem c_111 : checkTwoVarTree false (917504) (655360) (131072) (131072) (-917504) (-917504) (131072) (131072) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := (.splitX2 (.splitY3 .skip (.splitX3 (.splitY2 (.leaf ⟨128,0⟩ ⟨10,-9⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨128,0⟩ ⟨19,-19⟩ ⟨0,0⟩ 3) (.leaf ⟨112,2⟩ ⟨29,-33⟩ ⟨0,0⟩ 3))) (.splitY2 (.leaf ⟨128,0⟩ ⟨10,-9⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨118,16⟩ ⟨19,-19⟩ ⟨0,0⟩ 5) (.leaf ⟨154,161⟩ ⟨72,-2⟩ ⟨0,0⟩ 3))))) .skip)
private theorem c_112 : checkTwoVarTree false (917504) (589824) (131072) (65536) (-655360) (-917504) (131072) (131072) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := (.splitX2 (.splitY3 .skip (.splitX3 (.splitY2 (.splitX2 (.splitY3 .skip (.splitX3 .skip (.splitY2 (.leaf ⟨102,165⟩ ⟨80,0⟩ ⟨0,0⟩ 2) (.leaf ⟨130,2⟩ ⟨35,-59⟩ ⟨0,0⟩ 3)))) .skip) .skip) (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨128,0⟩ ⟨23,-37⟩ ⟨0,0⟩ 5) (.leaf ⟨128,0⟩ ⟨23,-36⟩ ⟨0,0⟩ 3)) .skip) .skip))) .skip)
private theorem c_113 : checkTwoVarTree false (917504) (720896) (131072) (65536) (-655360) (-917504) (131072) (131072) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitY2 t_112 t_113
private theorem c_114 : checkTwoVarTree false (917504) (655360) (131072) (131072) (-655360) (-917504) (131072) (131072) t_114 = true := combine_splitY2 (by decide) c_112 c_113
private def t_115 : TwoVarTree := .splitX3 t_111 t_114
private theorem c_115 : checkTwoVarTree false (917504) (655360) (131072) (131072) (-786432) (-917504) (262144) (131072) t_115 = true := combine_splitX3 (by decide) c_111 c_114
private def t_116 : TwoVarTree := (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨140,-10⟩ ⟨33,-34⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY3 .skip (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨26,-37⟩ ⟨0,0⟩ 5))) (.leaf ⟨120,4⟩ ⟨47,-54⟩ ⟨0,0⟩ 5))))
private theorem c_116 : checkTwoVarTree false (851968) (589824) (65536) (65536) (-917504) (-720896) (131072) (65536) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := .skip
private theorem c_117 : checkTwoVarTree false (851968) (589824) (65536) (65536) (-983040) (-589824) (65536) (65536) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨18,-21⟩ ⟨0,0⟩ 3) (.leaf ⟨47,49⟩ ⟨32,0⟩ ⟨0,0⟩ 4))
private theorem c_118 : checkTwoVarTree false (851968) (557056) (65536) (32768) (-851968) (-589824) (65536) (65536) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := (.splitY3 (.leaf ⟨64,0⟩ ⟨13,-18⟩ ⟨0,0⟩ 6) (.splitX3 (.splitY3 (.splitX3 (.leafQ3 4) (.splitY3 (.leafQ3 4) (.leafQ3 3))) (.splitX3 (.leafQ3 3) (.leafQ3 4))) (.leaf ⟨128,0⟩ ⟨27,-37⟩ ⟨0,0⟩ 2)))
private theorem c_119 : checkTwoVarTree false (819200) (622592) (32768) (32768) (-851968) (-589824) (65536) (65536) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := (.splitY3 (.leaf ⟨105,116⟩ ⟨112,-4⟩ ⟨0,0⟩ 5) (.leaf ⟨132,2⟩ ⟨72,-79⟩ ⟨0,0⟩ 8))
private theorem c_120 : checkTwoVarTree false (884736) (622592) (32768) (32768) (-851968) (-589824) (65536) (65536) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := .splitX2 t_119 t_120
private theorem c_121 : checkTwoVarTree false (851968) (622592) (65536) (32768) (-851968) (-589824) (65536) (65536) t_121 = true := combine_splitX2 (by decide) c_119 c_120
private def t_122 : TwoVarTree := .splitY2 t_118 t_121
private theorem c_122 : checkTwoVarTree false (851968) (589824) (65536) (65536) (-851968) (-589824) (65536) (65536) t_122 = true := combine_splitY2 (by decide) c_118 c_121
private def t_123 : TwoVarTree := .splitX3 t_117 t_122
private theorem c_123 : checkTwoVarTree false (851968) (589824) (65536) (65536) (-917504) (-589824) (131072) (65536) t_123 = true := combine_splitX3 (by decide) c_117 c_122
private def t_124 : TwoVarTree := .splitY3 t_116 t_123
private theorem c_124 : checkTwoVarTree false (851968) (589824) (65536) (65536) (-917504) (-655360) (131072) (131072) t_124 = true := combine_splitY3 (by decide) c_116 c_123
private def t_125 : TwoVarTree := .skip
private theorem c_125 : checkTwoVarTree false (983040) (589824) (65536) (65536) (-917504) (-655360) (131072) (131072) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := .splitX2 t_124 t_125
private theorem c_126 : checkTwoVarTree false (917504) (589824) (131072) (65536) (-917504) (-655360) (131072) (131072) t_126 = true := combine_splitX2 (by decide) c_124 c_125
private def t_127 : TwoVarTree := (.splitX3 .skip (.splitY3 .skip (.splitX3 .skip (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨64,0⟩ ⟨18,-29⟩ ⟨0,0⟩ 5) .skip) (.splitX2 (.splitX3 .skip (.splitY2 (.leaf ⟨87,136⟩ ⟨96,4⟩ ⟨0,0⟩ 3) (.leaf ⟨134,6⟩ ⟨52,-87⟩ ⟨0,0⟩ 3))) .skip)) .skip))))
private theorem c_127 : checkTwoVarTree false (851968) (720896) (65536) (65536) (-917504) (-720896) (131072) (65536) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := .skip
private theorem c_128 : checkTwoVarTree false (851968) (720896) (65536) (65536) (-983040) (-589824) (65536) (65536) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitX3 .skip (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨-1,1⟩ ⟨112,-18⟩ 5) (.leaf ⟨0,0⟩ ⟨-1,1⟩ ⟨128,0⟩ 4)) (.leafQ3 3)))) (.splitY2 (.leaf ⟨107,136⟩ ⟨112,-10⟩ ⟨0,0⟩ 4) (.leaf ⟨86,129⟩ ⟨128,-8⟩ ⟨0,0⟩ 4)))
private theorem c_129 : checkTwoVarTree false (819200) (688128) (32768) (32768) (-851968) (-622592) (65536) (32768) t_129 = true := by decide +kernel
private def t_130 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 (.leafQ3 3) (.leafQ3 4)) (.splitX3 (.leafQ3 3) (.leafQ3 3))) (.splitY2 (.leaf ⟨106,121⟩ ⟨112,-12⟩ ⟨0,0⟩ 3) (.leaf ⟨144,0⟩ ⟨72,-109⟩ ⟨0,0⟩ 3)))
private theorem c_130 : checkTwoVarTree false (819200) (688128) (32768) (32768) (-851968) (-557056) (65536) (32768) t_130 = true := by decide +kernel
private def t_131 : TwoVarTree := .splitY3 t_129 t_130
private theorem c_131 : checkTwoVarTree false (819200) (688128) (32768) (32768) (-851968) (-589824) (65536) (65536) t_131 = true := combine_splitY3 (by decide) c_129 c_130
private def t_132 : TwoVarTree := .skip
private theorem c_132 : checkTwoVarTree false (884736) (688128) (32768) (32768) (-851968) (-589824) (65536) (65536) t_132 = true := by decide +kernel
private def t_133 : TwoVarTree := .splitX2 t_131 t_132
private theorem c_133 : checkTwoVarTree false (851968) (688128) (65536) (32768) (-851968) (-589824) (65536) (65536) t_133 = true := combine_splitX2 (by decide) c_131 c_132
private def t_134 : TwoVarTree := .skip
private theorem c_134 : checkTwoVarTree false (851968) (753664) (65536) (32768) (-851968) (-589824) (65536) (65536) t_134 = true := by decide +kernel
private def t_135 : TwoVarTree := .splitY2 t_133 t_134
private theorem c_135 : checkTwoVarTree false (851968) (720896) (65536) (65536) (-851968) (-589824) (65536) (65536) t_135 = true := combine_splitY2 (by decide) c_133 c_134
private def t_136 : TwoVarTree := .splitX3 t_128 t_135
private theorem c_136 : checkTwoVarTree false (851968) (720896) (65536) (65536) (-917504) (-589824) (131072) (65536) t_136 = true := combine_splitX3 (by decide) c_128 c_135
private def t_137 : TwoVarTree := .splitY3 t_127 t_136
private theorem c_137 : checkTwoVarTree false (851968) (720896) (65536) (65536) (-917504) (-655360) (131072) (131072) t_137 = true := combine_splitY3 (by decide) c_127 c_136
private def t_138 : TwoVarTree := .skip
private theorem c_138 : checkTwoVarTree false (983040) (720896) (65536) (65536) (-917504) (-655360) (131072) (131072) t_138 = true := by decide +kernel
private def t_139 : TwoVarTree := .splitX2 t_137 t_138
private theorem c_139 : checkTwoVarTree false (917504) (720896) (131072) (65536) (-917504) (-655360) (131072) (131072) t_139 = true := combine_splitX2 (by decide) c_137 c_138
private def t_140 : TwoVarTree := .splitY2 t_126 t_139
private theorem c_140 : checkTwoVarTree false (917504) (655360) (131072) (131072) (-917504) (-655360) (131072) (131072) t_140 = true := combine_splitY2 (by decide) c_126 c_139
private def t_141 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨86,0⟩ ⟨19,-19⟩ ⟨0,0⟩ 2))) (.leaf ⟨70,2⟩ ⟨24,-27⟩ ⟨0,0⟩ 4))) (.splitY2 (.leaf ⟨184,-16⟩ ⟨11,-9⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))
private theorem c_141 : checkTwoVarTree false (851968) (589824) (65536) (65536) (-655360) (-720896) (131072) (65536) t_141 = true := by decide +kernel
private def t_142 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨66,-8⟩ ⟨16,-21⟩ ⟨0,0⟩ 5) (.leaf ⟨140,8⟩ ⟨66,-55⟩ ⟨0,0⟩ 2))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_142 : checkTwoVarTree false (851968) (589824) (65536) (65536) (-655360) (-589824) (131072) (65536) t_142 = true := by decide +kernel
private def t_143 : TwoVarTree := .splitY3 t_141 t_142
private theorem c_143 : checkTwoVarTree false (851968) (589824) (65536) (65536) (-655360) (-655360) (131072) (131072) t_143 = true := combine_splitY3 (by decide) c_141 c_142
private def t_144 : TwoVarTree := .skip
private theorem c_144 : checkTwoVarTree false (983040) (589824) (65536) (65536) (-655360) (-655360) (131072) (131072) t_144 = true := by decide +kernel
private def t_145 : TwoVarTree := .splitX2 t_143 t_144
private theorem c_145 : checkTwoVarTree false (917504) (589824) (131072) (65536) (-655360) (-655360) (131072) (131072) t_145 = true := combine_splitX2 (by decide) c_143 c_144
private def t_146 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨72,0⟩ ⟨19,-30⟩ ⟨0,0⟩ 3) (.leaf ⟨52,4⟩ ⟨17,-29⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨59,85⟩ ⟨48,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨39,72⟩ ⟨48,2⟩ ⟨0,0⟩ 3))) (.splitX3 (.splitY2 (.leaf ⟨108,135⟩ ⟨96,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨144,8⟩ ⟨53,-87⟩ ⟨0,0⟩ 3)) (.leaf ⟨70,-6⟩ ⟨20,-31⟩ ⟨0,0⟩ 2))) .skip) .skip) (.splitY2 (.splitX2 (.leaf ⟨107,146⟩ ⟨80,4⟩ ⟨0,0⟩ 3) .skip) .skip))
private theorem c_146 : checkTwoVarTree false (851968) (720896) (65536) (65536) (-655360) (-720896) (131072) (65536) t_146 = true := by decide +kernel
private def t_147 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨32,0⟩ ⟨10,-15⟩ ⟨0,0⟩ 4) .skip) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_147 : checkTwoVarTree false (851968) (720896) (65536) (65536) (-655360) (-589824) (131072) (65536) t_147 = true := by decide +kernel
private def t_148 : TwoVarTree := .splitY3 t_146 t_147
private theorem c_148 : checkTwoVarTree false (851968) (720896) (65536) (65536) (-655360) (-655360) (131072) (131072) t_148 = true := combine_splitY3 (by decide) c_146 c_147
private def t_149 : TwoVarTree := .skip
private theorem c_149 : checkTwoVarTree false (983040) (720896) (65536) (65536) (-655360) (-655360) (131072) (131072) t_149 = true := by decide +kernel
private def t_150 : TwoVarTree := .splitX2 t_148 t_149
private theorem c_150 : checkTwoVarTree false (917504) (720896) (131072) (65536) (-655360) (-655360) (131072) (131072) t_150 = true := combine_splitX2 (by decide) c_148 c_149
private def t_151 : TwoVarTree := .splitY2 t_145 t_150
private theorem c_151 : checkTwoVarTree false (917504) (655360) (131072) (131072) (-655360) (-655360) (131072) (131072) t_151 = true := combine_splitY2 (by decide) c_145 c_150
private def t_152 : TwoVarTree := .splitX3 t_140 t_151
private theorem c_152 : checkTwoVarTree false (917504) (655360) (131072) (131072) (-786432) (-655360) (262144) (131072) t_152 = true := combine_splitX3 (by decide) c_140 c_151
private def t_153 : TwoVarTree := .splitY3 t_115 t_152
private theorem c_153 : checkTwoVarTree false (917504) (655360) (131072) (131072) (-786432) (-786432) (262144) (262144) t_153 = true := combine_splitY3 (by decide) c_115 c_152
private def t_154 : TwoVarTree := .splitX2 t_110 t_153
private theorem c_154 : checkTwoVarTree false (786432) (655360) (262144) (131072) (-786432) (-786432) (262144) (262144) t_154 = true := combine_splitX2 (by decide) c_110 c_153

def s2_tree_81 : TwoVarTree := t_154
theorem s2_cert_81 : checkTwoVarTree false (786432) (655360) (262144) (131072) (-786432) (-786432) (262144) (262144) s2_tree_81 = true := c_154

end DualSmale
