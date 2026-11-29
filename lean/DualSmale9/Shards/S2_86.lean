import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitX3 .skip (.splitY3 (.leafQ3 3) (.leafQ3 4))))
private theorem c_0 : checkTwoVarTree false (393216) (851968) (131072) (65536) (-983040) (-491520) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitY2 (.leafQ3 6) (.splitX2 (.leafQ3 4) (.leafQ3 3))) (.splitY2 (.splitX2 (.leafQ3 5) (.leafQ3 4)) (.splitX2 (.splitX3 .skip (.leafQ3 3)) (.leafQ3 6)))))
private theorem c_1 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-983040) (-491520) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 .skip (.splitY3 (.leafQ3 7) (.splitY2 (.leafQ3 4) .skip)))
private theorem c_2 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-983040) (-491520) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX2 t_1 t_2
private theorem c_3 : checkTwoVarTree false (393216) (983040) (131072) (65536) (-983040) (-491520) (65536) (32768) t_3 = true := combine_splitX2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitY2 t_0 t_3
private theorem c_4 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-983040) (-491520) (65536) (32768) t_4 = true := combine_splitY2 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY3 .skip (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.leafQ3 2)))))) (.splitX3 .skip (.splitY3 (.splitY2 .skip (.leafQ3 4)) (.splitY2 (.leafQ3 5) (.splitX2 (.leafQ3 4) (.leafQ3 3))))))
private theorem c_5 : checkTwoVarTree false (393216) (851968) (131072) (65536) (-983040) (-425984) (65536) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .skip
private theorem c_6 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-1015808) (-425984) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 .skip (.leafQ3 3)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leafQ3 2))) (.splitX2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leafQ3 4)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leafQ3 3))))
private theorem c_7 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-950272) (-442368) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 4)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_8 : checkTwoVarTree false (327680) (950272) (65536) (32768) (-950272) (-409600) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨144,10⟩ 6) (.leafQ3 5)) (.splitY3 (.leafQ3 4) (.leafQ3 6))) (.splitX3 (.leafQ3 4) (.leafQ3 5)))
private theorem c_9 : checkTwoVarTree false (327680) (1015808) (65536) (32768) (-950272) (-409600) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY2 t_8 t_9
private theorem c_10 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-950272) (-409600) (32768) (16384) t_10 = true := combine_splitY2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitY3 t_7 t_10
private theorem c_11 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-950272) (-425984) (32768) (32768) t_11 = true := combine_splitY3 (by decide) c_7 c_10
private def t_12 : TwoVarTree := .splitX3 t_6 t_11
private theorem c_12 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-983040) (-425984) (65536) (32768) t_12 = true := combine_splitX3 (by decide) c_6 c_11
private def t_13 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 3)) .skip) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 5)) .skip)))
private theorem c_13 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-983040) (-425984) (65536) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX2 t_12 t_13
private theorem c_14 : checkTwoVarTree false (393216) (983040) (131072) (65536) (-983040) (-425984) (65536) (32768) t_14 = true := combine_splitX2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitY2 t_5 t_14
private theorem c_15 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-983040) (-425984) (65536) (32768) t_15 = true := combine_splitY2 (by decide) c_5 c_14
private def t_16 : TwoVarTree := .splitY3 t_4 t_15
private theorem c_16 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-983040) (-458752) (65536) (65536) t_16 = true := combine_splitY3 (by decide) c_4 c_15
private def t_17 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 4)) (.splitY2 .skip (.splitX2 (.leafQ3 4) (.leafQ3 3)))) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 5)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_17 : checkTwoVarTree false (327680) (851968) (65536) (65536) (-851968) (-491520) (65536) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 5)) (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))
private theorem c_18 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-851968) (-491520) (65536) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree false (393216) (851968) (131072) (65536) (-851968) (-491520) (65536) (32768) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.splitX2 (.leafQ3 5) (.leafQ3 3)))
private theorem c_20 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-884736) (-507904) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 4)) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 2) (.leafQ3 3))))
private theorem c_21 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-884736) (-475136) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY3 t_20 t_21
private theorem c_22 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-884736) (-491520) (32768) (32768) t_22 = true := combine_splitY3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 3)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 4)))
private theorem c_23 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-819200) (-507904) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 4)) (.splitX2 (.splitY2 (.leaf ⟨36,109⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨3,83⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))
private theorem c_24 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-819200) (-475136) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY3 t_23 t_24
private theorem c_25 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-819200) (-491520) (32768) (32768) t_25 = true := combine_splitY3 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitX3 t_22 t_25
private theorem c_26 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-851968) (-491520) (65536) (32768) t_26 = true := combine_splitX3 (by decide) c_22 c_25
private def t_27 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.splitY2 (.leafQ3 6) .skip)) (.splitY3 (.splitY2 (.leafQ3 4) .skip) (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) .skip)))
private theorem c_27 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-851968) (-491520) (65536) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX2 t_26 t_27
private theorem c_28 : checkTwoVarTree false (393216) (983040) (131072) (65536) (-851968) (-491520) (65536) (32768) t_28 = true := combine_splitX2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitY2 t_19 t_28
private theorem c_29 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-851968) (-491520) (65536) (32768) t_29 = true := combine_splitY2 (by decide) c_19 c_28
private def t_30 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leafQ3 2)) (.leafQ3 4))) (.splitY2 (.leaf ⟨158,18⟩ ⟨0,0⟩ ⟨0,-1⟩ 4) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_30 : checkTwoVarTree false (327680) (851968) (65536) (65536) (-851968) (-425984) (65536) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 3) (.leafQ3 3))) (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.splitX2 (.leafQ3 6) (.leafQ3 4)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_31 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-851968) (-425984) (65536) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX2 t_30 t_31
private theorem c_32 : checkTwoVarTree false (393216) (851968) (131072) (65536) (-851968) (-425984) (65536) (32768) t_32 = true := combine_splitX2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3))) (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 4)) (.splitX3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_33 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-884736) (-442368) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 4)) (.splitX3 (.leafQ3 3) (.leafQ3 3))) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨39,-122⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨45,-120⟩ ⟨0,0⟩ 3)) .skip) (.splitY2 (.leaf ⟨128,0⟩ ⟨-11,-128⟩ ⟨0,0⟩ 3) .skip)))
private theorem c_34 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-884736) (-409600) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY3 t_33 t_34
private theorem c_35 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-884736) (-425984) (32768) (32768) t_35 = true := combine_splitY3 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitX3 (.leafQ3 3) (.leaf ⟨128,0⟩ ⟨13,-84⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.splitX2 (.leaf ⟨32,0⟩ ⟨11,-30⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨-11,-128⟩ ⟨0,0⟩ 2)))
private theorem c_36 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-819200) (-425984) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX3 t_35 t_36
private theorem c_37 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-851968) (-425984) (65536) (32768) t_37 = true := combine_splitX3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 5) (.leafQ3 3)) .skip) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 2) (.leafQ3 3))) .skip)) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) .skip))
private theorem c_38 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-851968) (-425984) (65536) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX2 t_37 t_38
private theorem c_39 : checkTwoVarTree false (393216) (983040) (131072) (65536) (-851968) (-425984) (65536) (32768) t_39 = true := combine_splitX2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitY2 t_32 t_39
private theorem c_40 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-851968) (-425984) (65536) (32768) t_40 = true := combine_splitY2 (by decide) c_32 c_39
private def t_41 : TwoVarTree := .splitY3 t_29 t_40
private theorem c_41 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-851968) (-458752) (65536) (65536) t_41 = true := combine_splitY3 (by decide) c_29 c_40
private def t_42 : TwoVarTree := .splitX3 t_16 t_41
private theorem c_42 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-917504) (-458752) (131072) (65536) t_42 = true := combine_splitX3 (by decide) c_16 c_41

def s2_tree_86 : TwoVarTree := t_42
theorem s2_cert_86 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-917504) (-458752) (131072) (65536) s2_tree_86 = true := c_42

end DualSmale
