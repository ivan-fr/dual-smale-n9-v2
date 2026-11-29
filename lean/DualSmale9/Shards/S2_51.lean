import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 4) (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 7))) (.splitX2 (.splitY2 (.leaf ⟨128,-16⟩ ⟨0,0⟩ ⟨-1,0⟩ 5) .skip) (.splitY2 (.splitY3 (.leaf ⟨136,-16⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨134,-14⟩ ⟨0,0⟩ ⟨-1,0⟩ 5)) (.splitX2 (.splitY2 (.leaf ⟨128,-18⟩ ⟨0,0⟩ ⟨-1,0⟩ 4) .skip) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 5) .skip)))))
private theorem c_0 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (-983040) (-458752) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨134,90⟩ ⟨0,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨128,32⟩ ⟨0,0⟩ ⟨0,-1⟩ 5)) (.splitY2 (.splitY3 (.leaf ⟨144,72⟩ ⟨0,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨156,60⟩ ⟨0,0⟩ ⟨0,-1⟩ 2)) (.splitY3 (.leaf ⟨132,90⟩ ⟨0,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨148,90⟩ ⟨0,0⟩ ⟨0,-1⟩ 3))))
private theorem c_1 : checkTwoVarTree false (-393216) (851968) (131072) (65536) (-851968) (-458752) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨160,-14⟩ ⟨0,-1⟩ ⟨-1,0⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) .skip) (.splitY2 (.leaf ⟨176,-30⟩ ⟨-1,0⟩ ⟨-1,0⟩ 3) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))) .skip)
private theorem c_2 : checkTwoVarTree false (-458752) (983040) (65536) (65536) (-851968) (-458752) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.leaf ⟨192,-50⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.splitX2 (.splitY2 (.leaf ⟨134,90⟩ ⟨0,0⟩ ⟨0,-1⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨130,90⟩ ⟨0,0⟩ ⟨0,-1⟩ 3)))
private theorem c_3 : checkTwoVarTree false (-327680) (950272) (65536) (32768) (-851968) (-458752) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 7) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) .skip)
private theorem c_4 : checkTwoVarTree false (-360448) (1015808) (32768) (32768) (-851968) (-458752) (65536) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨190,-4⟩ ⟨1,0⟩ 4) (.leaf ⟨1,0⟩ ⟨218,-8⟩ ⟨1,0⟩ 3)) (.splitY2 (.leaf ⟨1,0⟩ ⟨178,0⟩ ⟨1,0⟩ 5) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3)))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 2))
private theorem c_5 : checkTwoVarTree false (-294912) (999424) (32768) (16384) (-851968) (-491520) (65536) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨218,6⟩ ⟨1,-1⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_6 : checkTwoVarTree false (-294912) (999424) (32768) (16384) (-851968) (-425984) (65536) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY3 t_5 t_6
private theorem c_7 : checkTwoVarTree false (-294912) (999424) (32768) (16384) (-851968) (-458752) (65536) (65536) t_7 = true := combine_splitY3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .skip
private theorem c_8 : checkTwoVarTree false (-294912) (1032192) (32768) (16384) (-851968) (-458752) (65536) (65536) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY2 t_7 t_8
private theorem c_9 : checkTwoVarTree false (-294912) (1015808) (32768) (32768) (-851968) (-458752) (65536) (65536) t_9 = true := combine_splitY2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitX2 t_4 t_9
private theorem c_10 : checkTwoVarTree false (-327680) (1015808) (65536) (32768) (-851968) (-458752) (65536) (65536) t_10 = true := combine_splitX2 (by decide) c_4 c_9
private def t_11 : TwoVarTree := .splitY2 t_3 t_10
private theorem c_11 : checkTwoVarTree false (-327680) (983040) (65536) (65536) (-851968) (-458752) (65536) (65536) t_11 = true := combine_splitY2 (by decide) c_3 c_10
private def t_12 : TwoVarTree := .splitX2 t_2 t_11
private theorem c_12 : checkTwoVarTree false (-393216) (983040) (131072) (65536) (-851968) (-458752) (65536) (65536) t_12 = true := combine_splitX2 (by decide) c_2 c_11
private def t_13 : TwoVarTree := .splitY2 t_1 t_12
private theorem c_13 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (-851968) (-458752) (65536) (65536) t_13 = true := combine_splitY2 (by decide) c_1 c_12
private def t_14 : TwoVarTree := .splitX3 t_0 t_13
private theorem c_14 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (-917504) (-458752) (131072) (65536) t_14 = true := combine_splitX3 (by decide) c_0 c_13
private def t_15 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 4) (.splitX3 (.leaf ⟨112,-6⟩ ⟨0,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨120,2⟩ ⟨0,-1⟩ ⟨-1,0⟩ 3))) (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨124,-4⟩ ⟨0,-1⟩ ⟨-1,0⟩ 3) (.splitX3 .skip (.leaf ⟨128,-14⟩ ⟨-1,0⟩ ⟨-1,0⟩ 2))) (.splitY3 (.leaf ⟨120,-6⟩ ⟨-1,0⟩ ⟨-1,0⟩ 4) (.splitX3 .skip (.leaf ⟨140,8⟩ ⟨-1,0⟩ ⟨-1,0⟩ 2))))))
private theorem c_15 : checkTwoVarTree false (-393216) (851968) (131072) (65536) (-983040) (-327680) (65536) (65536) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨124,22⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.splitX3 (.leaf ⟨108,16⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨112,24⟩ ⟨-1,-1⟩ ⟨-1,0⟩ 2))) .skip) (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨120,36⟩ ⟨0,0⟩ ⟨-1,0⟩ 4)) (.splitY3 (.leaf ⟨126,6⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.splitX3 (.leaf ⟨108,6⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2))))) .skip)
private theorem c_16 : checkTwoVarTree false (-458752) (983040) (65536) (65536) (-983040) (-327680) (65536) (65536) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitX3 (.leaf ⟨120,-8⟩ ⟨0,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨144,-12⟩ ⟨0,0⟩ ⟨-1,0⟩ 5))
private theorem c_17 : checkTwoVarTree false (-327680) (950272) (65536) (32768) (-983040) (-360448) (65536) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨112,-6⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨126,18⟩ ⟨-1,-1⟩ ⟨-1,0⟩ 2)) (.splitX3 (.leaf ⟨112,4⟩ ⟨0,0⟩ ⟨-1,0⟩ 5) (.leaf ⟨120,10⟩ ⟨-1,-1⟩ ⟨-1,0⟩ 2))) (.splitX3 (.splitY3 (.leaf ⟨120,12⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨112,40⟩ ⟨0,0⟩ ⟨-1,0⟩ 4)) (.leaf ⟨128,14⟩ ⟨-1,-1⟩ ⟨-1,0⟩ 3)))
private theorem c_18 : checkTwoVarTree false (-327680) (950272) (65536) (32768) (-983040) (-294912) (65536) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY3 t_17 t_18
private theorem c_19 : checkTwoVarTree false (-327680) (950272) (65536) (32768) (-983040) (-327680) (65536) (65536) t_19 = true := combine_splitY3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨112,-14⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨204,16⟩ ⟨1,-1⟩ 5))) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3))) .skip)
private theorem c_20 : checkTwoVarTree false (-360448) (1015808) (32768) (32768) (-983040) (-327680) (65536) (65536) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨120,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨130,18⟩ ⟨-1,-1⟩ ⟨-1,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨112,30⟩ ⟨0,0⟩ ⟨-1,0⟩ 6) (.splitY2 (.leaf ⟨1,0⟩ ⟨136,4⟩ ⟨1,-1⟩ 7) (.leaf ⟨1,0⟩ ⟨184,4⟩ ⟨1,-1⟩ 4))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3))) .skip)
private theorem c_21 : checkTwoVarTree false (-294912) (1015808) (32768) (32768) (-983040) (-327680) (65536) (65536) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree false (-327680) (1015808) (65536) (32768) (-983040) (-327680) (65536) (65536) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitY2 t_19 t_22
private theorem c_23 : checkTwoVarTree false (-327680) (983040) (65536) (65536) (-983040) (-327680) (65536) (65536) t_23 = true := combine_splitY2 (by decide) c_19 c_22
private def t_24 : TwoVarTree := .splitX2 t_16 t_23
private theorem c_24 : checkTwoVarTree false (-393216) (983040) (131072) (65536) (-983040) (-327680) (65536) (65536) t_24 = true := combine_splitX2 (by decide) c_16 c_23
private def t_25 : TwoVarTree := .splitY2 t_15 t_24
private theorem c_25 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (-983040) (-327680) (65536) (65536) t_25 = true := combine_splitY2 (by decide) c_15 c_24
private def t_26 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨184,-56⟩ ⟨-1,-1⟩ ⟨-1,0⟩ 2) (.leaf ⟨202,-76⟩ ⟨-1,-1⟩ ⟨-1,0⟩ 2)) (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))))
private theorem c_26 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (-851968) (-327680) (65536) (65536) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX3 t_25 t_26
private theorem c_27 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (-917504) (-327680) (131072) (65536) t_27 = true := combine_splitX3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitY3 t_14 t_27
private theorem c_28 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (-917504) (-393216) (131072) (131072) t_28 = true := combine_splitY3 (by decide) c_14 c_27

def s2_tree_51 : TwoVarTree := t_28
theorem s2_cert_51 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (-917504) (-393216) (131072) (131072) s2_tree_51 = true := c_28

end DualSmale
