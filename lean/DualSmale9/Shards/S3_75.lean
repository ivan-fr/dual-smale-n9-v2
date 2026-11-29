import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨218,-90⟩ ⟨0,0⟩ 5))) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip)) (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))) .skip)
private theorem c_0 : checkTwoVarTree true (-360448) (1015808) (32768) (32768) (-983040) (327680) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨208,-32⟩ ⟨3,-7⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-34⟩ ⟨2,-4⟩ 6) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_1 : checkTwoVarTree true (-294912) (999424) (32768) (16384) (-983040) (294912) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨190,-48⟩ ⟨4,-12⟩ 5)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) .skip) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨218,-84⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨196,-72⟩ ⟨0,0⟩ 4))))
private theorem c_2 : checkTwoVarTree true (-294912) (999424) (32768) (16384) (-983040) (360448) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-294912) (999424) (32768) (16384) (-983040) (327680) (65536) (65536) t_3 = true := combine_splitY3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .skip
private theorem c_4 : checkTwoVarTree true (-294912) (1032192) (32768) (16384) (-983040) (327680) (65536) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (-294912) (1015808) (32768) (32768) (-983040) (327680) (65536) (65536) t_5 = true := combine_splitY2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX2 t_0 t_5
private theorem c_6 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (-983040) (327680) (65536) (65536) t_6 = true := combine_splitX2 (by decide) c_0 c_5
private def t_7 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) .skip)
private theorem c_7 : checkTwoVarTree true (-360448) (1015808) (32768) (32768) (-851968) (327680) (65536) (65536) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨204,-58⟩ ⟨0,0⟩ 3) (.leaf ⟨1,1⟩ ⟨218,-50⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) .skip)
private theorem c_8 : checkTwoVarTree true (-294912) (1015808) (32768) (32768) (-851968) (327680) (65536) (65536) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (-851968) (327680) (65536) (65536) t_9 = true := combine_splitX2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitX3 t_6 t_9
private theorem c_10 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (-917504) (327680) (131072) (65536) t_10 = true := combine_splitX3 (by decide) c_6 c_9
private def t_11 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip))) .skip) (.splitX3 .skip (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨124,0⟩ ⟨15,-21⟩ 5) .skip) (.splitY2 (.leaf ⟨1,0⟩ ⟨218,-26⟩ ⟨20,-27⟩ 4) .skip)) .skip)))
private theorem c_11 : checkTwoVarTree true (-360448) (1015808) (32768) (32768) (-983040) (458752) (65536) (65536) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨218,-66⟩ ⟨5,-11⟩ 3)) (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨218,-46⟩ ⟨5,-11⟩ 4))))
private theorem c_12 : checkTwoVarTree true (-294912) (999424) (32768) (16384) (-983040) (425984) (65536) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨194,0⟩ ⟨11,-11⟩ 3)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨212,0⟩ ⟨11,-10⟩ 3)))) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨218,-12⟩ ⟨19,-25⟩ 6)) (.leaf ⟨1,0⟩ ⟨218,-64⟩ ⟨11,-21⟩ 4))))
private theorem c_13 : checkTwoVarTree true (-294912) (999424) (32768) (16384) (-983040) (491520) (65536) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY3 t_12 t_13
private theorem c_14 : checkTwoVarTree true (-294912) (999424) (32768) (16384) (-983040) (458752) (65536) (65536) t_14 = true := combine_splitY3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .skip
private theorem c_15 : checkTwoVarTree true (-294912) (1032192) (32768) (16384) (-983040) (458752) (65536) (65536) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (-294912) (1015808) (32768) (32768) (-983040) (458752) (65536) (65536) t_16 = true := combine_splitY2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitX2 t_11 t_16
private theorem c_17 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (-983040) (458752) (65536) (65536) t_17 = true := combine_splitX2 (by decide) c_11 c_16
private def t_18 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨212,-66⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨218,-40⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨88,-56⟩ ⟨1,-7⟩ 5) (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))) .skip)
private theorem c_18 : checkTwoVarTree true (-360448) (1015808) (32768) (32768) (-851968) (458752) (65536) (65536) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitY2 (.leaf ⟨1,1⟩ ⟨160,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,1⟩ ⟨218,-34⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))
private theorem c_19 : checkTwoVarTree true (-294912) (999424) (32768) (16384) (-851968) (425984) (65536) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨188,0⟩ ⟨9,-10⟩ 4) (.leaf ⟨0,0⟩ ⟨152,-72⟩ ⟨1,-14⟩ 2)) (.splitX3 (.leaf ⟨1,1⟩ ⟨208,8⟩ ⟨11,-10⟩ 5) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨4,-5⟩ 2))) (.leaf ⟨1,1⟩ ⟨200,-20⟩ ⟨0,0⟩ 5))
private theorem c_20 : checkTwoVarTree true (-311296) (999424) (16384) (16384) (-884736) (491520) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨218,-60⟩ ⟨6,-11⟩ 3) (.splitX3 (.leaf ⟨1,0⟩ ⟨218,-42⟩ ⟨10,-18⟩ 3) (.leaf ⟨1,1⟩ ⟨148,-16⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,1⟩ ⟨208,0⟩ ⟨0,0⟩ 7))
private theorem c_21 : checkTwoVarTree true (-278528) (999424) (16384) (16384) (-884736) (491520) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-294912) (999424) (32768) (16384) (-884736) (491520) (32768) (32768) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨212,40⟩ ⟨5,-3⟩ 3))
private theorem c_23 : checkTwoVarTree true (-294912) (999424) (32768) (16384) (-819200) (491520) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX3 t_22 t_23
private theorem c_24 : checkTwoVarTree true (-294912) (999424) (32768) (16384) (-851968) (491520) (65536) (32768) t_24 = true := combine_splitX3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitY3 t_19 t_24
private theorem c_25 : checkTwoVarTree true (-294912) (999424) (32768) (16384) (-851968) (458752) (65536) (65536) t_25 = true := combine_splitY3 (by decide) c_19 c_24
private def t_26 : TwoVarTree := .skip
private theorem c_26 : checkTwoVarTree true (-294912) (1032192) (32768) (16384) (-851968) (458752) (65536) (65536) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY2 t_25 t_26
private theorem c_27 : checkTwoVarTree true (-294912) (1015808) (32768) (32768) (-851968) (458752) (65536) (65536) t_27 = true := combine_splitY2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitX2 t_18 t_27
private theorem c_28 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (-851968) (458752) (65536) (65536) t_28 = true := combine_splitX2 (by decide) c_18 c_27
private def t_29 : TwoVarTree := .splitX3 t_17 t_28
private theorem c_29 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (-917504) (458752) (131072) (65536) t_29 = true := combine_splitX3 (by decide) c_17 c_28
private def t_30 : TwoVarTree := .splitY3 t_10 t_29
private theorem c_30 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (-917504) (393216) (131072) (131072) t_30 = true := combine_splitY3 (by decide) c_10 c_29

def s3_tree_75 : TwoVarTree := t_30
theorem s3_cert_75 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (-917504) (393216) (131072) (131072) s3_tree_75 = true := c_30

end DualSmale
