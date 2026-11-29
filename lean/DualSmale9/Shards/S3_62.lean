import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨218,22⟩ ⟨0,-1⟩ 5) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 3))) .skip)
private theorem c_0 : checkTwoVarTree true (-360448) (1015808) (32768) (32768) (-983040) (65536) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨158,-32⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨152,14⟩ ⟨0,-1⟩ 5) (.splitX3 (.leaf ⟨1,0⟩ ⟨138,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,0⟩ ⟨162,-32⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨178,-16⟩ ⟨0,-4⟩ 4))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 2))
private theorem c_1 : checkTwoVarTree true (-294912) (999424) (32768) (16384) (-983040) (32768) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨168,-16⟩ ⟨0,0⟩ 4))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 3))
private theorem c_2 : checkTwoVarTree true (-294912) (999424) (32768) (16384) (-983040) (98304) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-294912) (999424) (32768) (16384) (-983040) (65536) (65536) (65536) t_3 = true := combine_splitY3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .skip
private theorem c_4 : checkTwoVarTree true (-294912) (1032192) (32768) (16384) (-983040) (65536) (65536) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (-294912) (1015808) (32768) (32768) (-983040) (65536) (65536) (65536) t_5 = true := combine_splitY2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX2 t_0 t_5
private theorem c_6 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (-983040) (65536) (65536) (65536) t_6 = true := combine_splitX2 (by decide) c_0 c_5
private def t_7 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_7 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (-851968) (65536) (65536) (65536) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (-917504) (65536) (131072) (65536) t_8 = true := combine_splitX3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨1,1⟩ ⟨188,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨218,-90⟩ ⟨0,0⟩ 3)))) .skip)
private theorem c_9 : checkTwoVarTree true (-360448) (1015808) (32768) (32768) (-983040) (196608) (65536) (65536) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨1,0⟩ ⟨174,-16⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitY2 (.leaf ⟨1,1⟩ ⟨166,16⟩ ⟨0,0⟩ 3) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_10 : checkTwoVarTree true (-294912) (999424) (32768) (16384) (-983040) (163840) (65536) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨1,0⟩ ⟨164,-32⟩ ⟨0,0⟩ 5))) (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨212,-84⟩ ⟨0,0⟩ 3) (.leaf ⟨1,1⟩ ⟨218,8⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨210,-80⟩ ⟨0,0⟩ 5)))
private theorem c_11 : checkTwoVarTree true (-294912) (999424) (32768) (16384) (-983040) (229376) (65536) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY3 t_10 t_11
private theorem c_12 : checkTwoVarTree true (-294912) (999424) (32768) (16384) (-983040) (196608) (65536) (65536) t_12 = true := combine_splitY3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .skip
private theorem c_13 : checkTwoVarTree true (-294912) (1032192) (32768) (16384) (-983040) (196608) (65536) (65536) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (-294912) (1015808) (32768) (32768) (-983040) (196608) (65536) (65536) t_14 = true := combine_splitY2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitX2 t_9 t_14
private theorem c_15 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (-983040) (196608) (65536) (65536) t_15 = true := combine_splitX2 (by decide) c_9 c_14
private def t_16 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)
private theorem c_16 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (-851968) (196608) (65536) (65536) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX3 t_15 t_16
private theorem c_17 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (-917504) (196608) (131072) (65536) t_17 = true := combine_splitX3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitY3 t_8 t_17
private theorem c_18 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (-917504) (131072) (131072) (131072) t_18 = true := combine_splitY3 (by decide) c_8 c_17

def s3_tree_62 : TwoVarTree := t_18
theorem s3_cert_62 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (-917504) (131072) (131072) (131072) s3_tree_62 = true := c_18

end DualSmale
