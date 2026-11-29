import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,31⟩ ⟨188,16⟩ ⟨0,1⟩ 6) (.leaf ⟨0,1⟩ ⟨144,16⟩ ⟨1,0⟩ 8)) (.leaf ⟨0,2⟩ ⟨162,32⟩ ⟨1,0⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨178,32⟩ ⟨1,0⟩ 3))) (.splitX2 (.leaf ⟨0,27⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨3,27⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_0 : checkTwoVarTree true (294912) (999424) (32768) (16384) (-983040) (32768) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨160,16⟩ ⟨1,0⟩ 6) (.leaf ⟨-4,8⟩ ⟨204,52⟩ ⟨1,0⟩ 3)) (.splitY2 (.leaf ⟨0,4⟩ ⟨176,32⟩ ⟨1,0⟩ 6) (.leaf ⟨0,0⟩ ⟨180,56⟩ ⟨1,0⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨194,32⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨212,40⟩ ⟨1,-1⟩ 4)))
private theorem c_1 : checkTwoVarTree true (294912) (999424) (32768) (16384) (-983040) (98304) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY3 t_0 t_1
private theorem c_2 : checkTwoVarTree true (294912) (999424) (32768) (16384) (-983040) (65536) (65536) (65536) t_2 = true := combine_splitY3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := .skip
private theorem c_3 : checkTwoVarTree true (294912) (1032192) (32768) (16384) (-983040) (65536) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (294912) (1015808) (32768) (32768) (-983040) (65536) (65536) (65536) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨1,14⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨198,56⟩ ⟨1,0⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3)))) .skip)
private theorem c_5 : checkTwoVarTree true (360448) (1015808) (32768) (32768) (-983040) (65536) (65536) (65536) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-983040) (65536) (65536) (65536) t_6 = true := combine_splitX2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip))
private theorem c_7 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-851968) (65536) (65536) (65536) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-917504) (65536) (131072) (65536) t_8 = true := combine_splitX3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨164,-60⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,0⟩ ⟨206,40⟩ ⟨1,0⟩ 3)) (.splitX3 (.leaf ⟨0,2⟩ ⟨144,-16⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨158,0⟩ ⟨1,-1⟩ 3))) (.leaf ⟨0,1⟩ ⟨158,0⟩ ⟨1,-1⟩ 5)) (.splitY2 (.leaf ⟨0,1⟩ ⟨184,32⟩ ⟨1,0⟩ 3) (.leaf ⟨0,4⟩ ⟨196,0⟩ ⟨1,-1⟩ 4)))
private theorem c_9 : checkTwoVarTree true (294912) (999424) (32768) (16384) (-1015808) (163840) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨210,52⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨208,64⟩ ⟨1,-1⟩ 4))
private theorem c_10 : checkTwoVarTree true (294912) (999424) (32768) (16384) (-950272) (163840) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (294912) (999424) (32768) (16384) (-983040) (163840) (65536) (32768) t_11 = true := combine_splitX3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨168,-22⟩ ⟨1,-1⟩ 5) (.splitY3 (.leaf ⟨-1,5⟩ ⟨192,-8⟩ ⟨1,-2⟩ 5) (.leaf ⟨0,1⟩ ⟨188,0⟩ ⟨1,-2⟩ 4))) (.splitY2 (.leaf ⟨0,1⟩ ⟨162,0⟩ ⟨1,-1⟩ 7) (.leaf ⟨0,1⟩ ⟨168,32⟩ ⟨1,-1⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨202,76⟩ ⟨1,-1⟩ 5)))
private theorem c_12 : checkTwoVarTree true (294912) (999424) (32768) (16384) (-983040) (229376) (65536) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY3 t_11 t_12
private theorem c_13 : checkTwoVarTree true (294912) (999424) (32768) (16384) (-983040) (196608) (65536) (65536) t_13 = true := combine_splitY3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .skip
private theorem c_14 : checkTwoVarTree true (294912) (1032192) (32768) (16384) (-983040) (196608) (65536) (65536) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (294912) (1015808) (32768) (32768) (-983040) (196608) (65536) (65536) t_15 = true := combine_splitY2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,4⟩ ⟨190,68⟩ ⟨1,0⟩ 3) .skip) (.splitY2 (.leaf ⟨0,0⟩ ⟨168,-16⟩ ⟨1,-1⟩ 4) .skip)) (.splitX2 (.leaf ⟨0,0⟩ ⟨218,64⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨218,68⟩ ⟨1,-1⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 6) (.leaf ⟨1,1⟩ ⟨218,26⟩ ⟨1,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨218,82⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨214,86⟩ ⟨1,-1⟩ 3)))) .skip)
private theorem c_16 : checkTwoVarTree true (360448) (1015808) (32768) (32768) (-983040) (196608) (65536) (65536) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-983040) (196608) (65536) (65536) t_17 = true := combine_splitX2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,14⟩ ⟨128,0⟩ ⟨0,0⟩ 6) .skip) (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) .skip))
private theorem c_18 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-851968) (196608) (65536) (65536) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-917504) (196608) (131072) (65536) t_19 = true := combine_splitX3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitY3 t_8 t_19
private theorem c_20 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-917504) (131072) (131072) (131072) t_20 = true := combine_splitY3 (by decide) c_8 c_19

def s3_tree_196 : TwoVarTree := t_20
theorem s3_cert_196 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-917504) (131072) (131072) (131072) s3_tree_196 = true := c_20

end DualSmale
