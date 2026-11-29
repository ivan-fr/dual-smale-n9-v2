import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨5,20⟩ ⟨56,0⟩ ⟨0,0⟩ 5)) (.splitX3 .skip (.leaf ⟨9,17⟩ ⟨166,20⟩ ⟨1,0⟩ 6))) (.leaf ⟨7,12⟩ ⟨188,16⟩ ⟨1,0⟩ 4)) (.leaf ⟨7,11⟩ ⟨62,-2⟩ ⟨0,0⟩ 5)) (.splitX2 (.splitY2 (.leaf ⟨11,23⟩ ⟨82,-2⟩ ⟨0,0⟩ 4) (.leaf ⟨8,20⟩ ⟨212,64⟩ ⟨1,0⟩ 3)) (.leaf ⟨14,23⟩ ⟨120,-16⟩ ⟨0,0⟩ 3)))
private theorem c_0 : checkTwoVarTree true (688128) (802816) (32768) (16384) (-983040) (294912) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨12,13⟩ ⟨196,0⟩ ⟨1,0⟩ 6) (.leaf ⟨7,12⟩ ⟨212,32⟩ ⟨1,0⟩ 3)) (.leaf ⟨3,6⟩ ⟨214,70⟩ ⟨1,0⟩ 6)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨9,19⟩ ⟨200,40⟩ ⟨1,0⟩ 7) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨7,14⟩ ⟨218,58⟩ ⟨1,0⟩ 3)) (.leaf ⟨7,17⟩ ⟨218,82⟩ ⟨1,0⟩ 4)))
private theorem c_1 : checkTwoVarTree true (688128) (802816) (32768) (16384) (-983040) (360448) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY3 t_0 t_1
private theorem c_2 : checkTwoVarTree true (688128) (802816) (32768) (16384) (-983040) (327680) (65536) (65536) t_2 = true := combine_splitY3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := .skip
private theorem c_3 : checkTwoVarTree true (688128) (835584) (32768) (16384) (-983040) (327680) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (688128) (819200) (32768) (32768) (-983040) (327680) (65536) (65536) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .skip
private theorem c_5 : checkTwoVarTree true (753664) (819200) (32768) (32768) (-983040) (327680) (65536) (65536) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (720896) (819200) (65536) (32768) (-983040) (327680) (65536) (65536) t_6 = true := combine_splitX2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨7,12⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨7,12⟩ ⟨84,0⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 1)))) .skip) .skip)
private theorem c_7 : checkTwoVarTree true (720896) (819200) (65536) (32768) (-851968) (327680) (65536) (65536) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (720896) (819200) (65536) (32768) (-917504) (327680) (131072) (65536) t_8 = true := combine_splitX3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨6,17⟩ ⟨216,56⟩ ⟨1,0⟩ 5) (.leaf ⟨11,22⟩ ⟨116,-2⟩ ⟨0,0⟩ 4)) (.leaf ⟨7,11⟩ ⟨80,-2⟩ ⟨0,0⟩ 4))) (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨12,15⟩ ⟨218,-12⟩ ⟨1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨188,0⟩ ⟨1,-1⟩ 8)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 7)))) .skip) .skip)
private theorem c_9 : checkTwoVarTree true (720896) (819200) (65536) (32768) (-983040) (458752) (65536) (65536) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨12,23⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨7,11⟩ ⟨94,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨2,3⟩ ⟨32,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨10,19⟩ ⟨218,26⟩ ⟨1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨7,11⟩ ⟨96,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨7,12⟩ ⟨128,-12⟩ ⟨0,0⟩ 5))) .skip) .skip)
private theorem c_10 : checkTwoVarTree true (720896) (819200) (65536) (32768) (-851968) (458752) (65536) (65536) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (720896) (819200) (65536) (32768) (-917504) (458752) (131072) (65536) t_11 = true := combine_splitX3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitY3 t_8 t_11
private theorem c_12 : checkTwoVarTree true (720896) (819200) (65536) (32768) (-917504) (393216) (131072) (131072) t_12 = true := combine_splitY3 (by decide) c_8 c_11
private def t_13 : TwoVarTree := .skip
private theorem c_13 : checkTwoVarTree true (720896) (884736) (65536) (32768) (-917504) (393216) (131072) (131072) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (720896) (851968) (65536) (65536) (-917504) (393216) (131072) (131072) t_14 = true := combine_splitY2 (by decide) c_12 c_13

def s3_tree_234 : TwoVarTree := t_14
theorem s3_cert_234 : checkTwoVarTree true (720896) (851968) (65536) (65536) (-917504) (393216) (131072) (131072) s3_tree_234 = true := c_14

end DualSmale
