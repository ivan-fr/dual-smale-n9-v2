import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨172,40⟩ ⟨1,-1⟩ 4))))) .skip) (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨1,7⟩ ⟨218,90⟩ ⟨3,-3⟩ 3))) .skip) (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨4,5⟩ ⟨132,-72⟩ ⟨0,-1⟩ 3))) .skip) (.splitY3 (.leaf ⟨1,2⟩ ⟨134,-64⟩ ⟨0,-1⟩ 3) .skip)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,3⟩ ⟨218,90⟩ ⟨2,-3⟩ 2)) .skip) (.leaf ⟨3,4⟩ ⟨196,-84⟩ ⟨0,-1⟩ 3))))))) .skip)))
private theorem c_0 : checkTwoVarTree true (393216) (851968) (131072) (65536) (-917504) (720896) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨212,-86⟩ ⟨-1,-2⟩ 6)) (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨132,72⟩ ⟨1,-2⟩ 3))))) .skip)) .skip) (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨0,11⟩ ⟨156,-68⟩ ⟨0,-1⟩ 6)) .skip)))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,12⟩ ⟨172,-54⟩ ⟨0,-1⟩ 5) .skip) (.leaf ⟨0,1⟩ ⟨158,44⟩ ⟨1,-4⟩ 5)) (.splitY2 (.leaf ⟨1,2⟩ ⟨140,-76⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,2⟩ ⟨206,-78⟩ ⟨0,-1⟩ 3)))) .skip))))
private theorem c_1 : checkTwoVarTree true (327680) (950272) (65536) (32768) (-917504) (720896) (131072) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨158,64⟩ ⟨1,-4⟩ 3)) .skip) (.leaf ⟨0,1⟩ ⟨154,52⟩ ⟨1,-2⟩ 3)) (.splitY2 (.leaf ⟨0,1⟩ ⟨190,74⟩ ⟨3,-4⟩ 5) (.leaf ⟨0,1⟩ ⟨198,-36⟩ ⟨0,-2⟩ 3)))) .skip) .skip) (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,3⟩ ⟨218,-84⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,4⟩ ⟨112,-20⟩ ⟨0,0⟩ 3))) .skip) .skip)))
private theorem c_2 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (-917504) (720896) (131072) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (327680) (983040) (65536) (65536) (-917504) (720896) (131072) (65536) t_3 = true := combine_splitY2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .skip
private theorem c_4 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-983040) (720896) (65536) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,2⟩ ⟨210,76⟩ ⟨2,-1⟩ 3)) .skip) (.leaf ⟨1,4⟩ ⟨148,-60⟩ ⟨0,-1⟩ 3)) (.splitY2 (.leaf ⟨3,4⟩ ⟨160,-56⟩ ⟨0,-1⟩ 5) (.leaf ⟨1,2⟩ ⟨154,-72⟩ ⟨0,-1⟩ 2)))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨154,-80⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,2⟩ ⟨34,-1⟩ ⟨0,0⟩ 6))) .skip))
private theorem c_5 : checkTwoVarTree true (425984) (950272) (32768) (32768) (-851968) (720896) (65536) (65536) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨192,56⟩ ⟨1,-7⟩ 3) (.leaf ⟨1,1⟩ ⟨218,76⟩ ⟨1,-5⟩ 2)) (.leaf ⟨1,1⟩ ⟨218,56⟩ ⟨0,-3⟩ 3))) .skip) .skip)
private theorem c_6 : checkTwoVarTree true (491520) (950272) (32768) (32768) (-851968) (720896) (65536) (65536) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-851968) (720896) (65536) (65536) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitX3 t_4 t_7
private theorem c_8 : checkTwoVarTree true (458752) (950272) (65536) (32768) (-917504) (720896) (131072) (65536) t_8 = true := combine_splitX3 (by decide) c_4 c_7
private def t_9 : TwoVarTree := .skip
private theorem c_9 : checkTwoVarTree true (458752) (1015808) (65536) (32768) (-917504) (720896) (131072) (65536) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (458752) (983040) (65536) (65536) (-917504) (720896) (131072) (65536) t_10 = true := combine_splitY2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitX2 t_3 t_10
private theorem c_11 : checkTwoVarTree true (393216) (983040) (131072) (65536) (-917504) (720896) (131072) (65536) t_11 = true := combine_splitX2 (by decide) c_3 c_10
private def t_12 : TwoVarTree := .splitY2 t_0 t_11
private theorem c_12 : checkTwoVarTree true (393216) (917504) (131072) (131072) (-917504) (720896) (131072) (65536) t_12 = true := combine_splitY2 (by decide) c_0 c_11

def s3_tree_241 : TwoVarTree := t_12
theorem s3_cert_241 : checkTwoVarTree true (393216) (917504) (131072) (131072) (-917504) (720896) (131072) (65536) s3_tree_241 = true := c_12

end DualSmale
