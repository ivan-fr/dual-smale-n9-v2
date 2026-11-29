import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,2⟩ ⟨138,-8⟩ ⟨1,-2⟩ 4)))) .skip)))) .skip)))) .skip)
private theorem c_0 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-983040) (458752) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-1015808) (425984) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨7,16⟩ ⟨152,-16⟩ ⟨1,0⟩ 5)))))) .skip))
private theorem c_2 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-950272) (425984) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨3,7⟩ ⟨152,-32⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨1,-1⟩ 6))) (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨2,8⟩ ⟨120,0⟩ ⟨1,-1⟩ 4)) (.splitY2 (.leaf ⟨3,6⟩ ⟨130,-18⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,2⟩ ⟨122,-4⟩ ⟨1,-1⟩ 3))) (.splitX2 (.leaf ⟨0,1⟩ ⟨144,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨164,0⟩ ⟨1,-1⟩ 3))))))
private theorem c_3 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-950272) (409600) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨-3,14⟩ ⟨168,40⟩ ⟨1,0⟩ 4))) .skip) (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨138,0⟩ ⟨1,-1⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨140,0⟩ ⟨1,-1⟩ 3) .skip) (.leaf ⟨1,5⟩ ⟨128,0⟩ ⟨1,-2⟩ 4)))))))
private theorem c_4 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-950272) (442368) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-950272) (425984) (32768) (32768) t_5 = true := combine_splitY3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨0,1⟩ ⟨102,0⟩ ⟨1,-1⟩ 6) .skip)) (.splitY2 (.splitY3 (.leaf ⟨4,10⟩ ⟨158,16⟩ ⟨1,0⟩ 2) (.leaf ⟨4,8⟩ ⟨128,-16⟩ ⟨1,-1⟩ 4)) (.leaf ⟨2,2⟩ ⟨124,-8⟩ ⟨1,-1⟩ 4))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,4⟩ ⟨120,-4⟩ ⟨1,-1⟩ 4))))))
private theorem c_6 : checkTwoVarTree true (475136) (868352) (16384) (16384) (-950272) (425984) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨5,12⟩ ⟨148,4⟩ ⟨1,0⟩ 3) (.leaf ⟨7,9⟩ ⟨164,0⟩ ⟨1,0⟩ 3))) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨2,2⟩ ⟨96,-4⟩ ⟨1,-1⟩ 5) .skip))))) (.leaf ⟨3,32⟩ ⟨218,10⟩ ⟨1,1⟩ 4))
private theorem c_7 : checkTwoVarTree true (507904) (868352) (16384) (16384) (-950272) (425984) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-950272) (425984) (32768) (32768) t_8 = true := combine_splitX2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitY3 (.leaf ⟨5,21⟩ ⟨218,36⟩ ⟨1,1⟩ 7) (.splitX3 .skip (.splitX2 (.leaf ⟨2,3⟩ ⟨118,0⟩ ⟨1,-1⟩ 5) (.leaf ⟨1,1⟩ ⟨132,0⟩ ⟨1,-1⟩ 4))))
private theorem c_9 : checkTwoVarTree true (475136) (892928) (16384) (8192) (-950272) (425984) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨126,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨140,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨1,1⟩ ⟨180,0⟩ ⟨1,-1⟩ 4)) (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨3,10⟩ ⟨134,0⟩ ⟨1,0⟩ 2) (.leaf ⟨1,2⟩ ⟨140,-8⟩ ⟨1,-2⟩ 3)) (.leaf ⟨1,7⟩ ⟨184,48⟩ ⟨1,0⟩ 2)) (.leaf ⟨1,5⟩ ⟨194,50⟩ ⟨1,0⟩ 2))))
private theorem c_10 : checkTwoVarTree true (475136) (909312) (16384) (8192) (-950272) (425984) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (475136) (901120) (16384) (16384) (-950272) (425984) (32768) (32768) t_11 = true := combine_splitY2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨2,3⟩ ⟨124,0⟩ ⟨1,-1⟩ 5) (.leaf ⟨1,1⟩ ⟨138,0⟩ ⟨1,-1⟩ 4)) (.leaf ⟨2,4⟩ ⟨168,0⟩ ⟨1,-1⟩ 5)) (.splitX3 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨148,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4))) (.leaf ⟨5,8⟩ ⟨218,16⟩ ⟨1,0⟩ 3))
private theorem c_12 : checkTwoVarTree true (507904) (901120) (16384) (16384) (-950272) (425984) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (491520) (901120) (32768) (16384) (-950272) (425984) (32768) (32768) t_13 = true := combine_splitX2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitY2 t_8 t_13
private theorem c_14 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-950272) (425984) (32768) (32768) t_14 = true := combine_splitY2 (by decide) c_8 c_13
private def t_15 : TwoVarTree := .splitX2 t_5 t_14
private theorem c_15 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-950272) (425984) (32768) (32768) t_15 = true := combine_splitX2 (by decide) c_5 c_14
private def t_16 : TwoVarTree := .splitY2 t_2 t_15
private theorem c_16 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-950272) (425984) (32768) (32768) t_16 = true := combine_splitY2 (by decide) c_2 c_15
private def t_17 : TwoVarTree := .splitX3 t_1 t_16
private theorem c_17 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-983040) (425984) (65536) (32768) t_17 = true := combine_splitX3 (by decide) c_1 c_16
private def t_18 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨136,0⟩ ⟨1,-2⟩ 3))))))) .skip) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨144,0⟩ ⟨1,-1⟩ 4))) .skip))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨3,6⟩ ⟨148,-12⟩ ⟨1,0⟩ 5) .skip) (.leaf ⟨2,7⟩ ⟨184,20⟩ ⟨1,0⟩ 4)) (.splitY2 (.leaf ⟨3,7⟩ ⟨154,14⟩ ⟨1,0⟩ 3) (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-2⟩ 3)) (.leaf ⟨1,1⟩ ⟨130,4⟩ ⟨1,-1⟩ 2))))))))
private theorem c_18 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-983040) (491520) (65536) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-983040) (458752) (65536) (65536) t_19 = true := combine_splitY3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitX2 t_0 t_19
private theorem c_20 : checkTwoVarTree true (393216) (851968) (131072) (65536) (-983040) (458752) (65536) (65536) t_20 = true := combine_splitX2 (by decide) c_0 c_19

def s3_tree_212 : TwoVarTree := t_20
theorem s3_cert_212 : checkTwoVarTree true (393216) (851968) (131072) (65536) (-983040) (458752) (65536) (65536) s3_tree_212 = true := c_20

end DualSmale
