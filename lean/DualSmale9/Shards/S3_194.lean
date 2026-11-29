import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))))
private theorem c_0 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-851968) (196608) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨48,0⟩ ⟨-1,-42⟩ ⟨0,0⟩ 3) (.leaf ⟨-3,118⟩ ⟨132,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_1 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-851968) (196608) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 6) (.leaf ⟨37,94⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨13,101⟩ ⟨136,-18⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨49,118⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨36,91⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨7,74⟩ ⟨110,-10⟩ ⟨0,0⟩ 4)) (.leaf ⟨5,37⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))
private theorem c_2 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-851968) (196608) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-851968) (196608) (65536) (65536) t_3 = true := combine_splitY2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨64,0⟩ ⟨1,-64⟩ ⟨0,0⟩ 4) (.leaf ⟨124,0⟩ ⟨9,-156⟩ ⟨0,0⟩ 5)) (.leaf ⟨128,0⟩ ⟨7,-128⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨128,0⟩ ⟨3,-128⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨9,67⟩ ⟨116,-14⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,70⟩ ⟨138,8⟩ ⟨0,0⟩ 3)) (.leaf ⟨4,23⟩ ⟨64,0⟩ ⟨0,0⟩ 3))))
private theorem c_4 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-851968) (196608) (65536) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-851968) (196608) (65536) (65536) t_5 = true := combine_splitX2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitY2 t_0 t_5
private theorem c_6 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-851968) (196608) (65536) (65536) t_6 = true := combine_splitY2 (by decide) c_0 c_5
private def t_7 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨112,2⟩ ⟨12,-99⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,120⟩ ⟨128,16⟩ ⟨0,0⟩ 3)) (.leaf ⟨14,111⟩ ⟨128,8⟩ ⟨0,0⟩ 5)) (.leaf ⟨128,0⟩ ⟨21,-126⟩ ⟨0,0⟩ 2))))
private theorem c_7 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-851968) (196608) (65536) (65536) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨5,142⟩ ⟨128,30⟩ ⟨0,0⟩ 5) (.leaf ⟨29,109⟩ ⟨128,4⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨35,-123⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨32,0⟩ ⟨8,-31⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨128,0⟩ ⟨33,-124⟩ ⟨0,0⟩ 6) (.leaf ⟨23,73⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))
private theorem c_8 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-851968) (196608) (65536) (65536) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-851968) (196608) (65536) (65536) t_9 = true := combine_splitX2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨18,-127⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨96,2⟩ ⟨23,-143⟩ ⟨0,0⟩ 4) (.leaf ⟨96,4⟩ ⟨21,-170⟩ ⟨0,0⟩ 3)) (.leaf ⟨18,75⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨128,0⟩ ⟨15,-127⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨128,0⟩ ⟨16,-127⟩ ⟨0,0⟩ 3) (.leaf ⟨9,27⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))
private theorem c_10 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-851968) (196608) (65536) (65536) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨19,73⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨64,0⟩ ⟨15,-62⟩ ⟨0,0⟩ 2) (.leaf ⟨5,13⟩ ⟨64,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨9,26⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨9,26⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))))
private theorem c_11 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-851968) (196608) (65536) (65536) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-851968) (196608) (65536) (65536) t_12 = true := combine_splitX2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitY2 t_9 t_12
private theorem c_13 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-851968) (196608) (65536) (65536) t_13 = true := combine_splitY2 (by decide) c_9 c_12
private def t_14 : TwoVarTree := .splitX2 t_6 t_13
private theorem c_14 : checkTwoVarTree true (393216) (851968) (131072) (65536) (-851968) (196608) (65536) (65536) t_14 = true := combine_splitX2 (by decide) c_6 c_13

def s3_tree_194 : TwoVarTree := t_14
theorem s3_cert_194 : checkTwoVarTree true (393216) (851968) (131072) (65536) (-851968) (196608) (65536) (65536) s3_tree_194 = true := c_14

end DualSmale
