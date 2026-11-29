import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_0 : checkTwoVarTree true (294912) (802816) (32768) (16384) (-589824) (589824) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨1,-128⟩ ⟨0,0⟩ 3) (.leaf ⟨0,45⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨128,0⟩ ⟨7,-128⟩ ⟨0,0⟩ 2) (.leaf ⟨64,0⟩ ⟨3,-64⟩ ⟨0,0⟩ 2))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_1 : checkTwoVarTree true (294912) (835584) (32768) (16384) (-589824) (589824) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (294912) (819200) (32768) (32768) (-589824) (589824) (65536) (65536) t_2 = true := combine_splitY2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨64,0⟩ ⟨11,-63⟩ ⟨0,0⟩ 3) (.leaf ⟨-7,89⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_3 : checkTwoVarTree true (360448) (802816) (32768) (16384) (-589824) (589824) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨15,-127⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨3,94⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨128,0⟩ ⟨19,-127⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨16,-127⟩ ⟨0,0⟩ 2)))
private theorem c_4 : checkTwoVarTree true (360448) (835584) (32768) (16384) (-589824) (589824) (65536) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-589824) (589824) (65536) (65536) t_5 = true := combine_splitY2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX2 t_2 t_5
private theorem c_6 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-589824) (589824) (65536) (65536) t_6 = true := combine_splitX2 (by decide) c_2 c_5
private def t_7 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨1,-128⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨64,0⟩ ⟨-1,-64⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨5,-128⟩ ⟨0,0⟩ 3)) (.leaf ⟨64,0⟩ ⟨1,-64⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨212,72⟩ ⟨0,-1⟩ 5) .skip) (.splitX3 (.splitX2 (.leaf ⟨3,25⟩ ⟨122,-14⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨212,16⟩ ⟨0,-1⟩ 4)) (.leaf ⟨2,13⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_7 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-589824) (589824) (65536) (65536) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨13,-127⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨11,-128⟩ ⟨0,0⟩ 2) (.leaf ⟨3,8⟩ ⟨218,24⟩ ⟨1,-1⟩ 4)) (.splitX2 (.leaf ⟨0,4⟩ ⟨212,48⟩ ⟨0,-1⟩ 2) (.leaf ⟨3,12⟩ ⟨136,-8⟩ ⟨0,0⟩ 2))))
private theorem c_8 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-589824) (589824) (65536) (65536) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY3 (.leaf ⟨4,13⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨212,48⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨212,72⟩ ⟨0,-1⟩ 2)) (.leaf ⟨4,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_9 : checkTwoVarTree true (360448) (901120) (32768) (16384) (-589824) (589824) (65536) (65536) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-589824) (589824) (65536) (65536) t_10 = true := combine_splitY2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitX2 t_7 t_10
private theorem c_11 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-589824) (589824) (65536) (65536) t_11 = true := combine_splitX2 (by decide) c_7 c_10
private def t_12 : TwoVarTree := .splitY2 t_6 t_11
private theorem c_12 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-589824) (589824) (65536) (65536) t_12 = true := combine_splitY2 (by decide) c_6 c_11
private def t_13 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨29,-125⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨32,0⟩ ⟨-1,-32⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨3,-128⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨30,-125⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨128,0⟩ ⟨26,-125⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨16,0⟩ ⟨-1,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 4)) (.leaf ⟨128,0⟩ ⟨27,-125⟩ ⟨0,0⟩ 1))))
private theorem c_13 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-589824) (589824) (65536) (65536) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨64,0⟩ ⟨20,-61⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨64,0⟩ ⟨5,-64⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 4)) (.leaf ⟨128,0⟩ ⟨40,-121⟩ ⟨0,0⟩ 1))) (.splitY3 (.leaf ⟨5,12⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨208,84⟩ ⟨0,-1⟩ 6) (.leaf ⟨0,0⟩ ⟨212,0⟩ ⟨-1,-1⟩ 6)) (.leaf ⟨5,7⟩ ⟨200,-28⟩ ⟨0,0⟩ 3))))
private theorem c_14 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-589824) (589824) (65536) (65536) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-589824) (589824) (65536) (65536) t_15 = true := combine_splitX2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨64,0⟩ ⟨12,-63⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨212,72⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨212,16⟩ ⟨-1,-1⟩ 4)) (.leaf ⟨3,5⟩ ⟨148,-16⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨3,7⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨212,72⟩ ⟨0,-1⟩ 3) (.leaf ⟨3,7⟩ ⟨64,0⟩ ⟨0,0⟩ 2))))
private theorem c_16 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-589824) (589824) (65536) (65536) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨7,14⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-1⟩ 8) (.leaf ⟨7,14⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨-1,15⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_17 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-589824) (589824) (65536) (65536) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-589824) (589824) (65536) (65536) t_18 = true := combine_splitX2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitY2 t_15 t_18
private theorem c_19 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-589824) (589824) (65536) (65536) t_19 = true := combine_splitY2 (by decide) c_15 c_18
private def t_20 : TwoVarTree := .splitX2 t_12 t_19
private theorem c_20 : checkTwoVarTree true (393216) (851968) (131072) (65536) (-589824) (589824) (65536) (65536) t_20 = true := combine_splitX2 (by decide) c_12 c_19

def s3_tree_251 : TwoVarTree := t_20
theorem s3_cert_251 : checkTwoVarTree true (393216) (851968) (131072) (65536) (-589824) (589824) (65536) (65536) s3_tree_251 = true := c_20

end DualSmale
