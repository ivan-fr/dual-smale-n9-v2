import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 .skip (.splitX3 (.splitY3 .skip (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨180,-16⟩ 6) (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨174,-16⟩ 4))) .skip))) (.splitY3 .skip (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 .skip (.leaf ⟨51,-118⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) .skip) .skip))))) .skip)) .skip)
private theorem c_0 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (196608) (-1015808) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,14⟩ 2)) .skip) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨3,26⟩ 3) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨2,11⟩ 4)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,14⟩ 2)) (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,14⟩ 2))))
private theorem c_1 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (163840) (-950272) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.splitX3 (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨18,73⟩ 2)) .skip) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY3 (.splitX3 (.splitY2 (.splitY3 .skip (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨9,37⟩ 2)) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨8,35⟩ 5)) (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨27,100⟩ 4) .skip)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨21,70⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_2 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (229376) (-950272) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX3 t_1 t_2
private theorem c_3 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (196608) (-950272) (65536) (32768) t_3 = true := combine_splitX3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitY3 t_0 t_3
private theorem c_4 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (196608) (-983040) (65536) (65536) t_4 = true := combine_splitY3 (by decide) c_0 c_3

def s2_tree_13 : TwoVarTree := t_4
theorem s2_cert_13 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (196608) (-983040) (65536) (65536) s2_tree_13 = true := c_4

end DualSmale
