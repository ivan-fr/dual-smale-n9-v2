import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_0 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (589824) (-589824) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_1 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (688128) (-622592) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨106,-16⟩ ⟨0,0⟩ ⟨55,69⟩ 2) (.leaf ⟨57,-107⟩ ⟨0,0⟩ ⟨128,-10⟩ 3)) (.splitX3 (.leaf ⟨69,-120⟩ ⟨0,0⟩ ⟨112,0⟩ 2) (.leaf ⟨32,-53⟩ ⟨0,0⟩ ⟨64,-4⟩ 3)))
private theorem c_2 : checkTwoVarTree false (-983040) (32768) (65536) (32768) (753664) (-638976) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨108,-16⟩ ⟨0,0⟩ 5)) (.leaf ⟨-1,1⟩ ⟨112,20⟩ ⟨0,0⟩ 5)) (.splitX3 (.leaf ⟨54,2⟩ ⟨0,0⟩ ⟨20,35⟩ 2) (.leaf ⟨136,-8⟩ ⟨0,0⟩ ⟨77,108⟩ 3)))
private theorem c_3 : checkTwoVarTree false (-1015808) (81920) (32768) (16384) (753664) (-638976) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX3 (.leaf ⟨56,2⟩ ⟨0,0⟩ ⟨20,35⟩ 2) (.leaf ⟨44,-53⟩ ⟨0,0⟩ ⟨64,6⟩ 2)) (.splitX3 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨33,48⟩ 2))))
private theorem c_4 : checkTwoVarTree false (-1015808) (114688) (32768) (16384) (753664) (-638976) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY2 t_3 t_4
private theorem c_5 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (753664) (-638976) (32768) (16384) t_5 = true := combine_splitY2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitX3 (.leaf ⟨53,-72⟩ ⟨0,0⟩ ⟨64,4⟩ 2) (.leaf ⟨89,-105⟩ ⟨0,0⟩ ⟨128,12⟩ 3))
private theorem c_6 : checkTwoVarTree false (-950272) (98304) (32768) (32768) (753664) (-638976) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree false (-983040) (98304) (65536) (32768) (753664) (-638976) (32768) (16384) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitY2 t_2 t_7
private theorem c_8 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (753664) (-638976) (32768) (16384) t_8 = true := combine_splitY2 (by decide) c_2 c_7
private def t_9 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_9 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (753664) (-606208) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY3 t_8 t_9
private theorem c_10 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (753664) (-622592) (32768) (32768) t_10 = true := combine_splitY3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitX3 t_1 t_10
private theorem c_11 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (720896) (-622592) (65536) (32768) t_11 = true := combine_splitX3 (by decide) c_1 c_10
private def t_12 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_12 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (720896) (-557056) (65536) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY3 t_11 t_12
private theorem c_13 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (720896) (-589824) (65536) (65536) t_13 = true := combine_splitY3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_14 : checkTwoVarTree false (-851968) (65536) (65536) (65536) (720896) (-589824) (65536) (65536) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX2 t_13 t_14
private theorem c_15 : checkTwoVarTree false (-917504) (65536) (131072) (65536) (720896) (-589824) (65536) (65536) t_15 = true := combine_splitX2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨38,65⟩ 3) (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨38,65⟩ 3) (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_16 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (720896) (-589824) (65536) (65536) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 (.splitY2 (.leaf ⟨-1,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨38,65⟩ 4) (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨38,65⟩ 4) (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_17 : checkTwoVarTree false (-1015808) (180224) (32768) (16384) (720896) (-589824) (65536) (65536) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitY2 t_16 t_17
private theorem c_18 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (720896) (-589824) (65536) (65536) t_18 = true := combine_splitY2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨9,12⟩ 2) (.splitY3 (.splitX3 (.leaf ⟨104,-143⟩ ⟨0,0⟩ ⟨112,2⟩ 2) (.leaf ⟨94,-121⟩ ⟨0,0⟩ ⟨128,8⟩ 2)) (.leaf ⟨108,24⟩ ⟨0,0⟩ ⟨27,58⟩ 5))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_19 : checkTwoVarTree false (-950272) (163840) (32768) (32768) (720896) (-589824) (65536) (65536) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX2 t_18 t_19
private theorem c_20 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (720896) (-589824) (65536) (65536) t_20 = true := combine_splitX2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_21 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (720896) (-589824) (65536) (65536) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨18,25⟩ 2) (.splitY3 (.splitX3 (.leaf ⟨35,4⟩ ⟨0,0⟩ ⟨10,18⟩ 2) (.leaf ⟨56,-11⟩ ⟨0,0⟩ ⟨30,32⟩ 2)) (.leaf ⟨96,12⟩ ⟨0,0⟩ ⟨27,43⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨18,25⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_22 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (720896) (-589824) (65536) (65536) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX2 t_21 t_22
private theorem c_23 : checkTwoVarTree false (-983040) (229376) (65536) (32768) (720896) (-589824) (65536) (65536) t_23 = true := combine_splitX2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitY2 t_20 t_23
private theorem c_24 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (720896) (-589824) (65536) (65536) t_24 = true := combine_splitY2 (by decide) c_20 c_23
private def t_25 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨19,25⟩ 3) (.splitY2 (.splitX2 (.splitY3 .skip (.leaf ⟨42,2⟩ ⟨0,0⟩ ⟨14,19⟩ 5)) .skip) (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7) (.leaf ⟨108,0⟩ ⟨0,0⟩ ⟨35,38⟩ 3)) .skip))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_25 : checkTwoVarTree false (-851968) (196608) (65536) (65536) (720896) (-589824) (65536) (65536) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX2 t_24 t_25
private theorem c_26 : checkTwoVarTree false (-917504) (196608) (131072) (65536) (720896) (-589824) (65536) (65536) t_26 = true := combine_splitX2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitY2 t_15 t_26
private theorem c_27 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (720896) (-589824) (65536) (65536) t_27 = true := combine_splitY2 (by decide) c_15 c_26
private def t_28 : TwoVarTree := .splitX3 t_0 t_27
private theorem c_28 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (655360) (-589824) (131072) (65536) t_28 = true := combine_splitX3 (by decide) c_0 c_27

def s2_tree_41 : TwoVarTree := t_28
theorem s2_cert_41 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (655360) (-589824) (131072) (65536) s2_tree_41 = true := c_28

end DualSmale
