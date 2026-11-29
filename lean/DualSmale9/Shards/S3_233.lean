import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨6,45⟩ ⟨192,22⟩ ⟨0,1⟩ 3) (.leaf ⟨0,2⟩ ⟨138,0⟩ ⟨1,0⟩ 5))) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨1,0⟩ 4)))) (.splitY3 (.leaf ⟨3,33⟩ ⟨214,64⟩ ⟨0,1⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4))) (.splitY2 (.leaf ⟨12,39⟩ ⟨218,12⟩ ⟨0,1⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)))
private theorem c_0 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-1015808) (294912) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3) (.leaf ⟨4,9⟩ ⟨218,58⟩ ⟨1,0⟩ 3)))
private theorem c_1 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-950272) (294912) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX3 t_0 t_1
private theorem c_2 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-983040) (294912) (65536) (32768) t_2 = true := combine_splitX3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 6)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 7))
private theorem c_3 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-1015808) (360448) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 5) (.leaf ⟨3,10⟩ ⟨202,58⟩ ⟨1,0⟩ 3)) (.splitX3 (.leaf ⟨7,29⟩ ⟨218,38⟩ ⟨1,1⟩ 2) (.leaf ⟨5,12⟩ ⟨206,34⟩ ⟨1,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.leaf ⟨2,7⟩ ⟨212,84⟩ ⟨1,0⟩ 5)))
private theorem c_4 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-950272) (360448) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-983040) (360448) (65536) (32768) t_5 = true := combine_splitX3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitY3 t_2 t_5
private theorem c_6 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-983040) (327680) (65536) (65536) t_6 = true := combine_splitY3 (by decide) c_2 c_5
private def t_7 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 2)) (.splitX2 (.splitY2 (.leaf ⟨1,6⟩ ⟨208,72⟩ ⟨1,0⟩ 3) (.leaf ⟨8,25⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,13⟩ ⟨70,0⟩ ⟨0,0⟩ 4)))
private theorem c_7 : checkTwoVarTree true (557056) (901120) (32768) (16384) (-983040) (294912) (65536) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨188,32⟩ ⟨1,0⟩ 4) (.leaf ⟨4,12⟩ ⟨69,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,2⟩ ⟨218,74⟩ ⟨1,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨3,8⟩ ⟨204,68⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4)) (.leaf ⟨1,4⟩ ⟨218,90⟩ ⟨1,0⟩ 3)))
private theorem c_8 : checkTwoVarTree true (557056) (901120) (32768) (16384) (-983040) (360448) (65536) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY3 t_7 t_8
private theorem c_9 : checkTwoVarTree true (557056) (901120) (32768) (16384) (-983040) (327680) (65536) (65536) t_9 = true := combine_splitY3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitY2 t_6 t_9
private theorem c_10 : checkTwoVarTree true (557056) (884736) (32768) (32768) (-983040) (327680) (65536) (65536) t_10 = true := combine_splitY2 (by decide) c_6 c_9
private def t_11 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3) .skip) (.splitX2 (.leaf ⟨9,24⟩ ⟨108,-8⟩ ⟨0,0⟩ 6) .skip)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 2) .skip) (.splitX2 (.splitY2 (.leaf ⟨4,8⟩ ⟨218,58⟩ ⟨1,0⟩ 3) .skip) .skip))) .skip)
private theorem c_11 : checkTwoVarTree true (622592) (884736) (32768) (32768) (-983040) (327680) (65536) (65536) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-983040) (327680) (65536) (65536) t_12 = true := combine_splitX2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨5,12⟩ ⟨52,0⟩ ⟨0,0⟩ 2) (.leaf ⟨3,14⟩ ⟨74,10⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨5,25⟩ ⟨100,12⟩ ⟨0,0⟩ 6) (.leaf ⟨8,25⟩ ⟨128,-14⟩ ⟨0,0⟩ 3)) (.leaf ⟨5,13⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_13 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-851968) (327680) (65536) (65536) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY3 (.leaf ⟨5,13⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨218,90⟩ ⟨1,-1⟩ 3) (.leaf ⟨5,13⟩ ⟨126,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))
private theorem c_14 : checkTwoVarTree true (557056) (901120) (32768) (16384) (-851968) (327680) (65536) (65536) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (557056) (884736) (32768) (32768) (-851968) (327680) (65536) (65536) t_15 = true := combine_splitY2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨7,12⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨5,13⟩ ⟨120,4⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) .skip)
private theorem c_16 : checkTwoVarTree true (622592) (884736) (32768) (32768) (-851968) (327680) (65536) (65536) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-851968) (327680) (65536) (65536) t_17 = true := combine_splitX2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitX3 t_12 t_17
private theorem c_18 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-917504) (327680) (131072) (65536) t_18 = true := combine_splitX3 (by decide) c_12 c_17
private def t_19 : TwoVarTree := .skip
private theorem c_19 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-1015808) (425984) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY2 (.leaf ⟨7,22⟩ ⟨218,54⟩ ⟨1,1⟩ 4) (.splitY3 (.splitX3 (.leaf ⟨0,8⟩ ⟨176,48⟩ ⟨1,0⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨130,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,3⟩ ⟨204,72⟩ ⟨1,0⟩ 2))) (.leaf ⟨3,9⟩ ⟨186,48⟩ ⟨1,0⟩ 4)))
private theorem c_20 : checkTwoVarTree true (540672) (868352) (16384) (16384) (-950272) (425984) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨182,48⟩ ⟨1,0⟩ 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨130,0⟩ ⟨1,-1⟩ 5) (.leaf ⟨4,9⟩ ⟨218,50⟩ ⟨1,0⟩ 2))) (.leaf ⟨3,8⟩ ⟨218,34⟩ ⟨1,0⟩ 4)) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 6) (.leaf ⟨0,0⟩ ⟨192,0⟩ ⟨1,-1⟩ 4)))
private theorem c_21 : checkTwoVarTree true (573440) (868352) (16384) (16384) (-950272) (425984) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-950272) (425984) (32768) (32768) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitX3 t_19 t_22
private theorem c_23 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-983040) (425984) (65536) (32768) t_23 = true := combine_splitX3 (by decide) c_19 c_22
private def t_24 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨4,5⟩ ⟨128,0⟩ ⟨1,-1⟩ 4))) .skip) (.leaf ⟨3,7⟩ ⟨184,48⟩ ⟨1,0⟩ 4)) (.leaf ⟨5,7⟩ ⟨218,-2⟩ ⟨1,0⟩ 5)))
private theorem c_24 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-983040) (491520) (65536) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY3 t_23 t_24
private theorem c_25 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-983040) (458752) (65536) (65536) t_25 = true := combine_splitY3 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨1,6⟩ ⟨216,76⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨194,32⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3))) (.splitX3 .skip (.splitX2 (.leaf ⟨4,6⟩ ⟨218,24⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 2))))
private theorem c_26 : checkTwoVarTree true (557056) (901120) (32768) (16384) (-983040) (458752) (65536) (65536) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY2 t_25 t_26
private theorem c_27 : checkTwoVarTree true (557056) (884736) (32768) (32768) (-983040) (458752) (65536) (65536) t_27 = true := combine_splitY2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨10,23⟩ ⟨122,-12⟩ ⟨0,0⟩ 5) .skip) .skip)) (.splitX3 .skip (.splitX2 (.leaf ⟨4,10⟩ ⟨218,50⟩ ⟨1,0⟩ 3) .skip))) .skip)
private theorem c_28 : checkTwoVarTree true (622592) (884736) (32768) (32768) (-983040) (458752) (65536) (65536) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-983040) (458752) (65536) (65536) t_29 = true := combine_splitX2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4)) (.leaf ⟨0,2⟩ ⟨218,90⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3)) (.splitX2 (.leaf ⟨4,12⟩ ⟨164,0⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 4)))
private theorem c_30 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-851968) (425984) (65536) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨212,48⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨2,3⟩ ⟨146,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨2,3⟩ ⟨168,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨2,4⟩ ⟨188,36⟩ ⟨1,-1⟩ 4))) (.leaf ⟨0,9⟩ ⟨210,78⟩ ⟨1,0⟩ 4)) (.leaf ⟨3,7⟩ ⟨218,34⟩ ⟨1,0⟩ 4))
private theorem c_31 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-884736) (491520) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨218,90⟩ ⟨1,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨0,-1⟩ 6))
private theorem c_32 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-819200) (491520) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX3 t_31 t_32
private theorem c_33 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-851968) (491520) (65536) (32768) t_33 = true := combine_splitX3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitY3 t_30 t_33
private theorem c_34 : checkTwoVarTree true (557056) (868352) (32768) (16384) (-851968) (458752) (65536) (65536) t_34 = true := combine_splitY3 (by decide) c_30 c_33
private def t_35 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨212,90⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨218,58⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨216,90⟩ ⟨1,-1⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨212,16⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨212,52⟩ ⟨0,-1⟩ 2))))
private theorem c_35 : checkTwoVarTree true (557056) (901120) (32768) (16384) (-851968) (458752) (65536) (65536) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitY2 t_34 t_35
private theorem c_36 : checkTwoVarTree true (557056) (884736) (32768) (32768) (-851968) (458752) (65536) (65536) t_36 = true := combine_splitY2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 5)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3) .skip) (.leaf ⟨1,3⟩ ⟨64,1⟩ ⟨0,0⟩ 4))) .skip)
private theorem c_37 : checkTwoVarTree true (622592) (884736) (32768) (32768) (-851968) (458752) (65536) (65536) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-851968) (458752) (65536) (65536) t_38 = true := combine_splitX2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitX3 t_29 t_38
private theorem c_39 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-917504) (458752) (131072) (65536) t_39 = true := combine_splitX3 (by decide) c_29 c_38
private def t_40 : TwoVarTree := .splitY3 t_18 t_39
private theorem c_40 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-917504) (393216) (131072) (131072) t_40 = true := combine_splitY3 (by decide) c_18 c_39

def s3_tree_233 : TwoVarTree := t_40
theorem s3_cert_233 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-917504) (393216) (131072) (131072) s3_tree_233 = true := c_40

end DualSmale
