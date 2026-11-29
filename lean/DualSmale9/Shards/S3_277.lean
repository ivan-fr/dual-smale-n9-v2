import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨39,2⟩ ⟨0,-2⟩ 6) (.leaf ⟨0,4⟩ ⟨208,0⟩ ⟨-2,-11⟩ 5)) (.splitX2 (.leaf ⟨0,2⟩ ⟨144,-38⟩ ⟨-2,-5⟩ 3) (.leaf ⟨-2,4⟩ ⟨204,72⟩ ⟨2,-9⟩ 3))) .skip)
private theorem c_0 : checkTwoVarTree true (16384) (925696) (16384) (8192) (-491520) (819200) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨-2,6⟩ ⟨204,74⟩ ⟨4,-7⟩ 4) (.leaf ⟨0,1⟩ ⟨31,-3⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨-1,3⟩ ⟨102,32⟩ ⟨2,-5⟩ 3) (.leaf ⟨0,2⟩ ⟨55,-4⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨-2,6⟩ ⟨200,72⟩ ⟨7,-13⟩ 3) (.leaf ⟨0,2⟩ ⟨55,-2⟩ ⟨0,0⟩ 3)))))
private theorem c_1 : checkTwoVarTree true (16384) (942080) (16384) (8192) (-491520) (819200) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (16384) (933888) (16384) (16384) (-491520) (819200) (32768) (32768) t_2 = true := combine_splitY2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-7⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-7⟩ 6)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,56⟩ ⟨2,-7⟩ 3) (.leaf ⟨0,2⟩ ⟨144,0⟩ ⟨-1,-8⟩ 3))) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨218,84⟩ ⟨2,-11⟩ 4) (.leaf ⟨0,1⟩ ⟨29,-1⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨104,56⟩ ⟨3,-7⟩ 4) (.leaf ⟨0,2⟩ ⟨146,6⟩ ⟨-1,-9⟩ 3)))))
private theorem c_3 : checkTwoVarTree true (49152) (933888) (16384) (16384) (-491520) (819200) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-491520) (819200) (32768) (32768) t_4 = true := combine_splitX2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨55,-4⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨-2,10⟩ ⟨202,48⟩ ⟨7,-7⟩ 2) .skip) (.leaf ⟨-2,10⟩ ⟨200,48⟩ ⟨9,-11⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨18,-1⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨0,10⟩ ⟨176,4⟩ ⟨3,-3⟩ 3))) (.leaf ⟨0,2⟩ ⟨55,-2⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨-1,12⟩ ⟨218,-20⟩ ⟨8,-7⟩ 4) (.leaf ⟨0,2⟩ ⟨59,-2⟩ ⟨0,0⟩ 5)))
private theorem c_5 : checkTwoVarTree true (16384) (933888) (16384) (16384) (-425984) (819200) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨55,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,8⟩ ⟨134,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,10⟩ ⟨178,-2⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,8⟩ ⟨150,-8⟩ ⟨0,-3⟩ 5)) (.leaf ⟨0,2⟩ ⟨55,0⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨-1,5⟩ ⟨192,-32⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,5⟩ ⟨134,16⟩ ⟨0,0⟩ 6)))
private theorem c_6 : checkTwoVarTree true (49152) (933888) (16384) (16384) (-425984) (819200) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-425984) (819200) (32768) (32768) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitX3 t_4 t_7
private theorem c_8 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-458752) (819200) (65536) (32768) t_8 = true := combine_splitX3 (by decide) c_4 c_7
private def t_9 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨-2,4⟩ ⟨204,76⟩ ⟨1,-2⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨35,-2⟩ ⟨0,-1⟩ 6) (.leaf ⟨0,1⟩ ⟨81,0⟩ ⟨0,-4⟩ 3)) (.leaf ⟨0,1⟩ ⟨35,-3⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4)))
private theorem c_9 : checkTwoVarTree true (16384) (966656) (16384) (16384) (-491520) (819200) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨34,-1⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨107,42⟩ ⟨2,-6⟩ 3) (.leaf ⟨0,0⟩ ⟨148,16⟩ ⟨-1,-8⟩ 3)) (.leaf ⟨0,1⟩ ⟨33,-1⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨-1,3⟩ ⟨200,-14⟩ ⟨0,0⟩ 3) (.leaf ⟨-2,4⟩ ⟨184,76⟩ ⟨0,-1⟩ 4)))
private theorem c_10 : checkTwoVarTree true (49152) (966656) (16384) (16384) (-491520) (819200) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (32768) (966656) (32768) (16384) (-491520) (819200) (32768) (32768) t_11 = true := combine_splitX2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,4⟩ ⟨214,-60⟩ ⟨2,-3⟩ 3)) (.splitY2 (.leaf ⟨-1,5⟩ ⟨176,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨200,-44⟩ ⟨0,0⟩ 3)))
private theorem c_12 : checkTwoVarTree true (32768) (966656) (32768) (16384) (-425984) (819200) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX3 t_11 t_12
private theorem c_13 : checkTwoVarTree true (32768) (966656) (32768) (16384) (-458752) (819200) (65536) (32768) t_13 = true := combine_splitX3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitY2 t_8 t_13
private theorem c_14 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-458752) (819200) (65536) (32768) t_14 = true := combine_splitY2 (by decide) c_8 c_13
private def t_15 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨72,0⟩ ⟨-1,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-6⟩ 5)) (.leaf ⟨0,0⟩ ⟨76,2⟩ ⟨-1,-4⟩ 8)) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨56,2⟩ ⟨-1,-4⟩ 4)))))
private theorem c_15 : checkTwoVarTree true (81920) (925696) (16384) (8192) (-491520) (819200) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨144,52⟩ ⟨1,-7⟩ 4) (.leaf ⟨-1,4⟩ ⟨156,8⟩ ⟨0,-2⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨39,0⟩ ⟨0,-2⟩ 5)) (.splitX2 (.leaf ⟨0,2⟩ ⟨146,-2⟩ ⟨-2,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨144,4⟩ ⟨-2,-5⟩ 3))))
private theorem c_16 : checkTwoVarTree true (81920) (942080) (16384) (8192) (-491520) (819200) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (81920) (933888) (16384) (16384) (-491520) (819200) (32768) (32768) t_17 = true := combine_splitY2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,4⟩ ⟨142,16⟩ ⟨1,-6⟩ 3) (.leaf ⟨0,1⟩ ⟨166,-8⟩ ⟨-1,-9⟩ 3)) (.leaf ⟨0,0⟩ ⟨148,48⟩ ⟨1,-8⟩ 3)) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨144,-12⟩ ⟨-3,-8⟩ 4)) (.leaf ⟨0,4⟩ ⟨204,0⟩ ⟨-1,-11⟩ 4))))
private theorem c_18 : checkTwoVarTree true (114688) (925696) (16384) (8192) (-491520) (819200) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨150,36⟩ ⟨1,-7⟩ 4) (.leaf ⟨0,2⟩ ⟨200,48⟩ ⟨1,-5⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨120,0⟩ ⟨1,-7⟩ 5) (.leaf ⟨0,2⟩ ⟨81,-6⟩ ⟨0,-4⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨176,-4⟩ ⟨-3,-6⟩ 3) (.leaf ⟨0,0⟩ ⟨160,56⟩ ⟨1,-7⟩ 3))))
private theorem c_19 : checkTwoVarTree true (114688) (942080) (16384) (8192) (-491520) (819200) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (114688) (933888) (16384) (16384) (-491520) (819200) (32768) (32768) t_20 = true := combine_splitY2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitX2 t_17 t_20
private theorem c_21 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-491520) (819200) (32768) (32768) t_21 = true := combine_splitX2 (by decide) c_17 c_20
private def t_22 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨37,-5⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,5⟩ ⟨176,-42⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,8⟩ ⟨192,-8⟩ ⟨-1,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨0,6⟩ ⟨200,-2⟩ ⟨-2,-7⟩ 3)) (.splitX2 (.leaf ⟨0,1⟩ ⟨17,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,12⟩ ⟨176,-16⟩ ⟨0,0⟩ 4))))
private theorem c_22 : checkTwoVarTree true (81920) (925696) (16384) (8192) (-425984) (819200) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY3 (.leaf ⟨0,5⟩ ⟨200,-68⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,2⟩ ⟨59,-4⟩ ⟨0,-1⟩ 4) (.leaf ⟨-1,5⟩ ⟨156,-24⟩ ⟨0,0⟩ 3)))
private theorem c_23 : checkTwoVarTree true (81920) (942080) (16384) (8192) (-425984) (819200) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (81920) (933888) (16384) (16384) (-425984) (819200) (32768) (32768) t_24 = true := combine_splitY2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,3⟩ ⟨44,-8⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,8⟩ ⟨208,2⟩ ⟨1,-10⟩ 3) (.leaf ⟨0,4⟩ ⟨49,-5⟩ ⟨0,0⟩ 6)) (.leaf ⟨0,4⟩ ⟨67,-4⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨0,5⟩ ⟨176,-48⟩ ⟨0,0⟩ 2) (.leaf ⟨0,1⟩ ⟨18,-3⟩ ⟨0,0⟩ 4)))
private theorem c_25 : checkTwoVarTree true (114688) (933888) (16384) (16384) (-425984) (819200) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-425984) (819200) (32768) (32768) t_26 = true := combine_splitX2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitX3 t_21 t_26
private theorem c_27 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-458752) (819200) (65536) (32768) t_27 = true := combine_splitX3 (by decide) c_21 c_26
private def t_28 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨200,64⟩ ⟨1,-8⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨-2,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨128,-16⟩ ⟨-2,-7⟩ 3)) (.leaf ⟨0,4⟩ ⟨200,0⟩ ⟨0,-3⟩ 3))) (.splitY3 (.leaf ⟨0,1⟩ ⟨200,-56⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨33,-1⟩ ⟨0,0⟩ 4)))
private theorem c_28 : checkTwoVarTree true (81920) (966656) (16384) (16384) (-491520) (819200) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨100,17⟩ ⟨0,-2⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-7⟩ 6) (.leaf ⟨0,0⟩ ⟨74,13⟩ ⟨0,-2⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨156,24⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨74,15⟩ ⟨0,-2⟩ 3)))
private theorem c_29 : checkTwoVarTree true (114688) (966656) (16384) (16384) (-491520) (819200) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-491520) (819200) (32768) (32768) t_30 = true := combine_splitX2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,5⟩ ⟨160,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨200,-72⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨67,-3⟩ ⟨0,0⟩ 6))
private theorem c_31 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-425984) (819200) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX3 t_30 t_31
private theorem c_32 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-458752) (819200) (65536) (32768) t_32 = true := combine_splitX3 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitY2 t_27 t_32
private theorem c_33 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-458752) (819200) (65536) (32768) t_33 = true := combine_splitY2 (by decide) c_27 c_32
private def t_34 : TwoVarTree := .splitX2 t_14 t_33
private theorem c_34 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-458752) (819200) (65536) (32768) t_34 = true := combine_splitX2 (by decide) c_14 c_33
private def t_35 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX3 (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨69,0⟩ ⟨0,-4⟩ 4)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 5))) (.splitY2 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨28,0⟩ ⟨0,0⟩ 3)) (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨70,0⟩ ⟨0,-1⟩ 3)))) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨31,3⟩ ⟨0,-2⟩ 6) (.leaf ⟨0,0⟩ ⟨120,-2⟩ ⟨-1,-8⟩ 4)) (.leaf ⟨-2,4⟩ ⟨200,80⟩ ⟨0,-1⟩ 5))))) .skip)
private theorem c_35 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-491520) (884736) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .skip
private theorem c_36 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-491520) (868352) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨0,4⟩ ⟨192,0⟩ ⟨-1,-6⟩ 6) (.leaf ⟨0,1⟩ ⟨46,1⟩ ⟨0,-2⟩ 4))) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨120,4⟩ ⟨-1,-8⟩ 5) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨18,4⟩ ⟨0,-1⟩ 3))) (.leaf ⟨0,2⟩ ⟨150,-2⟩ ⟨-1,-3⟩ 4)))
private theorem c_37 : checkTwoVarTree true (81920) (966656) (16384) (16384) (-491520) (868352) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨0,2⟩ ⟨89,-2⟩ ⟨0,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨176,84⟩ ⟨2,-9⟩ 4))) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨21,1⟩ ⟨0,-1⟩ 7) (.leaf ⟨0,1⟩ ⟨86,-5⟩ ⟨0,-4⟩ 3)) (.leaf ⟨0,0⟩ ⟨140,72⟩ ⟨1,-5⟩ 3)))
private theorem c_38 : checkTwoVarTree true (114688) (966656) (16384) (16384) (-491520) (868352) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-491520) (868352) (32768) (16384) t_39 = true := combine_splitX2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitY2 t_36 t_39
private theorem c_40 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-491520) (868352) (32768) (16384) t_40 = true := combine_splitY2 (by decide) c_36 c_39
private def t_41 : TwoVarTree := .skip
private theorem c_41 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-491520) (901120) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-491520) (884736) (32768) (32768) t_42 = true := combine_splitY3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitX2 t_35 t_42
private theorem c_43 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-491520) (884736) (32768) (32768) t_43 = true := combine_splitX2 (by decide) c_35 c_42
private def t_44 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX3 .skip (.splitX2 (.leaf ⟨0,2⟩ ⟨55,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨0,2⟩ ⟨55,-2⟩ ⟨0,0⟩ 3)))) (.splitY2 .skip (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,8⟩ ⟨192,0⟩ ⟨1,-4⟩ 3))) (.splitX2 (.leaf ⟨-1,5⟩ ⟨134,8⟩ ⟨0,0⟩ 3) (.leaf ⟨0,2⟩ ⟨55,-4⟩ ⟨0,0⟩ 3)))))
private theorem c_44 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-425984) (868352) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,1⟩ ⟨34,-2⟩ ⟨0,0⟩ 5) (.leaf ⟨0,1⟩ ⟨64,-1⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,8⟩ ⟨218,-50⟩ ⟨7,-6⟩ 5)) (.splitY2 (.splitX3 (.leaf ⟨0,1⟩ ⟨33,-1⟩ ⟨0,0⟩ 8) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨66,-2⟩ ⟨0,0⟩ 3)))
private theorem c_45 : checkTwoVarTree true (32768) (966656) (32768) (16384) (-425984) (868352) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-425984) (868352) (32768) (16384) t_46 = true := combine_splitY2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨64,-1⟩ ⟨0,0⟩ 4))) (.splitY2 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,2⟩ ⟨55,-4⟩ ⟨0,0⟩ 5))) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨31,-3⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4)))))
private theorem c_47 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-425984) (901120) (32768) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY3 t_46 t_47
private theorem c_48 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-425984) (884736) (32768) (32768) t_48 = true := combine_splitY3 (by decide) c_46 c_47
private def t_49 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨-1,12⟩ ⟨180,-16⟩ ⟨0,0⟩ 5) .skip)))) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,4⟩ ⟨89,-4⟩ ⟨0,-2⟩ 3)) (.splitY2 .skip (.leaf ⟨0,4⟩ ⟨190,0⟩ ⟨-1,-8⟩ 3))) (.splitX2 (.leaf ⟨0,1⟩ ⟨33,-2⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,2⟩ ⟨37,-4⟩ ⟨0,0⟩ 3))))
private theorem c_49 : checkTwoVarTree true (81920) (933888) (16384) (16384) (-425984) (868352) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨40,-4⟩ ⟨0,0⟩ 4)) (.splitY2 .skip (.leaf ⟨0,4⟩ ⟨55,-4⟩ ⟨0,0⟩ 3)))) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,4⟩ ⟨212,-16⟩ ⟨-2,-11⟩ 3)) (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨134,-2⟩ ⟨-1,-7⟩ 3))) (.splitX2 (.leaf ⟨0,2⟩ ⟨37,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨19,-2⟩ ⟨0,0⟩ 3))))
private theorem c_50 : checkTwoVarTree true (114688) (933888) (16384) (16384) (-425984) (868352) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitX2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-425984) (868352) (32768) (16384) t_51 = true := combine_splitX2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .skip
private theorem c_52 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-425984) (901120) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY3 t_51 t_52
private theorem c_53 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-425984) (884736) (32768) (32768) t_53 = true := combine_splitY3 (by decide) c_51 c_52
private def t_54 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,4⟩ ⟨164,-32⟩ ⟨-1,-4⟩ 6) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,2⟩ ⟨57,-2⟩ ⟨0,-1⟩ 7) (.leaf ⟨0,8⟩ ⟨164,-28⟩ ⟨2,-7⟩ 8)))) (.splitY3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,4⟩ ⟨168,-16⟩ ⟨1,-5⟩ 4) (.leaf ⟨0,4⟩ ⟨160,-12⟩ ⟨0,-5⟩ 4)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4))))
private theorem c_54 : checkTwoVarTree true (81920) (966656) (16384) (16384) (-425984) (884736) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,1⟩ ⟨98,39⟩ ⟨1,-4⟩ 5) (.leaf ⟨0,2⟩ ⟨71,-6⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,8⟩ ⟨172,-32⟩ ⟨1,-7⟩ 5) (.leaf ⟨0,2⟩ ⟨55,0⟩ ⟨0,0⟩ 5)))) (.splitY3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,4⟩ ⟨160,-24⟩ ⟨-1,-5⟩ 3) (.leaf ⟨0,1⟩ ⟨77,1⟩ ⟨0,-4⟩ 3)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4))))
private theorem c_55 : checkTwoVarTree true (114688) (966656) (16384) (16384) (-425984) (884736) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitX2 t_54 t_55
private theorem c_56 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-425984) (884736) (32768) (32768) t_56 = true := combine_splitX2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .splitY2 t_53 t_56
private theorem c_57 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-425984) (884736) (32768) (32768) t_57 = true := combine_splitY2 (by decide) c_53 c_56
private def t_58 : TwoVarTree := .splitX2 t_48 t_57
private theorem c_58 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-425984) (884736) (32768) (32768) t_58 = true := combine_splitX2 (by decide) c_48 c_57
private def t_59 : TwoVarTree := .splitX3 t_43 t_58
private theorem c_59 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-458752) (884736) (65536) (32768) t_59 = true := combine_splitX3 (by decide) c_43 c_58
private def t_60 : TwoVarTree := .splitY3 t_34 t_59
private theorem c_60 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-458752) (851968) (65536) (65536) t_60 = true := combine_splitY3 (by decide) c_34 c_59
private def t_61 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨212,80⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨206,52⟩ ⟨-1,-1⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨204,24⟩ ⟨2,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨204,-48⟩ ⟨2,-1⟩ 2)))
private theorem c_61 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-458752) (819200) (65536) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨32,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨140,68⟩ ⟨1,-2⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨204,52⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨32,-2⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨184,84⟩ ⟨1,-2⟩ 3))))
private theorem c_62 : checkTwoVarTree true (16384) (999424) (16384) (16384) (-491520) (884736) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨64,2⟩ ⟨0,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨204,56⟩ ⟨0,-1⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,4⟩ ⟨200,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,4⟩ ⟨204,16⟩ ⟨1,-3⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨140,86⟩ ⟨1,-1⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨148,84⟩ ⟨1,-2⟩ 3))))
private theorem c_63 : checkTwoVarTree true (49152) (999424) (16384) (16384) (-491520) (884736) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitX2 t_62 t_63
private theorem c_64 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-491520) (884736) (32768) (32768) t_64 = true := combine_splitX2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,2⟩ ⟨212,-4⟩ ⟨0,-1⟩ 5)) (.leaf ⟨0,0⟩ ⟨204,-20⟩ ⟨0,-1⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨-2,4⟩ ⟨212,14⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5))) (.leaf ⟨0,0⟩ ⟨150,20⟩ ⟨1,-1⟩ 4)))
private theorem c_65 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-425984) (884736) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitX3 t_64 t_65
private theorem c_66 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-458752) (884736) (65536) (32768) t_66 = true := combine_splitX3 (by decide) c_64 c_65
private def t_67 : TwoVarTree := .splitY3 t_61 t_66
private theorem c_67 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-458752) (851968) (65536) (65536) t_67 = true := combine_splitY3 (by decide) c_61 c_66
private def t_68 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨68,-20⟩ ⟨1,-1⟩ 3))
private theorem c_68 : checkTwoVarTree true (32768) (1032192) (32768) (16384) (-458752) (819200) (65536) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨200,64⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6)) (.splitY2 (.leaf ⟨0,0⟩ ⟨212,60⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6))) (.splitX2 (.leaf ⟨0,0⟩ ⟨184,60⟩ ⟨2,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨204,20⟩ ⟨2,-1⟩ 3)))
private theorem c_69 : checkTwoVarTree true (32768) (1032192) (32768) (16384) (-458752) (884736) (65536) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitY3 t_68 t_69
private theorem c_70 : checkTwoVarTree true (32768) (1032192) (32768) (16384) (-458752) (851968) (65536) (65536) t_70 = true := combine_splitY3 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .splitY2 t_67 t_70
private theorem c_71 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (-458752) (851968) (65536) (65536) t_71 = true := combine_splitY2 (by decide) c_67 c_70
private def t_72 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨212,-68⟩ ⟨-1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨212,-36⟩ ⟨-1,-1⟩ 4)) (.leaf ⟨-1,1⟩ ⟨212,-60⟩ ⟨0,0⟩ 7))
private theorem c_72 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-458752) (819200) (65536) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨148,76⟩ ⟨3,-8⟩ 3) (.leaf ⟨0,0⟩ ⟨200,76⟩ ⟨0,-1⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,2⟩ ⟨150,0⟩ ⟨0,-3⟩ 3) (.leaf ⟨0,1⟩ ⟨71,2⟩ ⟨0,-2⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨200,76⟩ ⟨1,-2⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨72,2⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨204,76⟩ ⟨1,-3⟩ 3))))
private theorem c_73 : checkTwoVarTree true (81920) (999424) (16384) (16384) (-491520) (884736) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨72,7⟩ ⟨0,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨164,58⟩ ⟨0,-3⟩ 2)) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨196,-16⟩ ⟨-2,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨77,14⟩ ⟨0,-3⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨67,5⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨198,84⟩ ⟨1,-6⟩ 5)))
private theorem c_74 : checkTwoVarTree true (114688) (999424) (16384) (16384) (-491520) (884736) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX2 t_73 t_74
private theorem c_75 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-491520) (884736) (32768) (32768) t_75 = true := combine_splitX2 (by decide) c_73 c_74
private def t_76 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨212,76⟩ ⟨1,0⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨204,80⟩ ⟨0,-1⟩ 3)))
private theorem c_76 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-425984) (884736) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitX3 t_75 t_76
private theorem c_77 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-458752) (884736) (65536) (32768) t_77 = true := combine_splitX3 (by decide) c_75 c_76
private def t_78 : TwoVarTree := .splitY3 t_72 t_77
private theorem c_78 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-458752) (851968) (65536) (65536) t_78 = true := combine_splitY3 (by decide) c_72 c_77
private def t_79 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨208,8⟩ ⟨3,-2⟩ 3))
private theorem c_79 : checkTwoVarTree true (98304) (1032192) (32768) (16384) (-458752) (819200) (65536) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨208,68⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨0,0⟩ ⟨180,58⟩ ⟨0,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨204,76⟩ ⟨4,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨204,72⟩ ⟨1,0⟩ 3)))
private theorem c_80 : checkTwoVarTree true (98304) (1032192) (32768) (16384) (-458752) (884736) (65536) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitY3 t_79 t_80
private theorem c_81 : checkTwoVarTree true (98304) (1032192) (32768) (16384) (-458752) (851968) (65536) (65536) t_81 = true := combine_splitY3 (by decide) c_79 c_80
private def t_82 : TwoVarTree := .splitY2 t_78 t_81
private theorem c_82 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (-458752) (851968) (65536) (65536) t_82 = true := combine_splitY2 (by decide) c_78 c_81
private def t_83 : TwoVarTree := .splitX2 t_71 t_82
private theorem c_83 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-458752) (851968) (65536) (65536) t_83 = true := combine_splitX2 (by decide) c_71 c_82
private def t_84 : TwoVarTree := .splitY2 t_60 t_83
private theorem c_84 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-458752) (851968) (65536) (65536) t_84 = true := combine_splitY2 (by decide) c_60 c_83

def s3_tree_277 : TwoVarTree := t_84
theorem s3_cert_277 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-458752) (851968) (65536) (65536) s3_tree_277 = true := c_84

end DualSmale
