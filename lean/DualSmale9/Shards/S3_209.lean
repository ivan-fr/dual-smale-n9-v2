import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨4,7⟩ ⟨192,-90⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨132,70⟩ ⟨2,-4⟩ 5) (.leaf ⟨0,1⟩ ⟨204,84⟩ ⟨1,-3⟩ 3))) (.splitY3 (.leaf ⟨0,2⟩ ⟨58,-5⟩ ⟨0,-1⟩ 4) (.splitX3 (.leaf ⟨0,1⟩ ⟨162,76⟩ ⟨0,-3⟩ 3) (.leaf ⟨0,1⟩ ⟨218,80⟩ ⟨-1,-3⟩ 2)))) (.splitY2 (.leaf ⟨5,11⟩ ⟨200,-80⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨214,90⟩ ⟨1,-2⟩ 3)))
private theorem c_0 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-884736) (425984) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨144,-16⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-1⟩ 3))
private theorem c_1 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-819200) (425984) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX3 t_0 t_1
private theorem c_2 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-851968) (425984) (65536) (32768) t_2 = true := combine_splitX3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,5⟩ ⟨184,18⟩ ⟨-1,-5⟩ 4) .skip) (.leaf ⟨0,5⟩ ⟨196,16⟩ ⟨1,-5⟩ 4)) (.leaf ⟨0,4⟩ ⟨216,18⟩ ⟨-1,-5⟩ 6)) (.leaf ⟨0,1⟩ ⟨154,82⟩ ⟨1,-2⟩ 3)) (.splitX3 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,4⟩ ⟨162,6⟩ ⟨-1,-4⟩ 3))) .skip) (.leaf ⟨0,1⟩ ⟨138,74⟩ ⟨3,-4⟩ 7)))
private theorem c_3 : checkTwoVarTree true (147456) (991232) (16384) (8192) (-884736) (491520) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨134,72⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨74,-40⟩ ⟨-3,-6⟩ 4)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,5⟩ ⟨184,12⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,5⟩ ⟨196,0⟩ ⟨1,-6⟩ 4)) (.leaf ⟨0,4⟩ ⟨218,6⟩ ⟨1,-2⟩ 4)) (.leaf ⟨0,1⟩ ⟨164,78⟩ ⟨1,-2⟩ 3)))
private theorem c_4 : checkTwoVarTree true (147456) (1007616) (16384) (8192) (-884736) (491520) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (147456) (999424) (16384) (16384) (-884736) (491520) (32768) (32768) t_5 = true := combine_splitY2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,3⟩ ⟨146,16⟩ ⟨-1,-5⟩ 3) (.leaf ⟨1,8⟩ ⟨154,-22⟩ ⟨0,-1⟩ 7)) (.leaf ⟨1,4⟩ ⟨132,-42⟩ ⟨0,-1⟩ 5)) (.leaf ⟨-1,4⟩ ⟨194,8⟩ ⟨1,-2⟩ 5)) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨106,52⟩ ⟨2,-5⟩ 4) (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨116,30⟩ ⟨2,-5⟩ 3))) (.leaf ⟨0,1⟩ ⟨134,78⟩ ⟨2,-2⟩ 4)))
private theorem c_6 : checkTwoVarTree true (180224) (991232) (16384) (8192) (-884736) (491520) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY3 (.leaf ⟨1,1⟩ ⟨148,-56⟩ ⟨0,-1⟩ 3) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,8⟩ ⟨158,-4⟩ ⟨0,-1⟩ 6) (.leaf ⟨0,8⟩ ⟨160,-2⟩ ⟨0,-1⟩ 5)) (.leaf ⟨0,1⟩ ⟨132,68⟩ ⟨0,-4⟩ 3)) (.leaf ⟨1,4⟩ ⟨158,-44⟩ ⟨0,-1⟩ 3)) (.leaf ⟨1,1⟩ ⟨176,-58⟩ ⟨0,-1⟩ 2)))
private theorem c_7 : checkTwoVarTree true (180224) (1007616) (16384) (8192) (-884736) (491520) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (180224) (999424) (16384) (16384) (-884736) (491520) (32768) (32768) t_8 = true := combine_splitY2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitX2 t_5 t_8
private theorem c_9 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-884736) (491520) (32768) (32768) t_9 = true := combine_splitX2 (by decide) c_5 c_8
private def t_10 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,3⟩ ⟨32,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨218,76⟩ ⟨0,-2⟩ 2)) (.leaf ⟨0,1⟩ ⟨218,84⟩ ⟨-1,-3⟩ 5))
private theorem c_10 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-819200) (491520) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-851968) (491520) (65536) (32768) t_11 = true := combine_splitX3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitY3 t_2 t_11
private theorem c_12 : checkTwoVarTree true (163840) (999424) (32768) (16384) (-851968) (458752) (65536) (65536) t_12 = true := combine_splitY3 (by decide) c_2 c_11
private def t_13 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨166,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨154,-16⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,1⟩ ⟨218,86⟩ ⟨0,-2⟩ 3)) (.leaf ⟨-1,14⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_13 : checkTwoVarTree true (163840) (1032192) (32768) (16384) (-851968) (425984) (65536) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨166,84⟩ ⟨1,-2⟩ 5) (.leaf ⟨0,1⟩ ⟨200,6⟩ ⟨1,-4⟩ 4)) (.splitY2 (.leaf ⟨1,1⟩ ⟨172,-80⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,0⟩ ⟨218,-90⟩ ⟨0,-1⟩ 2))) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,-32⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨208,72⟩ ⟨0,-1⟩ 3)))
private theorem c_14 : checkTwoVarTree true (163840) (1032192) (32768) (16384) (-851968) (491520) (65536) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (163840) (1032192) (32768) (16384) (-851968) (458752) (65536) (65536) t_15 = true := combine_splitY3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitY2 t_12 t_15
private theorem c_16 : checkTwoVarTree true (163840) (1015808) (32768) (32768) (-851968) (458752) (65536) (65536) t_16 = true := combine_splitY2 (by decide) c_12 c_15
private def t_17 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,4⟩ ⟨198,-68⟩ ⟨0,-1⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨160,68⟩ ⟨1,-2⟩ 2) (.leaf ⟨0,1⟩ ⟨194,72⟩ ⟨0,-5⟩ 6)) (.leaf ⟨0,3⟩ ⟨218,-68⟩ ⟨0,-1⟩ 2))) (.leaf ⟨0,3⟩ ⟨216,-68⟩ ⟨0,-1⟩ 4))
private theorem c_17 : checkTwoVarTree true (212992) (999424) (16384) (16384) (-884736) (425984) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨-1,4⟩ ⟨192,-32⟩ ⟨0,-1⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨214,32⟩ ⟨-1,-7⟩ 8) (.leaf ⟨-1,25⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨154,40⟩ ⟨0,-1⟩ 2))) (.leaf ⟨-1,5⟩ ⟨218,-48⟩ ⟨0,-1⟩ 3))
private theorem c_18 : checkTwoVarTree true (245760) (999424) (16384) (16384) (-884736) (425984) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-884736) (425984) (32768) (32768) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.leaf ⟨1,14⟩ ⟨128,0⟩ ⟨0,0⟩ 4)
private theorem c_20 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-819200) (425984) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX3 t_19 t_20
private theorem c_21 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-851968) (425984) (65536) (32768) t_21 = true := combine_splitX3 (by decide) c_19 c_20
private def t_22 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨146,16⟩ ⟨0,-9⟩ 2) (.leaf ⟨-2,5⟩ ⟨194,64⟩ ⟨1,-2⟩ 2)) (.leaf ⟨4,11⟩ ⟨172,-86⟩ ⟨0,-1⟩ 4)) (.leaf ⟨0,5⟩ ⟨204,-64⟩ ⟨0,-1⟩ 4))
private theorem c_22 : checkTwoVarTree true (212992) (991232) (16384) (8192) (-884736) (475136) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,4⟩ ⟨112,-36⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,4⟩ ⟨132,-52⟩ ⟨0,-1⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨144,0⟩ ⟨-1,-9⟩ 2) .skip) (.splitY3 (.leaf ⟨0,1⟩ ⟨176,64⟩ ⟨1,-12⟩ 4) (.leaf ⟨0,1⟩ ⟨168,68⟩ ⟨1,-12⟩ 4)))) (.leaf ⟨0,1⟩ ⟨172,76⟩ ⟨1,-4⟩ 3))
private theorem c_23 : checkTwoVarTree true (212992) (991232) (16384) (8192) (-884736) (507904) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY3 t_22 t_23
private theorem c_24 : checkTwoVarTree true (212992) (991232) (16384) (8192) (-884736) (491520) (32768) (32768) t_24 = true := combine_splitY3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.leaf ⟨2,3⟩ ⟨170,-76⟩ ⟨0,-1⟩ 3)
private theorem c_25 : checkTwoVarTree true (212992) (1007616) (16384) (8192) (-884736) (491520) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (212992) (999424) (16384) (16384) (-884736) (491520) (32768) (32768) t_26 = true := combine_splitY2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,10⟩ ⟨176,-38⟩ ⟨0,-1⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨3,9⟩ ⟨160,-64⟩ ⟨0,-1⟩ 3) (.leaf ⟨-1,24⟩ ⟨148,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,4⟩ ⟨176,-34⟩ ⟨0,-1⟩ 3))) (.splitY3 (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨0,1⟩ ⟨170,76⟩ ⟨0,-4⟩ 5) (.leaf ⟨0,1⟩ ⟨218,56⟩ ⟨-2,-5⟩ 5))))
private theorem c_27 : checkTwoVarTree true (245760) (999424) (16384) (16384) (-884736) (491520) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-884736) (491520) (32768) (32768) t_28 = true := combine_splitX2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := (.splitX2 (.leaf ⟨0,1⟩ ⟨154,40⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨212,0⟩ ⟨0,-1⟩ 3))
private theorem c_29 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-819200) (491520) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX3 t_28 t_29
private theorem c_30 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-851968) (491520) (65536) (32768) t_30 = true := combine_splitX3 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitY3 t_21 t_30
private theorem c_31 : checkTwoVarTree true (229376) (999424) (32768) (16384) (-851968) (458752) (65536) (65536) t_31 = true := combine_splitY3 (by decide) c_21 c_30
private def t_32 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-3⟩ 4) (.leaf ⟨0,1⟩ ⟨212,48⟩ ⟨0,-1⟩ 3)) (.leaf ⟨-2,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,13⟩ ⟨144,0⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨1,13⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 7)))
private theorem c_32 : checkTwoVarTree true (229376) (1032192) (32768) (16384) (-851968) (458752) (65536) (65536) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (229376) (1015808) (32768) (32768) (-851968) (458752) (65536) (65536) t_33 = true := combine_splitY2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitX2 t_16 t_33
private theorem c_34 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-851968) (458752) (65536) (65536) t_34 = true := combine_splitX2 (by decide) c_16 c_33

def s3_tree_209 : TwoVarTree := t_34
theorem s3_cert_209 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-851968) (458752) (65536) (65536) s3_tree_209 = true := c_34

end DualSmale
