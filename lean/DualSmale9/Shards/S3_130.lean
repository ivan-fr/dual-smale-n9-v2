import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (393216) (589824) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6))))
private theorem c_1 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (327680) (720896) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨-3,14⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨-3,14⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitY2 (.leaf ⟨128,0⟩ ⟨-9,-10⟩ ⟨0,0⟩ 2) (.leaf ⟨-8,27⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))) .skip)
private theorem c_2 : checkTwoVarTree true (-491520) (950272) (32768) (32768) (327680) (720896) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY3 .skip (.splitX3 (.leaf ⟨-9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨-9,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨128,0⟩ ⟨-18,-127⟩ ⟨0,0⟩ 2) (.leaf ⟨-8,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))))
private theorem c_3 : checkTwoVarTree true (-425984) (950272) (32768) (32768) (327680) (720896) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (327680) (720896) (65536) (65536) t_4 = true := combine_splitX2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .skip
private theorem c_5 : checkTwoVarTree true (-458752) (1015808) (65536) (32768) (327680) (720896) (65536) (65536) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (327680) (720896) (65536) (65536) t_6 = true := combine_splitY2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨-8,-11⟩ ⟨0,0⟩ 3) (.splitY3 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨-17,-23⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨-9,79⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨-33,-124⟩ ⟨0,0⟩ 3))))) (.splitY2 (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) (.splitY3 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨128,0⟩ ⟨-28,-125⟩ ⟨0,0⟩ 3) (.leaf ⟨-9,55⟩ ⟨64,0⟩ ⟨0,0⟩ 5))))))
private theorem c_7 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (327680) (720896) (65536) (65536) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨-14,27⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨-8,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-14,25⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))) .skip) (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨-11,24⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨-25,-126⟩ ⟨0,0⟩ 2))) .skip))
private theorem c_8 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (327680) (720896) (65536) (65536) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (327680) (720896) (65536) (65536) t_9 = true := combine_splitY2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitX2 t_6 t_9
private theorem c_10 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (327680) (720896) (65536) (65536) t_10 = true := combine_splitX2 (by decide) c_6 c_9
private def t_11 : TwoVarTree := .splitY2 t_1 t_10
private theorem c_11 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (327680) (720896) (65536) (65536) t_11 = true := combine_splitY2 (by decide) c_1 c_10
private def t_12 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 8) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))))
private theorem c_12 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (458752) (688128) (65536) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨64,0⟩ ⟨-5,-5⟩ ⟨0,0⟩ 3) (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨128,0⟩ ⟨-9,-25⟩ ⟨0,0⟩ 2))) .skip)
private theorem c_13 : checkTwoVarTree true (-491520) (950272) (32768) (32768) (458752) (688128) (65536) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨-9,-11⟩ ⟨0,0⟩ 1) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨-8,-11⟩ ⟨0,0⟩ 1) (.leaf ⟨128,0⟩ ⟨-13,-44⟩ ⟨0,0⟩ 2)) .skip) (.splitY3 (.leaf ⟨-16,127⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨128,0⟩ ⟨-33,-124⟩ ⟨0,0⟩ 5) (.splitY2 (.leaf ⟨8,21⟩ ⟨8,-17⟩ ⟨8,0⟩ 2) (.leaf ⟨64,0⟩ ⟨-15,-62⟩ ⟨0,0⟩ 2)))))))
private theorem c_14 : checkTwoVarTree true (-425984) (950272) (32768) (32768) (458752) (688128) (65536) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (458752) (688128) (65536) (32768) t_15 = true := combine_splitX2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .skip
private theorem c_16 : checkTwoVarTree true (-458752) (1015808) (65536) (32768) (458752) (688128) (65536) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (458752) (688128) (65536) (32768) t_17 = true := combine_splitY2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨128,0⟩ ⟨-9,-10⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨112,14⟩ ⟨-38,-47⟩ ⟨38,-83⟩ 2) (.leaf ⟨104,4⟩ ⟨-35,-37⟩ ⟨35,-96⟩ 3)))) (.splitX2 (.leaf ⟨32,0⟩ ⟨-4,-19⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨-13,-77⟩ ⟨0,0⟩ 4))))
private theorem c_18 : checkTwoVarTree true (-360448) (950272) (32768) (32768) (458752) (688128) (65536) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY2 (.leaf ⟨64,0⟩ ⟨-8,-11⟩ ⟨0,0⟩ 4) (.splitX2 (.splitY3 (.leaf ⟨128,0⟩ ⟨-17,-22⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨128,0⟩ ⟨-12,-81⟩ ⟨0,0⟩ 2) (.leaf ⟨17,35⟩ ⟨9,-29⟩ ⟨38,0⟩ 3))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨-33,124⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨17,35⟩ ⟨11,-26⟩ ⟨38,0⟩ 3))))))
private theorem c_19 : checkTwoVarTree true (-294912) (950272) (32768) (32768) (458752) (688128) (65536) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (458752) (688128) (65536) (32768) t_20 = true := combine_splitX2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨128,0⟩ ⟨-15,-23⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨-12,81⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨-21,-126⟩ ⟨0,0⟩ 3))) .skip)
private theorem c_21 : checkTwoVarTree true (-360448) (1015808) (32768) (32768) (458752) (688128) (65536) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-24,45⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨128,0⟩ ⟨-16,-127⟩ ⟨0,0⟩ 5) (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨-28,-41⟩ ⟨0,0⟩ 3) (.leaf ⟨-15,62⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨-11,-128⟩ ⟨0,0⟩ 3)))) .skip)
private theorem c_22 : checkTwoVarTree true (-294912) (1015808) (32768) (32768) (458752) (688128) (65536) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (458752) (688128) (65536) (32768) t_23 = true := combine_splitX2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitY2 t_20 t_23
private theorem c_24 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (458752) (688128) (65536) (32768) t_24 = true := combine_splitY2 (by decide) c_20 c_23
private def t_25 : TwoVarTree := .splitX2 t_17 t_24
private theorem c_25 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (458752) (688128) (65536) (32768) t_25 = true := combine_splitX2 (by decide) c_17 c_24
private def t_26 : TwoVarTree := .splitY2 t_12 t_25
private theorem c_26 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (458752) (688128) (65536) (32768) t_26 = true := combine_splitY2 (by decide) c_12 c_25
private def t_27 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_27 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (425984) (737280) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨5,-128⟩ 3) (.splitY3 (.leaf ⟨20,61⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨7,19⟩ ⟨3,-5⟩ ⟨214,-14⟩ 3))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨7,-128⟩ 3) (.splitY3 (.leaf ⟨21,61⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨5,11⟩ ⟨2,-3⟩ ⟨202,2⟩ 3) (.leaf ⟨7,8⟩ ⟨0,-3⟩ ⟨200,-60⟩ 4)) (.leaf ⟨3,9⟩ ⟨2,-3⟩ ⟨192,16⟩ 4)))))
private theorem c_28 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (425984) (770048) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨1,-32⟩ 3) (.splitX2 (.leaf ⟨128,-20⟩ ⟨-100,-73⟩ ⟨19,-76⟩ 2) (.leaf ⟨6,23⟩ ⟨9,-15⟩ ⟨38,0⟩ 3))) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨12,-127⟩ 2) (.leaf ⟨5,13⟩ ⟨5,-8⟩ ⟨204,6⟩ 4)))
private theorem c_29 : checkTwoVarTree true (-491520) (884736) (32768) (32768) (425984) (770048) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨-10,-9⟩ ⟨0,0⟩ 3) (.leaf ⟨7,39⟩ ⟨0,0⟩ ⟨128,0⟩ 7)) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨14,-127⟩ 2) (.splitY2 (.leaf ⟨4,13⟩ ⟨4,-5⟩ ⟨200,8⟩ 3) (.leafQ3 3))))
private theorem c_30 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (425984) (770048) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX2 t_29 t_30
private theorem c_31 : checkTwoVarTree true (-458752) (884736) (65536) (32768) (425984) (770048) (32768) (16384) t_31 = true := combine_splitX2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := .splitY2 t_28 t_31
private theorem c_32 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (425984) (770048) (32768) (16384) t_32 = true := combine_splitY2 (by decide) c_28 c_31
private def t_33 : TwoVarTree := .splitY3 t_27 t_32
private theorem c_33 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (425984) (753664) (32768) (32768) t_33 = true := combine_splitY3 (by decide) c_27 c_32
private def t_34 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨11,-63⟩ 2) (.splitY3 (.leaf ⟨80,-16⟩ ⟨-12,-8⟩ ⟨29,-209⟩ 3) (.leaf ⟨5,12⟩ ⟨1,-2⟩ ⟨184,24⟩ 4))) (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨12,-63⟩ 3) (.splitY3 (.leaf ⟨5,14⟩ ⟨1,-2⟩ ⟨160,16⟩ 4) (.leaf ⟨15,36⟩ ⟨4,-5⟩ ⟨218,0⟩ 4))))
private theorem c_34 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (491520) (737280) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨21,-126⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨21,-126⟩ 3)) (.splitY3 (.leaf ⟨15,27⟩ ⟨6,-11⟩ ⟨208,0⟩ 4) (.leaf ⟨8,8⟩ ⟨1,-4⟩ ⟨204,-58⟩ 3))) (.splitX3 (.splitY3 (.leaf ⟨9,30⟩ ⟨0,0⟩ ⟨64,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨23,-126⟩ 2)) (.splitY3 (.leaf ⟨2,8⟩ ⟨1,-2⟩ ⟨120,24⟩ 3) (.leaf ⟨2,7⟩ ⟨1,-2⟩ ⟨136,28⟩ 3))))
private theorem c_35 : checkTwoVarTree true (-458752) (884736) (65536) (32768) (491520) (737280) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitY2 t_34 t_35
private theorem c_36 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (491520) (737280) (32768) (16384) t_36 = true := combine_splitY2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨7,10⟩ ⟨0,-3⟩ ⟨212,-22⟩ 4) (.leaf ⟨4,8⟩ ⟨0,-3⟩ ⟨212,-4⟩ 4)) (.splitY3 (.leaf ⟨7,7⟩ ⟨0,-2⟩ ⟨182,-36⟩ 5) (.leaf ⟨6,11⟩ ⟨1,-3⟩ ⟨212,-8⟩ 2)))
private theorem c_37 : checkTwoVarTree true (-491520) (819200) (32768) (32768) (491520) (770048) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨4,11⟩ ⟨1,-2⟩ ⟨200,16⟩ 4) (.leaf ⟨7,11⟩ ⟨1,-2⟩ ⟨164,-28⟩ 4)) (.leaf ⟨3,6⟩ ⟨1,-2⟩ ⟨136,8⟩ 3)) (.splitY2 (.leafQ3 6) (.leafQ3 3))) (.splitY3 (.splitY2 (.leaf ⟨14,37⟩ ⟨0,0⟩ ⟨128,0⟩ 8) (.leafQ3 3)) (.leaf ⟨7,9⟩ ⟨0,-2⟩ ⟨122,-38⟩ 3)))
private theorem c_38 : checkTwoVarTree true (-425984) (819200) (32768) (32768) (491520) (770048) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (491520) (770048) (32768) (16384) t_39 = true := combine_splitX2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨8,9⟩ ⟨2,-7⟩ ⟨200,-32⟩ 3) (.leaf ⟨5,9⟩ ⟨3,-6⟩ ⟨212,8⟩ 3)) (.splitY3 (.leafQ3 4) (.leafQ3 3))) (.splitX3 (.splitY3 (.leaf ⟨4,11⟩ ⟨4,-4⟩ ⟨208,28⟩ 3) (.leafQ3 3)) (.splitY3 (.leafQ3 4) (.leafQ3 3))))
private theorem c_40 : checkTwoVarTree true (-458752) (884736) (65536) (32768) (491520) (770048) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY2 t_39 t_40
private theorem c_41 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (491520) (770048) (32768) (16384) t_41 = true := combine_splitY2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .splitY3 t_36 t_41
private theorem c_42 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (491520) (753664) (32768) (32768) t_42 = true := combine_splitY3 (by decide) c_36 c_41
private def t_43 : TwoVarTree := .splitX3 t_33 t_42
private theorem c_43 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (458752) (753664) (65536) (32768) t_43 = true := combine_splitX3 (by decide) c_33 c_42
private def t_44 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)
private theorem c_44 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (425984) (737280) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨5,-64⟩ 4) (.splitY3 (.splitY2 (.leaf ⟨6,45⟩ ⟨0,0⟩ ⟨128,16⟩ 4) (.leaf ⟨13,37⟩ ⟨0,0⟩ ⟨122,-16⟩ 5)) (.splitY2 (.leaf ⟨6,19⟩ ⟨0,0⟩ ⟨64,-8⟩ 6) (.leafQ3 4))))
private theorem c_45 : checkTwoVarTree true (-360448) (819200) (32768) (32768) (425984) (770048) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,-127⟩ 6) (.splitY3 (.splitY2 (.leaf ⟨14,53⟩ ⟨0,0⟩ ⟨162,-8⟩ 4) (.leaf ⟨14,45⟩ ⟨0,0⟩ ⟨160,-12⟩ 7)) (.splitY2 (.leaf ⟨13,38⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leafQ3 3))))
private theorem c_46 : checkTwoVarTree true (-294912) (819200) (32768) (32768) (425984) (770048) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX2 t_45 t_46
private theorem c_47 : checkTwoVarTree true (-327680) (819200) (65536) (32768) (425984) (770048) (32768) (16384) t_47 = true := combine_splitX2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨64,0⟩ ⟨-5,-5⟩ ⟨0,0⟩ 2) (.leaf ⟨8,39⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitY3 (.splitY2 (.leaf ⟨13,37⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leafQ3 3)) (.leafQ3 4)))
private theorem c_48 : checkTwoVarTree true (-360448) (884736) (32768) (32768) (425984) (770048) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨9,38⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.leafQ3 7)) (.splitY3 (.leaf ⟨13,38⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leafQ3 4)))
private theorem c_49 : checkTwoVarTree true (-294912) (884736) (32768) (32768) (425984) (770048) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX2 t_48 t_49
private theorem c_50 : checkTwoVarTree true (-327680) (884736) (65536) (32768) (425984) (770048) (32768) (16384) t_50 = true := combine_splitX2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitY2 t_47 t_50
private theorem c_51 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (425984) (770048) (32768) (16384) t_51 = true := combine_splitY2 (by decide) c_47 c_50
private def t_52 : TwoVarTree := .splitY3 t_44 t_51
private theorem c_52 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (425984) (753664) (32768) (32768) t_52 = true := combine_splitY3 (by decide) c_44 c_51
private def t_53 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨26,-125⟩ 3) (.splitY3 (.leaf ⟨16,23⟩ ⟨2,-4⟩ ⟨212,-28⟩ 4) (.splitY2 (.splitX2 (.leaf ⟨4,6⟩ ⟨0,-1⟩ ⟨104,-16⟩ 4) (.leaf ⟨7,15⟩ ⟨0,-3⟩ ⟨200,8⟩ 2)) (.leaf ⟨8,9⟩ ⟨0,-3⟩ ⟨184,-32⟩ 3))))
private theorem c_53 : checkTwoVarTree true (-360448) (819200) (32768) (32768) (491520) (737280) (32768) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨29,-125⟩ 4) (.splitY3 (.splitY2 (.leaf ⟨17,22⟩ ⟨1,-4⟩ ⟨200,-32⟩ 5) (.leaf ⟨17,36⟩ ⟨0,0⟩ ⟨128,-24⟩ 7)) (.splitY2 .skip (.leafQ3 4))))
private theorem c_54 : checkTwoVarTree true (-294912) (819200) (32768) (32768) (491520) (737280) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (-327680) (819200) (65536) (32768) (491520) (737280) (32768) (16384) t_55 = true := combine_splitX2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨19,60⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.splitY2 (.leaf ⟨4,8⟩ ⟨1,-3⟩ ⟨128,-8⟩ 3) (.leafQ3 5))) (.splitY3 (.splitY2 (.leaf ⟨7,12⟩ ⟨2,-3⟩ ⟨200,0⟩ 4) (.leafQ3 7)) (.leaf ⟨2,10⟩ ⟨2,-3⟩ ⟨160,32⟩ 3)))
private theorem c_56 : checkTwoVarTree true (-360448) (884736) (32768) (32768) (491520) (737280) (32768) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨12,34⟩ ⟨5,-7⟩ ⟨128,0⟩ 3) (.leaf ⟨12,45⟩ ⟨9,-12⟩ ⟨112,0⟩ 3)) (.leaf ⟨11,38⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) (.splitY3 (.splitY2 (.leaf ⟨17,36⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leafQ3 4)) (.leafQ3 5)))
private theorem c_57 : checkTwoVarTree true (-294912) (884736) (32768) (32768) (491520) (737280) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX2 t_56 t_57
private theorem c_58 : checkTwoVarTree true (-327680) (884736) (65536) (32768) (491520) (737280) (32768) (16384) t_58 = true := combine_splitX2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitY2 t_55 t_58
private theorem c_59 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (491520) (737280) (32768) (16384) t_59 = true := combine_splitY2 (by decide) c_55 c_58
private def t_60 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨5,9⟩ ⟨1,-2⟩ ⟨146,-8⟩ 3) (.leaf ⟨9,11⟩ ⟨-1,-2⟩ ⟨200,-46⟩ 5)) (.leaf ⟨5,19⟩ ⟨0,0⟩ ⟨64,0⟩ 5)) (.splitY2 (.leafQ3 4) (.leafQ3 3))) (.splitY3 (.splitY2 (.leafQ3 5) (.leaf ⟨7,9⟩ ⟨0,-3⟩ ⟨200,-44⟩ 3)) (.leafQ3 4)))
private theorem c_60 : checkTwoVarTree true (-360448) (819200) (32768) (32768) (491520) (770048) (32768) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨11,38⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leafQ3 4)) (.splitY2 .skip (.leafQ3 3))) (.splitY3 (.splitY2 .skip (.leafQ3 3)) .skip))
private theorem c_61 : checkTwoVarTree true (-294912) (819200) (32768) (32768) (491520) (770048) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX2 t_60 t_61
private theorem c_62 : checkTwoVarTree true (-327680) (819200) (65536) (32768) (491520) (770048) (32768) (16384) t_62 = true := combine_splitX2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2))) (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 3)) (.leafQ3 7)))
private theorem c_63 : checkTwoVarTree true (-327680) (884736) (65536) (32768) (491520) (770048) (32768) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitY2 t_62 t_63
private theorem c_64 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (491520) (770048) (32768) (16384) t_64 = true := combine_splitY2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := .splitY3 t_59 t_64
private theorem c_65 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (491520) (753664) (32768) (32768) t_65 = true := combine_splitY3 (by decide) c_59 c_64
private def t_66 : TwoVarTree := .splitX3 t_52 t_65
private theorem c_66 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (458752) (753664) (65536) (32768) t_66 = true := combine_splitX3 (by decide) c_52 c_65
private def t_67 : TwoVarTree := .splitX2 t_43 t_66
private theorem c_67 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (458752) (753664) (65536) (32768) t_67 = true := combine_splitX2 (by decide) c_43 c_66
private def t_68 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitY2 (.leaf ⟨-7,27⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip) (.splitX3 (.splitY2 (.leaf ⟨10,18⟩ ⟨9,-25⟩ ⟨10,0⟩ 2) .skip) (.leaf ⟨-100,43⟩ ⟨112,40⟩ ⟨14,75⟩ 3))) (.splitY3 (.leaf ⟨64,0⟩ ⟨-5,-4⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨-61,81⟩ ⟨116,-20⟩ ⟨46,67⟩ 2) (.leaf ⟨16,36⟩ ⟨17,-45⟩ ⟨176,0⟩ 5)))) .skip)
private theorem c_68 : checkTwoVarTree true (-491520) (950272) (32768) (32768) (425984) (753664) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨13,39⟩ ⟨19,-37⟩ ⟨38,0⟩ 2) (.leaf ⟨112,16⟩ ⟨-57,-73⟩ ⟨29,-89⟩ 3)) (.splitY3 (.leaf ⟨15,30⟩ ⟨10,-29⟩ ⟨138,-16⟩ 3) (.leafQ3 4))))
private theorem c_69 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (425984) (753664) (32768) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitX2 (.leaf ⟨-15,83⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX3 (.leaf ⟨-8,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨-4,31⟩ ⟨32,0⟩ ⟨0,0⟩ 1) (.leafQ3 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨7,31⟩ 3)) (.leaf ⟨-31,124⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨-19,80⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_70 : checkTwoVarTree true (-425984) (966656) (32768) (16384) (425984) (737280) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitX3 (.leaf ⟨15,61⟩ ⟨55,-71⟩ ⟨38,6⟩ 4) (.splitX2 (.leaf ⟨-64,75⟩ ⟨128,-2⟩ ⟨51,83⟩ 3) (.leaf ⟨128,32⟩ ⟨-69,-122⟩ ⟨33,-78⟩ 3)))
private theorem c_71 : checkTwoVarTree true (-425984) (966656) (32768) (16384) (425984) (770048) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitY3 t_70 t_71
private theorem c_72 : checkTwoVarTree true (-425984) (966656) (32768) (16384) (425984) (753664) (32768) (32768) t_72 = true := combine_splitY3 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .splitY2 t_69 t_72
private theorem c_73 : checkTwoVarTree true (-425984) (950272) (32768) (32768) (425984) (753664) (32768) (32768) t_73 = true := combine_splitY2 (by decide) c_69 c_72
private def t_74 : TwoVarTree := .splitX2 t_68 t_73
private theorem c_74 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (425984) (753664) (32768) (32768) t_74 = true := combine_splitX2 (by decide) c_68 c_73
private def t_75 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨33,72⟩ ⟨33,-77⟩ ⟨38,0⟩ 2) (.leaf ⟨144,-38⟩ ⟨-134,-69⟩ ⟨21,-78⟩ 2)) (.splitY3 (.leaf ⟨17,42⟩ ⟨14,-37⟩ ⟨38,0⟩ 4) (.leaf ⟨8,8⟩ ⟨1,-9⟩ ⟨184,-44⟩ 2))) .skip)
private theorem c_75 : checkTwoVarTree true (-491520) (950272) (32768) (32768) (491520) (737280) (32768) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.leaf ⟨23,40⟩ ⟨12,-37⟩ ⟨38,0⟩ 3) (.leaf ⟨9,9⟩ ⟨1,-9⟩ ⟨132,-56⟩ 3)) (.splitX2 (.leaf ⟨-56,79⟩ ⟨112,-16⟩ ⟨25,43⟩ 2) (.splitY2 (.leaf ⟨-59,106⟩ ⟨112,-32⟩ ⟨45,55⟩ 2) (.splitX2 .skip (.leaf ⟨-26,113⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))) (.splitY3 (.splitY2 (.leaf ⟨6,11⟩ ⟨3,-7⟩ ⟨124,-4⟩ 3) (.leaf ⟨19,31⟩ ⟨11,-39⟩ ⟨38,0⟩ 6)) (.leaf ⟨3,5⟩ ⟨3,-3⟩ ⟨128,16⟩ 3)))
private theorem c_76 : checkTwoVarTree true (-425984) (950272) (32768) (32768) (491520) (737280) (32768) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitX2 t_75 t_76
private theorem c_77 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (491520) (737280) (32768) (16384) t_77 = true := combine_splitX2 (by decide) c_75 c_76
private def t_78 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨9,16⟩ ⟨6,-19⟩ ⟨144,-8⟩ 3) .skip) (.splitY2 (.leafQ3 5) .skip)) (.splitY3 (.leaf ⟨7,14⟩ ⟨5,-14⟩ ⟨212,-8⟩ 4) (.leaf ⟨6,7⟩ ⟨3,-10⟩ ⟨212,-18⟩ 3)))
private theorem c_78 : checkTwoVarTree true (-491520) (950272) (32768) (32768) (491520) (770048) (32768) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leaf ⟨9,25⟩ ⟨17,-27⟩ ⟨160,16⟩ 3)) (.leaf ⟨4,7⟩ ⟨4,-7⟩ ⟨152,-16⟩ 5)) (.splitY3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_79 : checkTwoVarTree true (-425984) (950272) (32768) (32768) (491520) (770048) (32768) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitX2 t_78 t_79
private theorem c_80 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (491520) (770048) (32768) (16384) t_80 = true := combine_splitX2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := .splitY3 t_77 t_80
private theorem c_81 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (491520) (753664) (32768) (32768) t_81 = true := combine_splitY3 (by decide) c_77 c_80
private def t_82 : TwoVarTree := .splitX3 t_74 t_81
private theorem c_82 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (458752) (753664) (65536) (32768) t_82 = true := combine_splitX3 (by decide) c_74 c_81
private def t_83 : TwoVarTree := .skip
private theorem c_83 : checkTwoVarTree true (-458752) (1015808) (65536) (32768) (458752) (753664) (65536) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitY2 t_82 t_83
private theorem c_84 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (458752) (753664) (65536) (32768) t_84 = true := combine_splitY2 (by decide) c_82 c_83
private def t_85 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨96,-14⟩ ⟨-61,-49⟩ ⟨15,-45⟩ 4) (.splitX3 (.leaf ⟨16,0⟩ ⟨-2,-3⟩ ⟨0,0⟩ 1) (.splitY2 (.leaf ⟨3,14⟩ ⟨5,-7⟩ ⟨4,0⟩ 2) (.leaf ⟨15,52⟩ ⟨19,-34⟩ ⟨38,0⟩ 2)))) (.splitX2 (.leaf ⟨128,0⟩ ⟨-33,-124⟩ ⟨0,0⟩ 3) (.leaf ⟨-15,62⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))
private theorem c_85 : checkTwoVarTree true (-360448) (950272) (32768) (32768) (425984) (737280) (32768) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitY2 (.leaf ⟨128,0⟩ ⟨-17,-21⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨128,0⟩ ⟨-21,-119⟩ ⟨0,0⟩ 5) (.splitY2 (.leaf ⟨128,0⟩ ⟨-11,-80⟩ ⟨0,0⟩ 3) (.leaf ⟨-25,125⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_86 : checkTwoVarTree true (-294912) (950272) (32768) (32768) (425984) (737280) (32768) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitX2 t_85 t_86
private theorem c_87 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (425984) (737280) (32768) (16384) t_87 = true := combine_splitX2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨-30,-125⟩ ⟨0,0⟩ 3) .skip) (.splitY2 (.leaf ⟨128,0⟩ ⟨-19,-127⟩ ⟨0,0⟩ 4) .skip))
private theorem c_88 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (425984) (737280) (32768) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitY2 t_87 t_88
private theorem c_89 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (425984) (737280) (32768) (16384) t_89 = true := combine_splitY2 (by decide) c_87 c_88
private def t_90 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨-83,121⟩ ⟨112,-16⟩ ⟨59,66⟩ 4) (.leaf ⟨32,0⟩ ⟨-8,-31⟩ ⟨0,0⟩ 4)) (.splitY2 (.leafQ3 3) (.splitX2 (.leaf ⟨6,15⟩ ⟨10,-17⟩ ⟨6,0⟩ 2) (.leaf ⟨56,10⟩ ⟨-35,-54⟩ ⟨11,-23⟩ 2))))
private theorem c_90 : checkTwoVarTree true (-360448) (950272) (32768) (32768) (409600) (770048) (16384) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 3) (.leafQ3 2))) (.leafQ3 4))
private theorem c_91 : checkTwoVarTree true (-360448) (950272) (32768) (32768) (442368) (770048) (16384) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitX3 t_90 t_91
private theorem c_92 : checkTwoVarTree true (-360448) (950272) (32768) (32768) (425984) (770048) (32768) (16384) t_92 = true := combine_splitX3 (by decide) c_90 c_91
private def t_93 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_93 : checkTwoVarTree true (-294912) (950272) (32768) (32768) (425984) (770048) (32768) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX2 t_92 t_93
private theorem c_94 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (425984) (770048) (32768) (16384) t_94 = true := combine_splitX2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨-57,69⟩ ⟨136,4⟩ ⟨47,80⟩ 5) .skip) (.splitY2 (.leaf ⟨-51,73⟩ ⟨124,-12⟩ ⟨18,27⟩ 3) .skip)) .skip) (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨7,22⟩ ⟨22,-31⟩ ⟨38,0⟩ 2) (.leaf ⟨3,9⟩ ⟨11,-11⟩ ⟨0,0⟩ 4)) (.splitY3 (.leafQ3 5) (.leafQ3 3))) .skip))
private theorem c_95 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (425984) (770048) (32768) (16384) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitY2 t_94 t_95
private theorem c_96 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (425984) (770048) (32768) (16384) t_96 = true := combine_splitY2 (by decide) c_94 c_95
private def t_97 : TwoVarTree := .splitY3 t_89 t_96
private theorem c_97 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (425984) (753664) (32768) (32768) t_97 = true := combine_splitY3 (by decide) c_89 c_96
private def t_98 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨112,0⟩ ⟨-43,-47⟩ ⟨26,-93⟩ 3) (.leaf ⟨31,61⟩ ⟨29,-58⟩ ⟨38,0⟩ 4)) (.splitY2 (.leafQ3 3) (.leafQ3 4))) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_98 : checkTwoVarTree true (-360448) (950272) (32768) (32768) (491520) (737280) (32768) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨-16,-21⟩ ⟨0,0⟩ 3) (.leafQ3 4)) (.splitY3 (.leafQ3 4) (.leafQ3 2)))
private theorem c_99 : checkTwoVarTree true (-294912) (950272) (32768) (32768) (491520) (737280) (32768) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitX2 t_98 t_99
private theorem c_100 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (491520) (737280) (32768) (16384) t_100 = true := combine_splitX2 (by decide) c_98 c_99
private def t_101 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨-28,-125⟩ ⟨0,0⟩ 2) (.leaf ⟨12,26⟩ ⟨16,-31⟩ ⟨38,0⟩ 3)) (.splitX3 (.leaf ⟨104,24⟩ ⟨-63,-126⟩ ⟨64,-85⟩ 2) (.leafQ3 6))) .skip) (.splitX3 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨-15,-127⟩ ⟨0,0⟩ 7) (.leafQ3 4)) .skip) (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.splitY2 (.leafQ3 2) .skip))))
private theorem c_101 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (491520) (737280) (32768) (16384) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitY2 t_100 t_101
private theorem c_102 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (491520) (737280) (32768) (16384) t_102 = true := combine_splitY2 (by decide) c_100 c_101
private def t_103 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 3)) (.splitX3 (.leafQ3 5) (.leafQ3 3)))
private theorem c_103 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (491520) (770048) (32768) (16384) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.splitY3 (.leaf ⟨5,15⟩ ⟨11,-19⟩ ⟨38,2⟩ 6) (.leafQ3 4)) .skip) (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.leaf ⟨3,7⟩ ⟨9,-11⟩ ⟨208,18⟩ 4))) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.leafQ3 7)) (.splitY3 (.leafQ3 5) (.leafQ3 3))))
private theorem c_104 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (491520) (770048) (32768) (16384) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitY2 t_103 t_104
private theorem c_105 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (491520) (770048) (32768) (16384) t_105 = true := combine_splitY2 (by decide) c_103 c_104
private def t_106 : TwoVarTree := .splitY3 t_102 t_105
private theorem c_106 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (491520) (753664) (32768) (32768) t_106 = true := combine_splitY3 (by decide) c_102 c_105
private def t_107 : TwoVarTree := .splitX3 t_97 t_106
private theorem c_107 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (458752) (753664) (65536) (32768) t_107 = true := combine_splitX3 (by decide) c_97 c_106
private def t_108 : TwoVarTree := .splitX2 t_84 t_107
private theorem c_108 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (458752) (753664) (65536) (32768) t_108 = true := combine_splitX2 (by decide) c_84 c_107
private def t_109 : TwoVarTree := .splitY2 t_67 t_108
private theorem c_109 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (458752) (753664) (65536) (32768) t_109 = true := combine_splitY2 (by decide) c_67 c_108
private def t_110 : TwoVarTree := .splitY3 t_26 t_109
private theorem c_110 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (458752) (720896) (65536) (65536) t_110 = true := combine_splitY3 (by decide) c_26 c_109
private def t_111 : TwoVarTree := .splitX3 t_11 t_110
private theorem c_111 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (393216) (720896) (131072) (65536) t_111 = true := combine_splitX3 (by decide) c_11 c_110
private def t_112 : TwoVarTree := .splitY3 t_0 t_111
private theorem c_112 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (393216) (655360) (131072) (131072) t_112 = true := combine_splitY3 (by decide) c_0 c_111

def s3_tree_130 : TwoVarTree := t_112
theorem s3_cert_130 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (393216) (655360) (131072) (131072) s3_tree_130 = true := c_112

end DualSmale
