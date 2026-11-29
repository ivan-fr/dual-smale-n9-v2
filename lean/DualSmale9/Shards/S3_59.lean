import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨60,-16⟩ ⟨0,0⟩ ⟨0,1⟩ 4) .skip))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨60,-16⟩ ⟨0,0⟩ ⟨0,1⟩ 2)) (.splitX3 .skip (.leaf ⟨56,-18⟩ ⟨0,0⟩ ⟨0,1⟩ 3))) .skip)))) .skip)
private theorem c_0 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (-1015808) (163840) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨0,-1⟩ ⟨218,-60⟩ ⟨17,-49⟩ 5) .skip)) .skip)
private theorem c_1 : checkTwoVarTree true (-491520) (868352) (32768) (16384) (-1032192) (147456) (16384) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.leaf ⟨60,-20⟩ ⟨0,0⟩ ⟨0,1⟩ 3) (.leaf ⟨58,-14⟩ ⟨0,0⟩ ⟨0,1⟩ 5))
private theorem c_2 : checkTwoVarTree true (-507904) (860160) (16384) (8192) (-999424) (147456) (16384) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨60,-16⟩ ⟨0,0⟩ ⟨0,1⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨48,4⟩ ⟨6,-19⟩ 4) (.leaf ⟨1,0⟩ ⟨154,16⟩ ⟨6,-12⟩ 3))) (.splitY3 (.leaf ⟨60,-20⟩ ⟨0,0⟩ ⟨0,1⟩ 3) (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,18⟩ ⟨14,-61⟩ 5) (.leaf ⟨0,0⟩ ⟨152,8⟩ ⟨13,-64⟩ 3)) (.leaf ⟨0,0⟩ ⟨120,-4⟩ ⟨9,-41⟩ 3))))
private theorem c_3 : checkTwoVarTree true (-507904) (876544) (16384) (8192) (-999424) (147456) (16384) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-507904) (868352) (16384) (16384) (-999424) (147456) (16384) (16384) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitY3 (.leaf ⟨62,-18⟩ ⟨0,0⟩ ⟨0,1⟩ 4) (.splitY2 (.splitX3 .skip (.leaf ⟨50,-28⟩ ⟨-1,0⟩ ⟨0,1⟩ 2)) (.splitX2 (.splitX3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨7,-62⟩ 6)) (.leaf ⟨64,-16⟩ ⟨0,0⟩ ⟨0,1⟩ 2)) (.leaf ⟨0,-1⟩ ⟨206,-72⟩ ⟨1,-44⟩ 5))))
private theorem c_5 : checkTwoVarTree true (-475136) (868352) (16384) (16384) (-999424) (147456) (16384) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-491520) (868352) (32768) (16384) (-999424) (147456) (16384) (16384) t_6 = true := combine_splitX2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitX3 t_1 t_6
private theorem c_7 : checkTwoVarTree true (-491520) (868352) (32768) (16384) (-1015808) (147456) (32768) (16384) t_7 = true := combine_splitX3 (by decide) c_1 c_6
private def t_8 : TwoVarTree := .skip
private theorem c_8 : checkTwoVarTree true (-491520) (868352) (32768) (16384) (-1032192) (180224) (16384) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨0,-1⟩ ⟨218,-46⟩ ⟨23,-41⟩ 3) (.leaf ⟨0,0⟩ ⟨96,6⟩ ⟨14,-37⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨96,4⟩ ⟨16,-37⟩ 3))) (.splitY2 (.splitY3 (.leaf ⟨0,-1⟩ ⟨204,-52⟩ ⟨18,-39⟩ 4) .skip) (.leaf ⟨0,-1⟩ ⟨218,-52⟩ ⟨18,-41⟩ 3)))
private theorem c_9 : checkTwoVarTree true (-507904) (860160) (16384) (8192) (-999424) (180224) (16384) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨94,0⟩ ⟨13,-37⟩ 4) (.leaf ⟨1,0⟩ ⟨162,28⟩ ⟨12,-11⟩ 3)) (.leaf ⟨1,0⟩ ⟨156,48⟩ ⟨17,-21⟩ 4)) (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨64,5⟩ ⟨8,-30⟩ 5) (.leaf ⟨0,0⟩ ⟨144,16⟩ ⟨15,-62⟩ 3)) (.leaf ⟨1,0⟩ ⟨136,24⟩ ⟨8,-8⟩ 3)) (.splitX3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨140,8⟩ ⟨17,-61⟩ 3)) (.leaf ⟨1,0⟩ ⟨134,12⟩ ⟨9,-19⟩ 3))))
private theorem c_10 : checkTwoVarTree true (-507904) (876544) (16384) (8192) (-999424) (180224) (16384) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (-507904) (868352) (16384) (16384) (-999424) (180224) (16384) (16384) t_11 = true := combine_splitY2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 .skip (.leaf ⟨62,-16⟩ ⟨0,0⟩ ⟨0,1⟩ 3)) (.splitX3 .skip (.leaf ⟨60,-18⟩ ⟨0,0⟩ ⟨0,1⟩ 3))) (.splitX3 .skip (.leaf ⟨56,-22⟩ ⟨0,0⟩ ⟨0,1⟩ 3)))
private theorem c_12 : checkTwoVarTree true (-475136) (868352) (16384) (16384) (-999424) (180224) (16384) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (-491520) (868352) (32768) (16384) (-999424) (180224) (16384) (16384) t_13 = true := combine_splitX2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitX3 t_8 t_13
private theorem c_14 : checkTwoVarTree true (-491520) (868352) (32768) (16384) (-1015808) (180224) (32768) (16384) t_14 = true := combine_splitX3 (by decide) c_8 c_13
private def t_15 : TwoVarTree := .splitY3 t_7 t_14
private theorem c_15 : checkTwoVarTree true (-491520) (868352) (32768) (16384) (-1015808) (163840) (32768) (32768) t_15 = true := combine_splitY3 (by decide) c_7 c_14
private def t_16 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨124,4⟩ ⟨14,-61⟩ 4) (.leaf ⟨1,0⟩ ⟨160,56⟩ ⟨17,-14⟩ 4)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨130,32⟩ ⟨14,-14⟩ 3))) (.splitY3 (.splitX3 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨130,4⟩ ⟨9,-62⟩ 6) (.leaf ⟨1,0⟩ ⟨126,12⟩ ⟨8,-21⟩ 4))) (.splitX3 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨11,-61⟩ 8) (.leaf ⟨1,0⟩ ⟨140,34⟩ ⟨13,-17⟩ 3)))))
private theorem c_16 : checkTwoVarTree true (-507904) (892928) (16384) (8192) (-1032192) (147456) (16384) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨190,62⟩ ⟨15,-12⟩ 3) (.leaf ⟨1,0⟩ ⟨138,22⟩ ⟨8,-9⟩ 5))
private theorem c_17 : checkTwoVarTree true (-507904) (892928) (16384) (8192) (-999424) (147456) (16384) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX3 t_16 t_17
private theorem c_18 : checkTwoVarTree true (-507904) (892928) (16384) (8192) (-1015808) (147456) (32768) (16384) t_18 = true := combine_splitX3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨48,10⟩ ⟨6,-21⟩ 5)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨72,12⟩ ⟨10,-31⟩ 4))) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨48,2⟩ ⟨4,-21⟩ 4))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨70,2⟩ ⟨7,-31⟩ 3))))) (.splitX2 (.leaf ⟨1,0⟩ ⟨160,24⟩ ⟨12,-11⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨138,22⟩ ⟨11,-15⟩ 4) (.leaf ⟨1,0⟩ ⟨144,16⟩ ⟨11,-12⟩ 3))))
private theorem c_19 : checkTwoVarTree true (-507904) (892928) (16384) (8192) (-1015808) (180224) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY3 t_18 t_19
private theorem c_20 : checkTwoVarTree true (-507904) (892928) (16384) (8192) (-1015808) (163840) (32768) (32768) t_20 = true := combine_splitY3 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨156,32⟩ ⟨13,-15⟩ 3) (.leaf ⟨1,0⟩ ⟨150,16⟩ ⟨11,-12⟩ 3)) (.leaf ⟨1,0⟩ ⟨152,32⟩ ⟨12,-21⟩ 6)) (.leaf ⟨1,0⟩ ⟨134,0⟩ ⟨0,0⟩ 6))
private theorem c_21 : checkTwoVarTree true (-507904) (909312) (16384) (8192) (-1015808) (147456) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨162,12⟩ ⟨11,-23⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨124,24⟩ ⟨10,-9⟩ 4) (.leaf ⟨1,0⟩ ⟨144,16⟩ ⟨13,-23⟩ 4)) (.leaf ⟨1,0⟩ ⟨130,2⟩ ⟨8,-18⟩ 4))) (.splitX2 (.leaf ⟨1,0⟩ ⟨152,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨180,36⟩ ⟨7,-6⟩ 3)))
private theorem c_22 : checkTwoVarTree true (-507904) (909312) (16384) (8192) (-1015808) (180224) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY3 t_21 t_22
private theorem c_23 : checkTwoVarTree true (-507904) (909312) (16384) (8192) (-1015808) (163840) (32768) (32768) t_23 = true := combine_splitY3 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitY2 t_20 t_23
private theorem c_24 : checkTwoVarTree true (-507904) (901120) (16384) (16384) (-1015808) (163840) (32768) (32768) t_24 = true := combine_splitY2 (by decide) c_20 c_23
private def t_25 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,-1⟩ ⟨218,-58⟩ ⟨5,-55⟩ 4) .skip) (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,-1⟩ ⟨218,-62⟩ ⟨12,-39⟩ 2)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨144,60⟩ ⟨17,-12⟩ 3))) (.leaf ⟨1,0⟩ ⟨152,44⟩ ⟨14,-21⟩ 3)) (.splitY3 (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨68,9⟩ ⟨10,-30⟩ 4) .skip) (.leaf ⟨1,0⟩ ⟨122,32⟩ ⟨7,-7⟩ 3))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨136,-56⟩ ⟨-13,-63⟩ 4))))))
private theorem c_25 : checkTwoVarTree true (-475136) (901120) (16384) (16384) (-1032192) (147456) (16384) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY2 (.leaf ⟨0,-1⟩ ⟨218,-34⟩ ⟨15,-37⟩ 4) (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨5,-12⟩ 3) (.leaf ⟨1,0⟩ ⟨110,4⟩ ⟨4,-7⟩ 6)))
private theorem c_26 : checkTwoVarTree true (-475136) (901120) (16384) (16384) (-999424) (147456) (16384) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX3 t_25 t_26
private theorem c_27 : checkTwoVarTree true (-475136) (901120) (16384) (16384) (-1015808) (147456) (32768) (16384) t_27 = true := combine_splitX3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨136,30⟩ ⟨11,-20⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨73,-16⟩ ⟨4,-32⟩ 5))) (.leaf ⟨1,0⟩ ⟨132,24⟩ ⟨13,-13⟩ 4)) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨120,26⟩ ⟨8,-7⟩ 3) (.leaf ⟨1,0⟩ ⟨106,20⟩ ⟨4,-4⟩ 3)))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨118,22⟩ ⟨12,-11⟩ 3))))))
private theorem c_28 : checkTwoVarTree true (-475136) (901120) (16384) (16384) (-1032192) (180224) (16384) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨142,56⟩ ⟨16,-10⟩ 4) (.leaf ⟨1,0⟩ ⟨148,42⟩ ⟨14,-13⟩ 3)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨108,4⟩ ⟨15,-38⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨98,2⟩ ⟨4,-6⟩ 5))) (.leaf ⟨0,-1⟩ ⟨218,-48⟩ ⟨15,-36⟩ 2))) (.splitX2 (.leaf ⟨1,0⟩ ⟨124,0⟩ ⟨6,-11⟩ 5) (.leaf ⟨1,0⟩ ⟨120,16⟩ ⟨3,-3⟩ 6)))
private theorem c_29 : checkTwoVarTree true (-475136) (901120) (16384) (16384) (-999424) (180224) (16384) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX3 t_28 t_29
private theorem c_30 : checkTwoVarTree true (-475136) (901120) (16384) (16384) (-1015808) (180224) (32768) (16384) t_30 = true := combine_splitX3 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitY3 t_27 t_30
private theorem c_31 : checkTwoVarTree true (-475136) (901120) (16384) (16384) (-1015808) (163840) (32768) (32768) t_31 = true := combine_splitY3 (by decide) c_27 c_30
private def t_32 : TwoVarTree := .splitX2 t_24 t_31
private theorem c_32 : checkTwoVarTree true (-491520) (901120) (32768) (16384) (-1015808) (163840) (32768) (32768) t_32 = true := combine_splitX2 (by decide) c_24 c_31
private def t_33 : TwoVarTree := .splitY2 t_15 t_32
private theorem c_33 : checkTwoVarTree true (-491520) (884736) (32768) (32768) (-1015808) (163840) (32768) (32768) t_33 = true := combine_splitY2 (by decide) c_15 c_32
private def t_34 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,-1⟩ ⟨218,-22⟩ ⟨17,-39⟩ 3) .skip))) .skip) .skip))
private theorem c_34 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-1032192) (147456) (16384) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨64,-18⟩ ⟨0,0⟩ ⟨0,1⟩ 4) (.splitX3 .skip (.leaf ⟨36,-16⟩ ⟨-1,-1⟩ ⟨0,1⟩ 2))) .skip)
private theorem c_35 : checkTwoVarTree true (-425984) (868352) (32768) (16384) (-999424) (147456) (16384) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨130,84⟩ ⟨15,-5⟩ 6) (.splitX3 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨96,16⟩ ⟨5,-6⟩ 5)) (.leaf ⟨34,-18⟩ ⟨-1,-1⟩ ⟨0,1⟩ 2))) (.splitY2 (.splitY3 (.leaf ⟨64,-16⟩ ⟨-2,0⟩ ⟨0,1⟩ 4) (.splitX3 .skip (.leaf ⟨38,-16⟩ ⟨-1,-1⟩ ⟨0,1⟩ 2))) (.splitY3 (.leaf ⟨62,-16⟩ ⟨-2,0⟩ ⟨0,1⟩ 4) (.splitX3 .skip (.leaf ⟨40,-14⟩ ⟨-1,-1⟩ ⟨0,1⟩ 2)))))
private theorem c_36 : checkTwoVarTree true (-442368) (892928) (16384) (8192) (-999424) (147456) (16384) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitX2 (.leaf ⟨0,-1⟩ ⟨218,-66⟩ ⟨9,-31⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨60,-16⟩ ⟨-2,0⟩ ⟨0,1⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨88,12⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨1,0⟩ ⟨124,8⟩ ⟨4,-10⟩ 2))) (.leaf ⟨0,-1⟩ ⟨218,-76⟩ ⟨6,-31⟩ 2)))
private theorem c_37 : checkTwoVarTree true (-442368) (909312) (16384) (8192) (-999424) (147456) (16384) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (-442368) (901120) (16384) (16384) (-999424) (147456) (16384) (16384) t_38 = true := combine_splitY2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨38,-16⟩ ⟨-1,-1⟩ ⟨0,1⟩ 3) (.splitX3 .skip (.leaf ⟨40,-16⟩ ⟨-1,-1⟩ ⟨0,1⟩ 2))) .skip) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨40,-14⟩ ⟨-1,-1⟩ ⟨0,1⟩ 3) (.splitX3 .skip (.leaf ⟨42,-14⟩ ⟨-1,-1⟩ ⟨0,1⟩ 2))) (.splitY3 (.leaf ⟨1,0⟩ ⟨136,32⟩ ⟨7,-11⟩ 3) (.leaf ⟨0,-1⟩ ⟨218,-54⟩ ⟨3,-38⟩ 2))) (.splitY3 (.leaf ⟨46,-10⟩ ⟨-1,-1⟩ ⟨0,1⟩ 3) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨112,16⟩ ⟨0,0⟩ 4)))))
private theorem c_39 : checkTwoVarTree true (-409600) (901120) (16384) (16384) (-999424) (147456) (16384) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (-425984) (901120) (32768) (16384) (-999424) (147456) (16384) (16384) t_40 = true := combine_splitX2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitY2 t_35 t_40
private theorem c_41 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-999424) (147456) (16384) (16384) t_41 = true := combine_splitY2 (by decide) c_35 c_40
private def t_42 : TwoVarTree := .splitX3 t_34 t_41
private theorem c_42 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-1015808) (147456) (32768) (16384) t_42 = true := combine_splitX3 (by decide) c_34 c_41
private def t_43 : TwoVarTree := .skip
private theorem c_43 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-1032192) (180224) (16384) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨64,-16⟩ ⟨0,0⟩ ⟨0,1⟩ 3)) .skip) .skip)
private theorem c_44 : checkTwoVarTree true (-425984) (868352) (32768) (16384) (-999424) (180224) (16384) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨62,-14⟩ ⟨0,0⟩ ⟨0,1⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨146,60⟩ ⟨13,-9⟩ 3))) (.splitY3 (.splitX3 .skip (.leaf ⟨62,-16⟩ ⟨0,0⟩ ⟨0,1⟩ 3)) (.splitX3 .skip (.leaf ⟨60,-12⟩ ⟨0,0⟩ ⟨0,1⟩ 4))))
private theorem c_45 : checkTwoVarTree true (-442368) (892928) (16384) (8192) (-999424) (180224) (16384) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX2 (.leaf ⟨0,-1⟩ ⟨218,-48⟩ ⟨11,-38⟩ 3) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,-1⟩ ⟨218,-52⟩ ⟨8,-39⟩ 2)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨158,28⟩ ⟨8,-18⟩ 3))) (.splitY3 (.leaf ⟨0,-1⟩ ⟨218,-56⟩ ⟨7,-38⟩ 2) (.leaf ⟨0,-1⟩ ⟨218,-64⟩ ⟨8,-37⟩ 2))))
private theorem c_46 : checkTwoVarTree true (-442368) (909312) (16384) (8192) (-999424) (180224) (16384) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY2 t_45 t_46
private theorem c_47 : checkTwoVarTree true (-442368) (901120) (16384) (16384) (-999424) (180224) (16384) (16384) t_47 = true := combine_splitY2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitY3 (.splitX3 .skip (.leaf ⟨62,-16⟩ ⟨-2,0⟩ ⟨0,1⟩ 3)) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,-1⟩ ⟨218,-70⟩ ⟨8,-33⟩ 2) (.leaf ⟨1,0⟩ ⟨128,32⟩ ⟨6,-6⟩ 4)))))
private theorem c_48 : checkTwoVarTree true (-409600) (901120) (16384) (16384) (-999424) (180224) (16384) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX2 t_47 t_48
private theorem c_49 : checkTwoVarTree true (-425984) (901120) (32768) (16384) (-999424) (180224) (16384) (16384) t_49 = true := combine_splitX2 (by decide) c_47 c_48
private def t_50 : TwoVarTree := .splitY2 t_44 t_49
private theorem c_50 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-999424) (180224) (16384) (16384) t_50 = true := combine_splitY2 (by decide) c_44 c_49
private def t_51 : TwoVarTree := .splitX3 t_43 t_50
private theorem c_51 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-1015808) (180224) (32768) (16384) t_51 = true := combine_splitX3 (by decide) c_43 c_50
private def t_52 : TwoVarTree := .splitY3 t_42 t_51
private theorem c_52 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-1015808) (163840) (32768) (32768) t_52 = true := combine_splitY3 (by decide) c_42 c_51
private def t_53 : TwoVarTree := .splitX2 t_33 t_52
private theorem c_53 : checkTwoVarTree true (-458752) (884736) (65536) (32768) (-1015808) (163840) (32768) (32768) t_53 = true := combine_splitX2 (by decide) c_33 c_52
private def t_54 : TwoVarTree := .splitY2 t_0 t_53
private theorem c_54 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-1015808) (163840) (32768) (32768) t_54 = true := combine_splitY2 (by decide) c_0 c_53
private def t_55 : TwoVarTree := (.leaf ⟨60,44⟩ ⟨0,0⟩ ⟨-1,0⟩ 4)
private theorem c_55 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (-950272) (163840) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨58,48⟩ ⟨0,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨112,0⟩ ⟨-4,-2⟩ ⟨1,2⟩ 2)) (.splitY3 (.leaf ⟨1,0⟩ ⟨184,8⟩ ⟨6,-11⟩ 8) (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨0,1⟩ 2) (.leaf ⟨1,0⟩ ⟨208,-38⟩ ⟨0,0⟩ 2)))) (.leaf ⟨40,-16⟩ ⟨-1,-1⟩ ⟨0,1⟩ 2))
private theorem c_56 : checkTwoVarTree true (-491520) (868352) (32768) (16384) (-950272) (163840) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨150,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 7)) (.leaf ⟨1,0⟩ ⟨212,-16⟩ ⟨0,0⟩ 3)))
private theorem c_57 : checkTwoVarTree true (-491520) (901120) (32768) (16384) (-950272) (163840) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY2 t_56 t_57
private theorem c_58 : checkTwoVarTree true (-491520) (884736) (32768) (32768) (-950272) (163840) (32768) (32768) t_58 = true := combine_splitY2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := (.splitY3 (.leaf ⟨48,36⟩ ⟨0,-1⟩ ⟨-1,0⟩ 3) (.leaf ⟨42,-16⟩ ⟨-1,-1⟩ ⟨0,1⟩ 6))
private theorem c_59 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-950272) (163840) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX2 t_58 t_59
private theorem c_60 : checkTwoVarTree true (-458752) (884736) (65536) (32768) (-950272) (163840) (32768) (32768) t_60 = true := combine_splitX2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitY2 t_55 t_60
private theorem c_61 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-950272) (163840) (32768) (32768) t_61 = true := combine_splitY2 (by decide) c_55 c_60
private def t_62 : TwoVarTree := .splitX3 t_54 t_61
private theorem c_62 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-983040) (163840) (65536) (32768) t_62 = true := combine_splitX3 (by decide) c_54 c_61
private def t_63 : TwoVarTree := .skip
private theorem c_63 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (-1015808) (229376) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .skip
private theorem c_64 : checkTwoVarTree true (-507904) (868352) (16384) (16384) (-1032192) (212992) (16384) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨90,14⟩ ⟨17,-36⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,-12⟩ ⟨18,-51⟩ 4))) (.splitY2 .skip (.splitY3 (.leaf ⟨0,-1⟩ ⟨218,-54⟩ ⟨21,-43⟩ 3) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨64,12⟩ ⟨12,-29⟩ 3)))))
private theorem c_65 : checkTwoVarTree true (-507904) (860160) (16384) (8192) (-999424) (212992) (16384) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨142,16⟩ ⟨25,-60⟩ 4) (.leaf ⟨1,0⟩ ⟨146,12⟩ ⟨12,-20⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨144,10⟩ ⟨26,-59⟩ 5) (.leaf ⟨1,0⟩ ⟨164,40⟩ ⟨15,-10⟩ 3))) (.splitY3 (.splitX3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨19,-60⟩ 4)) (.leaf ⟨1,0⟩ ⟨156,30⟩ ⟨14,-19⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨108,12⟩ ⟨12,-12⟩ 4))))
private theorem c_66 : checkTwoVarTree true (-507904) (876544) (16384) (8192) (-999424) (212992) (16384) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY2 t_65 t_66
private theorem c_67 : checkTwoVarTree true (-507904) (868352) (16384) (16384) (-999424) (212992) (16384) (16384) t_67 = true := combine_splitY2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitX3 t_64 t_67
private theorem c_68 : checkTwoVarTree true (-507904) (868352) (16384) (16384) (-1015808) (212992) (32768) (16384) t_68 = true := combine_splitX3 (by decide) c_64 c_67
private def t_69 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨144,20⟩ ⟨31,-57⟩ 4)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨144,12⟩ ⟨33,-56⟩ 5))) .skip)) (.splitX3 .skip (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨28,-57⟩ 6) (.leaf ⟨1,0⟩ ⟨136,16⟩ ⟨15,-17⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨112,4⟩ ⟨14,-16⟩ 4))) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨130,20⟩ ⟨15,-19⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨47,0⟩ ⟨8,-18⟩ 4))))))
private theorem c_69 : checkTwoVarTree true (-507904) (868352) (16384) (16384) (-1015808) (245760) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitY3 t_68 t_69
private theorem c_70 : checkTwoVarTree true (-507904) (868352) (16384) (16384) (-1015808) (229376) (32768) (32768) t_70 = true := combine_splitY3 (by decide) c_68 c_69
private def t_71 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨140,0⟩ ⟨15,-61⟩ 4) (.leaf ⟨1,0⟩ ⟨130,24⟩ ⟨11,-9⟩ 3)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨144,-20⟩ ⟨9,-63⟩ 5))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨132,32⟩ ⟨14,-14⟩ 5) .skip))))) (.splitX3 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨160,60⟩ ⟨22,-14⟩ 3)) .skip))) .skip)))
private theorem c_71 : checkTwoVarTree true (-475136) (868352) (16384) (16384) (-1015808) (229376) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitX2 t_70 t_71
private theorem c_72 : checkTwoVarTree true (-491520) (868352) (32768) (16384) (-1015808) (229376) (32768) (32768) t_72 = true := combine_splitX2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨124,0⟩ ⟨20,-59⟩ 3) .skip) (.leaf ⟨1,0⟩ ⟨158,36⟩ ⟨19,-26⟩ 3)) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨192,50⟩ ⟨20,-15⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨152,42⟩ ⟨17,-14⟩ 4) (.leaf ⟨1,0⟩ ⟨144,20⟩ ⟨11,-11⟩ 4))))
private theorem c_73 : checkTwoVarTree true (-507904) (892928) (16384) (8192) (-1015808) (212992) (32768) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,16⟩ ⟨27,-59⟩ 4) .skip) (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨136,24⟩ ⟨15,-13⟩ 3) (.leaf ⟨1,0⟩ ⟨150,10⟩ ⟨13,-22⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨134,28⟩ ⟨16,-17⟩ 3) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨180,28⟩ ⟨18,-20⟩ 3))) (.leaf ⟨1,0⟩ ⟨114,8⟩ ⟨11,-14⟩ 5))))
private theorem c_74 : checkTwoVarTree true (-507904) (892928) (16384) (8192) (-1015808) (245760) (32768) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitY3 t_73 t_74
private theorem c_75 : checkTwoVarTree true (-507904) (892928) (16384) (8192) (-1015808) (229376) (32768) (32768) t_75 = true := combine_splitY3 (by decide) c_73 c_74
private def t_76 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨154,8⟩ ⟨13,-23⟩ 4) (.leaf ⟨0,0⟩ ⟨76,-7⟩ ⟨7,-32⟩ 8)) (.splitX2 (.leaf ⟨1,0⟩ ⟨176,8⟩ ⟨8,-8⟩ 3) (.leaf ⟨1,0⟩ ⟨172,26⟩ ⟨10,-9⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨136,0⟩ ⟨14,-22⟩ 3) (.leaf ⟨1,0⟩ ⟨122,4⟩ ⟨14,-20⟩ 6)) (.splitX2 (.leaf ⟨1,0⟩ ⟨188,8⟩ ⟨15,-15⟩ 3) (.leaf ⟨1,0⟩ ⟨166,16⟩ ⟨13,-14⟩ 4))))
private theorem c_76 : checkTwoVarTree true (-507904) (909312) (16384) (8192) (-1015808) (229376) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitY2 t_75 t_76
private theorem c_77 : checkTwoVarTree true (-507904) (901120) (16384) (16384) (-1015808) (229376) (32768) (32768) t_77 = true := combine_splitY2 (by decide) c_75 c_76
private def t_78 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨132,28⟩ ⟨14,-15⟩ 6) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨136,16⟩ ⟨11,-10⟩ 3))) (.leaf ⟨1,0⟩ ⟨150,40⟩ ⟨16,-16⟩ 3)) (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨136,38⟩ ⟨15,-16⟩ 3) .skip)) (.leaf ⟨1,0⟩ ⟨120,16⟩ ⟨7,-6⟩ 4)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨148,40⟩ ⟨16,-13⟩ 3)))))
private theorem c_78 : checkTwoVarTree true (-475136) (892928) (16384) (8192) (-1015808) (212992) (32768) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY3 (.splitY2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨132,2⟩ ⟨9,-21⟩ 3)) (.leaf ⟨1,0⟩ ⟨140,24⟩ ⟨14,-15⟩ 4)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨140,0⟩ ⟨11,-23⟩ 4))) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨158,62⟩ ⟨21,-11⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨144,34⟩ ⟨17,-16⟩ 4)))))
private theorem c_79 : checkTwoVarTree true (-475136) (892928) (16384) (8192) (-1015808) (245760) (32768) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitY3 t_78 t_79
private theorem c_80 : checkTwoVarTree true (-475136) (892928) (16384) (8192) (-1015808) (229376) (32768) (32768) t_80 = true := combine_splitY3 (by decide) c_78 c_79
private def t_81 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨152,32⟩ ⟨17,-21⟩ 3)) .skip) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨118,0⟩ ⟨8,-10⟩ 4) (.leaf ⟨1,0⟩ ⟨124,4⟩ ⟨9,-10⟩ 4)) (.leaf ⟨1,0⟩ ⟨130,0⟩ ⟨8,-11⟩ 3)) (.leaf ⟨1,0⟩ ⟨156,56⟩ ⟨11,-6⟩ 4))) (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨146,20⟩ ⟨14,-16⟩ 4) (.leaf ⟨1,0⟩ ⟨134,0⟩ ⟨11,-14⟩ 4)) (.leaf ⟨1,0⟩ ⟨154,48⟩ ⟨18,-13⟩ 6))))
private theorem c_81 : checkTwoVarTree true (-475136) (909312) (16384) (8192) (-1015808) (229376) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitY2 t_80 t_81
private theorem c_82 : checkTwoVarTree true (-475136) (901120) (16384) (16384) (-1015808) (229376) (32768) (32768) t_82 = true := combine_splitY2 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .splitX2 t_77 t_82
private theorem c_83 : checkTwoVarTree true (-491520) (901120) (32768) (16384) (-1015808) (229376) (32768) (32768) t_83 = true := combine_splitX2 (by decide) c_77 c_82
private def t_84 : TwoVarTree := .splitY2 t_72 t_83
private theorem c_84 : checkTwoVarTree true (-491520) (884736) (32768) (32768) (-1015808) (229376) (32768) (32768) t_84 = true := combine_splitY2 (by decide) c_72 c_83
private def t_85 : TwoVarTree := .skip
private theorem c_85 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-1032192) (212992) (16384) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .skip
private theorem c_86 : checkTwoVarTree true (-425984) (868352) (32768) (16384) (-999424) (212992) (16384) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨140,48⟩ ⟨15,-16⟩ 3) .skip) (.leaf ⟨1,0⟩ ⟨148,48⟩ ⟨14,-13⟩ 3))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨156,56⟩ ⟨17,-18⟩ 2)))) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨82,0⟩ ⟨4,-6⟩ 4) .skip))) .skip))
private theorem c_87 : checkTwoVarTree true (-442368) (892928) (16384) (8192) (-999424) (212992) (16384) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨152,48⟩ ⟨13,-20⟩ 7) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,-1⟩ ⟨218,-60⟩ ⟨11,-38⟩ 2)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨168,50⟩ ⟨14,-21⟩ 2))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨84,0⟩ ⟨4,-6⟩ 4) .skip) (.leaf ⟨1,0⟩ ⟨126,2⟩ ⟨5,-12⟩ 2)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨118,6⟩ ⟨7,-8⟩ 3)))))
private theorem c_88 : checkTwoVarTree true (-442368) (909312) (16384) (8192) (-999424) (212992) (16384) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitY2 t_87 t_88
private theorem c_89 : checkTwoVarTree true (-442368) (901120) (16384) (16384) (-999424) (212992) (16384) (16384) t_89 = true := combine_splitY2 (by decide) c_87 c_88
private def t_90 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨146,28⟩ ⟨8,-12⟩ 4) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨130,20⟩ ⟨9,-11⟩ 3))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨104,0⟩ ⟨6,-12⟩ 3)) .skip))))
private theorem c_90 : checkTwoVarTree true (-409600) (901120) (16384) (16384) (-999424) (212992) (16384) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitX2 t_89 t_90
private theorem c_91 : checkTwoVarTree true (-425984) (901120) (32768) (16384) (-999424) (212992) (16384) (16384) t_91 = true := combine_splitX2 (by decide) c_89 c_90
private def t_92 : TwoVarTree := .splitY2 t_86 t_91
private theorem c_92 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-999424) (212992) (16384) (16384) t_92 = true := combine_splitY2 (by decide) c_86 c_91
private def t_93 : TwoVarTree := .splitX3 t_85 t_92
private theorem c_93 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-1015808) (212992) (32768) (16384) t_93 = true := combine_splitX3 (by decide) c_85 c_92
private def t_94 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨130,38⟩ ⟨15,-13⟩ 3)) .skip) .skip) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨124,32⟩ ⟨15,-13⟩ 3) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨170,56⟩ ⟨19,-20⟩ 2))) (.leaf ⟨1,0⟩ ⟨148,40⟩ ⟨15,-19⟩ 3)) (.splitY2 (.leaf ⟨0,-1⟩ ⟨218,-14⟩ ⟨21,-47⟩ 3) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨160,16⟩ ⟨8,-23⟩ 2)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨168,38⟩ ⟨15,-21⟩ 2)))))) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,-1⟩ ⟨218,-82⟩ ⟨9,-37⟩ 2)) .skip))) .skip))))
private theorem c_94 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-1015808) (245760) (32768) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitY3 t_93 t_94
private theorem c_95 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-1015808) (229376) (32768) (32768) t_95 = true := combine_splitY3 (by decide) c_93 c_94
private def t_96 : TwoVarTree := .splitX2 t_84 t_95
private theorem c_96 : checkTwoVarTree true (-458752) (884736) (65536) (32768) (-1015808) (229376) (32768) (32768) t_96 = true := combine_splitX2 (by decide) c_84 c_95
private def t_97 : TwoVarTree := .splitY2 t_63 t_96
private theorem c_97 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-1015808) (229376) (32768) (32768) t_97 = true := combine_splitY2 (by decide) c_63 c_96
private def t_98 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨40,-28⟩ ⟨-2,0⟩ ⟨1,1⟩ 2) (.leaf ⟨56,-38⟩ ⟨-2,0⟩ ⟨1,1⟩ 5)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 8) (.splitX3 .skip (.leaf ⟨62,2⟩ ⟨0,0⟩ ⟨-1,0⟩ 2))))
private theorem c_98 : checkTwoVarTree true (-491520) (802816) (32768) (16384) (-950272) (229376) (32768) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨22,-46⟩ ⟨-2,0⟩ ⟨1,1⟩ 2) (.splitX3 (.leaf ⟨52,-40⟩ ⟨-2,0⟩ ⟨1,1⟩ 4) (.leaf ⟨62,-2⟩ ⟨-1,-1⟩ ⟨0,1⟩ 2))) (.splitY3 (.splitX3 (.leaf ⟨32,-40⟩ ⟨-2,-1⟩ ⟨1,1⟩ 3) (.leaf ⟨62,-2⟩ ⟨-1,-1⟩ ⟨0,1⟩ 1)) (.splitX3 (.leaf ⟨52,-40⟩ ⟨-2,0⟩ ⟨1,1⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_99 : checkTwoVarTree true (-507904) (835584) (16384) (16384) (-950272) (229376) (32768) (32768) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := (.splitY3 (.leaf ⟨56,-40⟩ ⟨-1,0⟩ ⟨1,1⟩ 3) (.splitX3 (.splitY2 .skip (.leaf ⟨52,-44⟩ ⟨-2,0⟩ ⟨1,1⟩ 6)) (.leaf ⟨62,2⟩ ⟨0,0⟩ ⟨-1,0⟩ 2)))
private theorem c_100 : checkTwoVarTree true (-475136) (835584) (16384) (16384) (-950272) (229376) (32768) (32768) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitX2 t_99 t_100
private theorem c_101 : checkTwoVarTree true (-491520) (835584) (32768) (16384) (-950272) (229376) (32768) (32768) t_101 = true := combine_splitX2 (by decide) c_99 c_100
private def t_102 : TwoVarTree := .splitY2 t_98 t_101
private theorem c_102 : checkTwoVarTree true (-491520) (819200) (32768) (32768) (-950272) (229376) (32768) (32768) t_102 = true := combine_splitY2 (by decide) c_98 c_101
private def t_103 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨0,1⟩ 5) .skip) (.splitX2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,2⟩ 6) (.splitX3 .skip (.leaf ⟨20,-40⟩ ⟨-2,-1⟩ ⟨1,1⟩ 2))) (.splitY3 (.splitX3 .skip (.leaf ⟨70,-48⟩ ⟨-1,-1⟩ ⟨1,1⟩ 2)) (.splitX3 .skip (.leaf ⟨46,-32⟩ ⟨-2,-1⟩ ⟨1,1⟩ 2)))))
private theorem c_103 : checkTwoVarTree true (-425984) (819200) (32768) (32768) (-950272) (229376) (32768) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitX2 t_102 t_103
private theorem c_104 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (-950272) (229376) (32768) (32768) t_104 = true := combine_splitX2 (by decide) c_102 c_103
private def t_105 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨160,16⟩ ⟨11,-22⟩ 3) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨1,1⟩ 6)) (.leaf ⟨1,0⟩ ⟨170,-16⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨146,16⟩ ⟨13,-21⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨104,4⟩ ⟨17,-36⟩ 4) (.leaf ⟨0,0⟩ ⟨96,14⟩ ⟨18,-35⟩ 6)) (.leaf ⟨1,0⟩ ⟨116,8⟩ ⟨10,-17⟩ 3))) (.leaf ⟨1,0⟩ ⟨176,-16⟩ ⟨0,0⟩ 4)))
private theorem c_105 : checkTwoVarTree true (-507904) (860160) (16384) (8192) (-950272) (229376) (32768) (32768) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨188,32⟩ ⟨0,0⟩ 6) (.leaf ⟨1,0⟩ ⟨196,-38⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨166,4⟩ ⟨10,-11⟩ 3) (.leaf ⟨1,0⟩ ⟨174,16⟩ ⟨13,-15⟩ 4)) (.leaf ⟨1,0⟩ ⟨184,-40⟩ ⟨0,0⟩ 3)))
private theorem c_106 : checkTwoVarTree true (-507904) (876544) (16384) (8192) (-950272) (229376) (32768) (32768) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitY2 t_105 t_106
private theorem c_107 : checkTwoVarTree true (-507904) (868352) (16384) (16384) (-950272) (229376) (32768) (32768) t_107 = true := combine_splitY2 (by decide) c_105 c_106
private def t_108 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨100,8⟩ ⟨-2,-2⟩ ⟨-1,2⟩ 2) (.leaf ⟨62,2⟩ ⟨0,0⟩ ⟨-1,0⟩ 2)) (.splitX3 (.splitX2 (.splitY3 (.leaf ⟨56,-40⟩ ⟨-2,0⟩ ⟨1,1⟩ 3) (.splitX3 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨144,48⟩ ⟨16,-10⟩ 3)) (.leaf ⟨1,0⟩ ⟨158,16⟩ ⟨13,-21⟩ 3))) (.splitY3 (.leaf ⟨58,-40⟩ ⟨-2,0⟩ ⟨1,1⟩ 3) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨100,0⟩ ⟨12,-37⟩ 6)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_108 : checkTwoVarTree true (-475136) (860160) (16384) (8192) (-950272) (229376) (32768) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,2⟩ 3) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨148,16⟩ ⟨12,-19⟩ 4) (.leaf ⟨1,0⟩ ⟨144,8⟩ ⟨12,-12⟩ 3)) (.splitY2 (.leaf ⟨1,0⟩ ⟨140,38⟩ ⟨16,-12⟩ 4) (.splitY3 (.leaf ⟨1,0⟩ ⟨114,0⟩ ⟨9,-10⟩ 4) (.leaf ⟨1,0⟩ ⟨124,6⟩ ⟨11,-12⟩ 4)))) (.leaf ⟨1,0⟩ ⟨146,-16⟩ ⟨0,0⟩ 3)))
private theorem c_109 : checkTwoVarTree true (-475136) (876544) (16384) (8192) (-950272) (229376) (32768) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitY2 t_108 t_109
private theorem c_110 : checkTwoVarTree true (-475136) (868352) (16384) (16384) (-950272) (229376) (32768) (32768) t_110 = true := combine_splitY2 (by decide) c_108 c_109
private def t_111 : TwoVarTree := .splitX2 t_107 t_110
private theorem c_111 : checkTwoVarTree true (-491520) (868352) (32768) (16384) (-950272) (229376) (32768) (32768) t_111 = true := combine_splitX2 (by decide) c_107 c_110
private def t_112 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨212,-32⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨166,18⟩ ⟨7,-6⟩ 4) (.leaf ⟨1,0⟩ ⟨218,-48⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨192,32⟩ ⟨5,-5⟩ 3) (.leaf ⟨1,0⟩ ⟨144,8⟩ ⟨11,-11⟩ 3)) (.leaf ⟨1,0⟩ ⟨218,-36⟩ ⟨0,0⟩ 2))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_112 : checkTwoVarTree true (-491520) (901120) (32768) (16384) (-950272) (229376) (32768) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitY2 t_111 t_112
private theorem c_113 : checkTwoVarTree true (-491520) (884736) (32768) (32768) (-950272) (229376) (32768) (32768) t_113 = true := combine_splitY2 (by decide) c_111 c_112
private def t_114 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨62,-12⟩ ⟨0,0⟩ ⟨0,1⟩ 3) (.leaf ⟨62,2⟩ ⟨0,0⟩ ⟨-1,0⟩ 2)) (.splitX3 (.leaf ⟨60,-18⟩ ⟨0,0⟩ ⟨0,1⟩ 3) (.leaf ⟨1,0⟩ ⟨138,0⟩ ⟨0,0⟩ 5)))
private theorem c_114 : checkTwoVarTree true (-442368) (868352) (16384) (16384) (-950272) (212992) (32768) (16384) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨64,-18⟩ ⟨-2,0⟩ ⟨1,1⟩ 3) (.splitX3 .skip (.leaf ⟨60,-4⟩ ⟨-2,0⟩ ⟨1,1⟩ 2))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨60,-40⟩ ⟨-2,0⟩ ⟨1,1⟩ 3) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨152,32⟩ ⟨13,-21⟩ 3))) (.leaf ⟨1,0⟩ ⟨152,60⟩ ⟨18,-15⟩ 3)) (.splitY3 (.splitY2 (.leaf ⟨60,-6⟩ ⟨-2,0⟩ ⟨1,1⟩ 4) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨180,60⟩ ⟨16,-19⟩ 2))) (.splitX3 .skip (.leaf ⟨30,-32⟩ ⟨-2,-1⟩ ⟨1,1⟩ 3)))))
private theorem c_115 : checkTwoVarTree true (-442368) (868352) (16384) (16384) (-966656) (245760) (16384) (16384) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := (.leaf ⟨62,2⟩ ⟨0,0⟩ ⟨-1,0⟩ 2)
private theorem c_116 : checkTwoVarTree true (-442368) (868352) (16384) (16384) (-933888) (245760) (16384) (16384) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := .splitX3 t_115 t_116
private theorem c_117 : checkTwoVarTree true (-442368) (868352) (16384) (16384) (-950272) (245760) (32768) (16384) t_117 = true := combine_splitX3 (by decide) c_115 c_116
private def t_118 : TwoVarTree := .splitY3 t_114 t_117
private theorem c_118 : checkTwoVarTree true (-442368) (868352) (16384) (16384) (-950272) (229376) (32768) (32768) t_118 = true := combine_splitY3 (by decide) c_114 c_117
private def t_119 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨64,-12⟩ ⟨0,0⟩ ⟨0,1⟩ 3) (.leaf ⟨63,1⟩ ⟨0,0⟩ ⟨-1,0⟩ 2)) (.splitX3 (.splitY2 .skip (.splitY3 (.leaf ⟨122,12⟩ ⟨-2,-2⟩ ⟨-1,2⟩ 7) (.splitX3 .skip (.leaf ⟨26,-38⟩ ⟨-2,-1⟩ ⟨1,1⟩ 2)))) (.leaf ⟨62,2⟩ ⟨0,0⟩ ⟨-1,0⟩ 3)))
private theorem c_119 : checkTwoVarTree true (-409600) (868352) (16384) (16384) (-950272) (229376) (32768) (32768) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := .splitX2 t_118 t_119
private theorem c_120 : checkTwoVarTree true (-425984) (868352) (32768) (16384) (-950272) (229376) (32768) (32768) t_120 = true := combine_splitX2 (by decide) c_118 c_119
private def t_121 : TwoVarTree := (.splitY3 (.leaf ⟨118,-26⟩ ⟨-4,-2⟩ ⟨1,2⟩ 3) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨158,48⟩ ⟨16,-12⟩ 3) (.leaf ⟨1,0⟩ ⟨122,0⟩ ⟨8,-11⟩ 3)) (.leaf ⟨1,0⟩ ⟨174,60⟩ ⟨15,-20⟩ 5)) (.leaf ⟨1,0⟩ ⟨196,-12⟩ ⟨0,0⟩ 3)))
private theorem c_121 : checkTwoVarTree true (-442368) (892928) (16384) (8192) (-950272) (229376) (32768) (32768) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨144,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨124,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨188,-48⟩ ⟨0,0⟩ 3)))
private theorem c_122 : checkTwoVarTree true (-442368) (909312) (16384) (8192) (-950272) (229376) (32768) (32768) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := .splitY2 t_121 t_122
private theorem c_123 : checkTwoVarTree true (-442368) (901120) (16384) (16384) (-950272) (229376) (32768) (32768) t_123 = true := combine_splitY2 (by decide) c_121 c_122
private def t_124 : TwoVarTree := (.splitX3 (.leaf ⟨62,-12⟩ ⟨0,0⟩ ⟨0,1⟩ 3) (.leaf ⟨1,0⟩ ⟨180,24⟩ ⟨0,0⟩ 3))
private theorem c_124 : checkTwoVarTree true (-409600) (892928) (16384) (8192) (-950272) (212992) (32768) (16384) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨120,16⟩ ⟨-2,-4⟩ ⟨-1,2⟩ 5) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨174,28⟩ ⟨10,-23⟩ 3))) (.leaf ⟨0,-1⟩ ⟨218,-54⟩ ⟨11,-37⟩ 2)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨104,2⟩ ⟨6,-10⟩ 3)) (.leaf ⟨0,-1⟩ ⟨208,-28⟩ ⟨14,-41⟩ 3)) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨130,0⟩ ⟨6,-11⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨126,0⟩ ⟨6,-12⟩ 3))))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_125 : checkTwoVarTree true (-409600) (892928) (16384) (8192) (-950272) (245760) (32768) (16384) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := .splitY3 t_124 t_125
private theorem c_126 : checkTwoVarTree true (-409600) (892928) (16384) (8192) (-950272) (229376) (32768) (32768) t_126 = true := combine_splitY3 (by decide) c_124 c_125
private def t_127 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨0,1⟩ 4) (.leaf ⟨1,0⟩ ⟨192,-16⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨140,0⟩ ⟨3,-12⟩ 8) (.splitY2 (.leaf ⟨1,0⟩ ⟨148,36⟩ ⟨12,-12⟩ 3) (.leaf ⟨1,0⟩ ⟨132,0⟩ ⟨6,-11⟩ 3))) (.leaf ⟨1,0⟩ ⟨178,-16⟩ ⟨0,0⟩ 3)))
private theorem c_127 : checkTwoVarTree true (-409600) (909312) (16384) (8192) (-950272) (229376) (32768) (32768) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := .splitY2 t_126 t_127
private theorem c_128 : checkTwoVarTree true (-409600) (901120) (16384) (16384) (-950272) (229376) (32768) (32768) t_128 = true := combine_splitY2 (by decide) c_126 c_127
private def t_129 : TwoVarTree := .splitX2 t_123 t_128
private theorem c_129 : checkTwoVarTree true (-425984) (901120) (32768) (16384) (-950272) (229376) (32768) (32768) t_129 = true := combine_splitX2 (by decide) c_123 c_128
private def t_130 : TwoVarTree := .splitY2 t_120 t_129
private theorem c_130 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (-950272) (229376) (32768) (32768) t_130 = true := combine_splitY2 (by decide) c_120 c_129
private def t_131 : TwoVarTree := .splitX2 t_113 t_130
private theorem c_131 : checkTwoVarTree true (-458752) (884736) (65536) (32768) (-950272) (229376) (32768) (32768) t_131 = true := combine_splitX2 (by decide) c_113 c_130
private def t_132 : TwoVarTree := .splitY2 t_104 t_131
private theorem c_132 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-950272) (229376) (32768) (32768) t_132 = true := combine_splitY2 (by decide) c_104 c_131
private def t_133 : TwoVarTree := .splitX3 t_97 t_132
private theorem c_133 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-983040) (229376) (65536) (32768) t_133 = true := combine_splitX3 (by decide) c_97 c_132
private def t_134 : TwoVarTree := .splitY3 t_62 t_133
private theorem c_134 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-983040) (196608) (65536) (65536) t_134 = true := combine_splitY3 (by decide) c_62 c_133
private def t_135 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨48,-8⟩ ⟨-1,-1⟩ ⟨0,1⟩ 3) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨88,0⟩ ⟨0,0⟩ 4)))) (.splitY3 (.leaf ⟨50,-6⟩ ⟨-1,-1⟩ ⟨0,1⟩ 3) .skip))) .skip))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨46,-8⟩ ⟨-1,-1⟩ ⟨0,1⟩ 3)) .skip) .skip)))) .skip)) (.splitY2 (.splitX2 (.leaf ⟨40,42⟩ ⟨0,-1⟩ ⟨-1,0⟩ 5) .skip) (.splitX2 (.leaf ⟨112,24⟩ ⟨0,0⟩ ⟨-1,1⟩ 5) (.splitY3 (.leaf ⟨128,24⟩ ⟨0,0⟩ ⟨-1,1⟩ 3) (.leaf ⟨104,52⟩ ⟨0,0⟩ ⟨-1,1⟩ 4)))))
private theorem c_135 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-983040) (163840) (65536) (32768) t_135 = true := by decide +kernel
private def t_136 : TwoVarTree := .skip
private theorem c_136 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-1015808) (229376) (32768) (32768) t_136 = true := by decide +kernel
private def t_137 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨46,-56⟩ ⟨-2,0⟩ ⟨1,1⟩ 2)) .skip) .skip)) .skip)
private theorem c_137 : checkTwoVarTree true (-327680) (819200) (65536) (32768) (-950272) (229376) (32768) (32768) t_137 = true := by decide +kernel
private def t_138 : TwoVarTree := (.splitX2 (.leaf ⟨44,-4⟩ ⟨-1,-1⟩ ⟨0,1⟩ 6) (.splitX3 .skip (.leaf ⟨64,0⟩ ⟨0,-1⟩ ⟨-1,0⟩ 2)))
private theorem c_138 : checkTwoVarTree true (-360448) (868352) (32768) (16384) (-950272) (212992) (32768) (16384) t_138 = true := by decide +kernel
private def t_139 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨64,-12⟩ ⟨0,0⟩ ⟨0,1⟩ 4) (.leaf ⟨63,1⟩ ⟨0,0⟩ ⟨-1,0⟩ 2)) (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨0,1⟩ 5) (.leaf ⟨1,0⟩ ⟨140,-16⟩ ⟨0,0⟩ 3))) (.splitX3 (.splitY2 (.leaf ⟨46,-2⟩ ⟨-1,-1⟩ ⟨0,1⟩ 3) (.splitX2 (.leaf ⟨64,-14⟩ ⟨-2,-1⟩ ⟨0,1⟩ 4) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨0,1⟩ 7))) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2)))
private theorem c_139 : checkTwoVarTree true (-360448) (901120) (32768) (16384) (-950272) (212992) (32768) (16384) t_139 = true := by decide +kernel
private def t_140 : TwoVarTree := .splitY2 t_138 t_139
private theorem c_140 : checkTwoVarTree true (-360448) (884736) (32768) (32768) (-950272) (212992) (32768) (16384) t_140 = true := combine_splitY2 (by decide) c_138 c_139
private def t_141 : TwoVarTree := (.splitX2 (.splitX3 .skip (.leaf ⟨62,2⟩ ⟨0,0⟩ ⟨-1,0⟩ 3)) (.splitX3 .skip (.leaf ⟨62,2⟩ ⟨0,0⟩ ⟨-1,0⟩ 3)))
private theorem c_141 : checkTwoVarTree true (-360448) (868352) (32768) (16384) (-950272) (245760) (32768) (16384) t_141 = true := by decide +kernel
private def t_142 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨132,32⟩ ⟨11,-10⟩ 4) .skip))) (.leaf ⟨62,2⟩ ⟨0,0⟩ ⟨-1,0⟩ 3))
private theorem c_142 : checkTwoVarTree true (-376832) (892928) (16384) (8192) (-950272) (245760) (32768) (16384) t_142 = true := by decide +kernel
private def t_143 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨128,30⟩ ⟨10,-8⟩ 4) (.leaf ⟨1,0⟩ ⟨142,28⟩ ⟨9,-11⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨124,36⟩ ⟨10,-10⟩ 3) (.leaf ⟨1,0⟩ ⟨124,40⟩ ⟨12,-10⟩ 4)) (.leaf ⟨0,-1⟩ ⟨210,-12⟩ ⟨13,-36⟩ 3))) (.leaf ⟨1,0⟩ ⟨196,24⟩ ⟨7,-7⟩ 4))
private theorem c_143 : checkTwoVarTree true (-376832) (909312) (16384) (8192) (-950272) (245760) (32768) (16384) t_143 = true := by decide +kernel
private def t_144 : TwoVarTree := .splitY2 t_142 t_143
private theorem c_144 : checkTwoVarTree true (-376832) (901120) (16384) (16384) (-950272) (245760) (32768) (16384) t_144 = true := combine_splitY2 (by decide) c_142 c_143
private def t_145 : TwoVarTree := (.splitY2 (.splitX3 .skip (.leaf ⟨62,2⟩ ⟨0,0⟩ ⟨-1,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨92,0⟩ ⟨0,0⟩ 3)) .skip) (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 5)) (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 4) .skip))) (.leaf ⟨62,2⟩ ⟨0,0⟩ ⟨-1,0⟩ 3)))
private theorem c_145 : checkTwoVarTree true (-344064) (901120) (16384) (16384) (-950272) (245760) (32768) (16384) t_145 = true := by decide +kernel
private def t_146 : TwoVarTree := .splitX2 t_144 t_145
private theorem c_146 : checkTwoVarTree true (-360448) (901120) (32768) (16384) (-950272) (245760) (32768) (16384) t_146 = true := combine_splitX2 (by decide) c_144 c_145
private def t_147 : TwoVarTree := .splitY2 t_141 t_146
private theorem c_147 : checkTwoVarTree true (-360448) (884736) (32768) (32768) (-950272) (245760) (32768) (16384) t_147 = true := combine_splitY2 (by decide) c_141 c_146
private def t_148 : TwoVarTree := .splitY3 t_140 t_147
private theorem c_148 : checkTwoVarTree true (-360448) (884736) (32768) (32768) (-950272) (229376) (32768) (32768) t_148 = true := combine_splitY3 (by decide) c_140 c_147
private def t_149 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨46,34⟩ ⟨0,-1⟩ ⟨-1,0⟩ 2)) .skip) .skip) (.splitY3 (.splitX2 (.splitX3 (.leaf ⟨50,4⟩ ⟨-1,-1⟩ ⟨0,1⟩ 4) (.leaf ⟨64,0⟩ ⟨0,-1⟩ ⟨-1,0⟩ 2)) (.splitX3 .skip (.leaf ⟨44,46⟩ ⟨0,-1⟩ ⟨-1,0⟩ 2))) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))))
private theorem c_149 : checkTwoVarTree true (-294912) (884736) (32768) (32768) (-950272) (229376) (32768) (32768) t_149 = true := by decide +kernel
private def t_150 : TwoVarTree := .splitX2 t_148 t_149
private theorem c_150 : checkTwoVarTree true (-327680) (884736) (65536) (32768) (-950272) (229376) (32768) (32768) t_150 = true := combine_splitX2 (by decide) c_148 c_149
private def t_151 : TwoVarTree := .splitY2 t_137 t_150
private theorem c_151 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-950272) (229376) (32768) (32768) t_151 = true := combine_splitY2 (by decide) c_137 c_150
private def t_152 : TwoVarTree := .splitX3 t_136 t_151
private theorem c_152 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-983040) (229376) (65536) (32768) t_152 = true := combine_splitX3 (by decide) c_136 c_151
private def t_153 : TwoVarTree := .splitY3 t_135 t_152
private theorem c_153 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-983040) (196608) (65536) (65536) t_153 = true := combine_splitY3 (by decide) c_135 c_152
private def t_154 : TwoVarTree := .splitX2 t_134 t_153
private theorem c_154 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-983040) (196608) (65536) (65536) t_154 = true := combine_splitX2 (by decide) c_134 c_153
private def t_155 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_155 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-851968) (196608) (65536) (65536) t_155 = true := by decide +kernel
private def t_156 : TwoVarTree := .splitX3 t_154 t_155
private theorem c_156 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-917504) (196608) (131072) (65536) t_156 = true := combine_splitX3 (by decide) c_154 c_155

def s3_tree_59 : TwoVarTree := t_156
theorem s3_cert_59 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-917504) (196608) (131072) (65536) s3_tree_59 = true := c_156

end DualSmale
