import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_0 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (589824) (589824) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)))
private theorem c_1 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (720896) (557056) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 8)) (.splitX2 .skip (.splitY2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY3 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨20,-25⟩ 4) (.splitX3 (.leaf ⟨62,61⟩ ⟨0,0⟩ ⟨128,-16⟩ 2) (.leaf ⟨17,27⟩ ⟨0,0⟩ ⟨64,10⟩ 3)))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 .skip (.splitY3 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨20,-25⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨77,-102⟩ 4)))))))
private theorem c_2 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (720896) (557056) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_3 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (688128) (557056) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_4 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (753664) (540672) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨63,76⟩ ⟨0,0⟩ ⟨134,0⟩ 2) (.leaf ⟨48,1⟩ ⟨0,0⟩ ⟨60,-66⟩ 3)) (.splitX3 (.leaf ⟨32,38⟩ ⟨0,0⟩ ⟨69,0⟩ 2) (.leaf ⟨96,4⟩ ⟨0,0⟩ ⟨125,-131⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨45,69⟩ ⟨0,0⟩ ⟨128,10⟩ 3) (.leaf ⟨80,-2⟩ ⟨0,0⟩ ⟨109,-131⟩ 3)) (.splitX3 (.leaf ⟨96,0⟩ ⟨0,0⟩ ⟨97,-119⟩ 3) (.leaf ⟨22,27⟩ ⟨0,0⟩ ⟨76,4⟩ 3))))
private theorem c_5 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (753664) (573440) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (753664) (557056) (32768) (32768) t_6 = true := combine_splitY3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitX3 t_3 t_6
private theorem c_7 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (720896) (557056) (65536) (32768) t_7 = true := combine_splitX3 (by decide) c_3 c_6
private def t_8 : TwoVarTree := .splitX2 t_2 t_7
private theorem c_8 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (720896) (557056) (65536) (32768) t_8 = true := combine_splitX2 (by decide) c_2 c_7
private def t_9 : TwoVarTree := .splitY2 t_1 t_8
private theorem c_9 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (720896) (557056) (65536) (32768) t_9 = true := combine_splitY2 (by decide) c_1 c_8
private def t_10 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))))
private theorem c_10 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (688128) (622592) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨112,8⟩ ⟨0,0⟩ ⟨81,-108⟩ 3) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨31,-40⟩ 3)) (.splitX3 (.leaf ⟨114,12⟩ ⟨0,0⟩ ⟨88,-107⟩ 3) (.leaf ⟨96,2⟩ ⟨0,0⟩ ⟨94,-119⟩ 3)))
private theorem c_11 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (753664) (606208) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨65,74⟩ ⟨0,0⟩ ⟨128,-24⟩ 2) (.leaf ⟨96,12⟩ ⟨0,0⟩ ⟨118,-119⟩ 3))) (.splitX2 .skip (.splitX3 (.leaf ⟨51,75⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨32,2⟩ ⟨0,0⟩ ⟨38,-45⟩ 3)))) (.splitX3 (.leaf ⟨112,8⟩ ⟨0,0⟩ ⟨95,-123⟩ 3) (.leaf ⟨96,0⟩ ⟨0,0⟩ ⟨107,-135⟩ 4)))
private theorem c_12 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (753664) (606208) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (753664) (606208) (32768) (16384) t_13 = true := combine_splitY2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨20,25⟩ ⟨0,0⟩ ⟨48,-8⟩ 5) (.leaf ⟨104,2⟩ ⟨0,0⟩ ⟨113,-157⟩ 7)) (.splitX3 (.leaf ⟨46,83⟩ ⟨0,0⟩ ⟨144,0⟩ 5) (.leaf ⟨96,8⟩ ⟨0,0⟩ ⟨115,-136⟩ 7))) (.splitX2 (.splitX3 (.leaf ⟨40,85⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨17,28⟩ ⟨0,0⟩ ⟨64,0⟩ 5)) (.splitX3 (.leaf ⟨42,85⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨35,56⟩ ⟨0,0⟩ ⟨128,0⟩ 5))))
private theorem c_14 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (753664) (638976) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (753664) (622592) (32768) (32768) t_15 = true := combine_splitY3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitX3 t_10 t_15
private theorem c_16 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (720896) (622592) (65536) (32768) t_16 = true := combine_splitX3 (by decide) c_10 c_15
private def t_17 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))))
private theorem c_17 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (688128) (622592) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨60,87⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨52,75⟩ ⟨0,0⟩ ⟨144,8⟩ 3)) .skip) (.splitX2 (.splitX3 (.leaf ⟨54,75⟩ ⟨0,0⟩ ⟨128,-4⟩ 3) (.leaf ⟨23,33⟩ ⟨0,0⟩ ⟨72,2⟩ 4)) (.splitX3 (.leaf ⟨112,8⟩ ⟨0,0⟩ ⟨99,-121⟩ 3) .skip))) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨48,83⟩ ⟨0,0⟩ ⟨144,4⟩ 4) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨96,22⟩ ⟨0,0⟩ ⟨117,-123⟩ 7) (.leaf ⟨36,55⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) .skip)))
private theorem c_18 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (753664) (622592) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (720896) (622592) (65536) (32768) t_19 = true := combine_splitX3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitX2 t_16 t_19
private theorem c_20 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (720896) (622592) (65536) (32768) t_20 = true := combine_splitX2 (by decide) c_16 c_19
private def t_21 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨29,-38⟩ 1) (.leaf ⟨69,97⟩ ⟨0,0⟩ ⟨144,0⟩ 3)) (.splitX3 (.leaf ⟨112,-12⟩ ⟨0,0⟩ ⟨56,-117⟩ 3) (.leaf ⟨48,8⟩ ⟨0,0⟩ ⟨47,-56⟩ 4))))
private theorem c_21 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (688128) (622592) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX2 .skip (.splitX3 (.leaf ⟨-1,0⟩ ⟨61,-3⟩ ⟨0,0⟩ 2) (.leaf ⟨68,75⟩ ⟨0,0⟩ ⟨136,-20⟩ 3))) (.splitX3 (.leaf ⟨65,94⟩ ⟨0,0⟩ ⟨144,-12⟩ 3) (.leaf ⟨25,75⟩ ⟨0,0⟩ ⟨128,26⟩ 4))) (.splitX2 .skip (.splitY3 (.splitY2 (.leaf ⟨-1,-1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) .skip) (.splitX3 (.leaf ⟨112,2⟩ ⟨0,0⟩ ⟨73,-131⟩ 3) (.leaf ⟨96,0⟩ ⟨0,0⟩ ⟨91,-144⟩ 4))))))
private theorem c_22 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (688128) (622592) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (688128) (622592) (32768) (32768) t_23 = true := combine_splitY2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨8,19⟩ ⟨0,0⟩ ⟨32,6⟩ 3) (.leaf ⟨80,-4⟩ ⟨0,0⟩ ⟨93,-134⟩ 4))) (.splitX2 .skip (.splitX3 (.leaf ⟨96,4⟩ ⟨0,0⟩ ⟨105,-138⟩ 4) (.leafQ3 3))))
private theorem c_24 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (753664) (606208) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨96,10⟩ ⟨0,0⟩ ⟨117,-144⟩ 3) (.leaf ⟨41,59⟩ ⟨0,0⟩ ⟨152,8⟩ 3)) (.leafQ3 3))) (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨15,28⟩ ⟨0,0⟩ ⟨70,8⟩ 3) (.leaf ⟨20,36⟩ ⟨1,0⟩ ⟨192,28⟩ 5)) (.leafQ3 3))))
private theorem c_25 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (753664) (638976) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (753664) (622592) (32768) (32768) t_26 = true := combine_splitY3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitX3 t_23 t_26
private theorem c_27 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (720896) (622592) (65536) (32768) t_27 = true := combine_splitX3 (by decide) c_23 c_26
private def t_28 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_28 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (688128) (606208) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨63,91⟩ ⟨0,0⟩ ⟨128,-8⟩ 3) (.leaf ⟨96,0⟩ ⟨0,0⟩ ⟨71,-127⟩ 4)) (.splitX3 (.leaf ⟨69,86⟩ ⟨0,0⟩ ⟨128,-18⟩ 3) (.leaf ⟨96,0⟩ ⟨0,0⟩ ⟨77,-126⟩ 5))) (.splitX2 (.splitX3 (.leaf ⟨29,53⟩ ⟨0,0⟩ ⟨80,0⟩ 4) (.leaf ⟨96,-2⟩ ⟨0,0⟩ ⟨84,-143⟩ 8)) (.splitX3 (.leaf ⟨112,4⟩ ⟨0,0⟩ ⟨77,-129⟩ 4) (.leaf ⟨57,76⟩ ⟨0,0⟩ ⟨128,0⟩ 3))))
private theorem c_29 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (688128) (638976) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY3 t_28 t_29
private theorem c_30 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (688128) (622592) (32768) (32768) t_30 = true := combine_splitY3 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨15,38⟩ ⟨0,0⟩ ⟨64,12⟩ 3) (.leaf ⟨36,51⟩ ⟨0,0⟩ ⟨128,6⟩ 4)) (.splitX3 (.leaf ⟨31,76⟩ ⟨0,0⟩ ⟨128,32⟩ 3) (.leaf ⟨20,-1⟩ ⟨0,0⟩ ⟨25,-33⟩ 4))) (.splitX2 (.splitX3 (.leaf ⟨96,6⟩ ⟨0,0⟩ ⟨111,-137⟩ 4) (.leafQ3 3)) (.splitX3 (.leaf ⟨50,47⟩ ⟨0,0⟩ ⟨124,-30⟩ 4) (.leafQ3 3))))
private theorem c_31 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (753664) (606208) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨70,-107⟩ 2) (.leafQ3 3)) (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨36,-53⟩ 2) .skip)) (.splitX2 (.splitX3 (.leaf ⟨29,57⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.leafQ3 3)) (.splitX3 (.leaf ⟨30,57⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leafQ3 3))))
private theorem c_32 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (753664) (638976) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY3 t_31 t_32
private theorem c_33 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (753664) (622592) (32768) (32768) t_33 = true := combine_splitY3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitX3 t_30 t_33
private theorem c_34 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (720896) (622592) (65536) (32768) t_34 = true := combine_splitX3 (by decide) c_30 c_33
private def t_35 : TwoVarTree := .splitX2 t_27 t_34
private theorem c_35 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (720896) (622592) (65536) (32768) t_35 = true := combine_splitX2 (by decide) c_27 c_34
private def t_36 : TwoVarTree := .splitY2 t_20 t_35
private theorem c_36 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (720896) (622592) (65536) (32768) t_36 = true := combine_splitY2 (by decide) c_20 c_35
private def t_37 : TwoVarTree := .splitY3 t_9 t_36
private theorem c_37 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (720896) (589824) (65536) (65536) t_37 = true := combine_splitY3 (by decide) c_9 c_36
private def t_38 : TwoVarTree := .splitX3 t_0 t_37
private theorem c_38 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (655360) (589824) (131072) (65536) t_38 = true := combine_splitX3 (by decide) c_0 c_37

def s3_tree_38 : TwoVarTree := t_38
theorem s3_cert_38 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (655360) (589824) (131072) (65536) s3_tree_38 = true := c_38

end DualSmale
