import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38680 : Forces 13 101 9 [1,0,0,0,7,0,3,0,5,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step141735 : Forces 13 101 11 [1,8,0,0,7,0,3,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step219619 : Forces 13 101 12 [1,8,10,0,7,0,3,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step219620 : Forces 13 101 12 [1,8,10,11,7,0,3,0,5,0,4,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step219621 : Forces 13 101 12 [1,8,10,0,7,11,3,0,5,0,4,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step219622 : Forces 13 101 12 [1,8,10,0,7,0,3,11,5,0,4,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step219623 : Forces 13 101 12 [1,8,10,0,7,0,3,0,5,11,4,2] [] Required := by
  refine priced 10 [(1,p 0x264a0e3c731458a41842082102),(2,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step141736 : Forces 13 101 11 [1,8,10,0,7,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step219619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step219620⟩, True.intro⟩, step219621⟩, True.intro⟩, step219622⟩, True.intro⟩, step219623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219624 : Forces 13 101 12 [1,8,0,10,7,0,3,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step312767 : Forces 13 101 13 [1,8,11,10,7,0,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step312768 : Forces 13 101 13 [1,8,11,10,7,12,3,0,5,0,4,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step312769 : Forces 13 101 13 [1,8,11,10,7,0,3,12,5,0,4,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step312770 : Forces 13 101 13 [1,8,11,10,7,0,3,0,5,12,4,2] [] Required := by
  refine collision 2 4 8 11 21 ?_
  decide +kernel

theorem step219625 : Forces 13 101 12 [1,8,11,10,7,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312768⟩, True.intro⟩, step312769⟩, True.intro⟩, step312770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312771 : Forces 13 101 13 [1,8,0,10,7,11,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step312772 : Forces 13 101 13 [1,8,12,10,7,11,3,0,5,0,4,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step312773 : Forces 13 101 13 [1,8,0,10,7,11,3,12,5,0,4,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step312774 : Forces 13 101 13 [1,8,0,10,7,11,3,0,5,12,4,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step219626 : Forces 13 101 12 [1,8,0,10,7,11,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312773⟩, True.intro⟩, step312774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219627 : Forces 13 101 12 [1,8,0,10,7,0,3,11,5,0,4,2] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520628e4c931441883c518828c2),(416,p 0xc98a48c520628e4c8314418834518828c2),(1250,p 0x18c6)] ?_
  decide +kernel

theorem step219628 : Forces 13 101 12 [1,8,0,10,7,0,3,0,5,11,4,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step141737 : Forces 13 101 11 [1,8,0,10,7,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step219624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219625⟩, True.intro⟩, True.intro⟩, step219626⟩, True.intro⟩, step219627⟩, True.intro⟩, step219628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219629 : Forces 13 101 12 [1,8,0,0,7,10,3,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step219630 : Forces 13 101 12 [1,8,11,0,7,10,3,0,5,0,4,2] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step312775 : Forces 13 101 13 [1,8,0,11,7,10,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step312776 : Forces 13 101 13 [1,8,12,11,7,10,3,0,5,0,4,2] [] Required := by
  refine collision 1 3 4 7 20 ?_
  decide +kernel

theorem step312777 : Forces 13 101 13 [1,8,0,11,7,10,3,12,5,0,4,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step312778 : Forces 13 101 13 [1,8,0,11,7,10,3,0,5,12,4,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step219631 : Forces 13 101 12 [1,8,0,11,7,10,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312777⟩, True.intro⟩, step312778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219632 : Forces 13 101 12 [1,8,0,0,7,10,3,11,5,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x64c5246290314714a3113c518828c2)] ?_
  decide +kernel

theorem step219633 : Forces 13 101 12 [1,8,0,0,7,10,3,0,5,11,4,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step141738 : Forces 13 101 11 [1,8,0,0,7,10,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step219629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219630⟩, step219631⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219632⟩, True.intro⟩, step219633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141739 : Forces 13 101 11 [1,8,0,0,7,0,3,10,5,0,4,2] [] Required := by
  refine priced 33 [(1,p 0x19314918a40c51c99262913c518828c2),(1,p 0x19314918a40c51c992628f2c518828c2),(1,p 0x19314916a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step141740 : Forces 13 101 11 [1,8,0,0,7,0,3,0,5,10,4,2] [] Required := by
  refine priced 10000 [(441,p 0x64c41c890628f2c518828c2),(1471,p 0x4c841c78e628b24318818c2),(147,p 0x890838f1cc51618c6),(882,p 0x2108)] ?_
  decide +kernel

theorem step81085 : Forces 13 101 10 [1,8,0,0,7,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step141735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141736⟩, step141737⟩, True.intro⟩, step141738⟩, True.intro⟩, step141739⟩, True.intro⟩, step141740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38681 : Forces 13 101 9 [1,8,0,0,7,0,3,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step81085
  decide +kernel

theorem step81086 : Forces 13 101 10 [1,0,8,0,7,0,3,0,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step219634 : Forces 13 101 12 [1,9,8,0,7,0,3,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step219635 : Forces 13 101 12 [1,9,8,11,7,0,3,0,5,0,4,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step219636 : Forces 13 101 12 [1,9,8,0,7,11,3,0,5,0,4,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step219637 : Forces 13 101 12 [1,9,8,0,7,0,3,11,5,0,4,2] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520628e4c931488e41852082902),(416,p 0xc98a48c520628e4c931478c41852082902)] ?_
  decide +kernel

theorem step219638 : Forces 13 101 12 [1,9,8,0,7,0,3,0,5,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step141741 : Forces 13 101 11 [1,9,8,0,7,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step219634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step219635⟩, True.intro⟩, step219636⟩, True.intro⟩, step219637⟩, True.intro⟩, step219638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81087 : Forces 13 101 10 [1,9,8,0,7,0,3,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step141741
  decide +kernel

theorem step141742 : Forces 13 101 11 [1,0,8,9,7,0,3,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step312779 : Forces 13 101 13 [1,10,8,9,7,0,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step312780 : Forces 13 101 13 [1,10,8,9,7,12,3,0,5,0,4,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step312781 : Forces 13 101 13 [1,10,8,9,7,0,3,12,5,0,4,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step312782 : Forces 13 101 13 [1,10,8,9,7,0,3,0,5,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step219639 : Forces 13 101 12 [1,10,8,9,7,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312780⟩, True.intro⟩, step312781⟩, True.intro⟩, step312782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141743 : Forces 13 101 11 [1,10,8,9,7,0,3,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step219639
  decide +kernel

theorem step141744 : Forces 13 101 11 [1,0,8,9,7,10,3,0,5,0,4,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step141745 : Forces 13 101 11 [1,0,8,9,7,0,3,10,5,0,4,2] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520628e4c931441881cc3162882),(208,p 0x64c5246290314726418a1cc4162882)] ?_
  decide +kernel

theorem step141746 : Forces 13 101 11 [1,0,8,9,7,0,3,0,5,10,4,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step81088 : Forces 13 101 10 [1,0,8,9,7,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step141742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141743⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141744⟩, True.intro⟩, step141745⟩, True.intro⟩, step141746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141747 : Forces 13 101 11 [1,0,8,0,7,9,3,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step141748 : Forces 13 101 11 [1,10,8,0,7,9,3,0,5,0,4,2] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step141749 : Forces 13 101 11 [1,0,8,10,7,9,3,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step141750 : Forces 13 101 11 [1,0,8,0,7,9,3,10,5,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0xc98a48f1483122082),(834,p 0xc98a48d10830e1882)] ?_
  decide +kernel

theorem step141751 : Forces 13 101 11 [1,0,8,0,7,9,3,0,5,10,4,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step81089 : Forces 13 101 10 [1,0,8,0,7,9,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step141747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141748⟩, True.intro⟩, step141749⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141750⟩, True.intro⟩, step141751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81090 : Forces 13 101 10 [1,0,8,0,7,0,3,9,5,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c99262911483162882),(417,p 0x398c10840a1082),(417,p 0x10840a1082),(416,p 0xa1082)] ?_
  decide +kernel

theorem step81091 : Forces 13 101 10 [1,0,8,0,7,0,3,0,5,9,4,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step38682 : Forces 13 101 9 [1,0,8,0,7,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step81086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step81087⟩, True.intro⟩, step81088⟩, True.intro⟩, step81089⟩, True.intro⟩, step81090⟩, True.intro⟩, step81091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81092 : Forces 13 101 10 [1,0,0,8,7,0,3,0,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step219640 : Forces 13 101 12 [1,9,0,8,7,0,3,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step312783 : Forces 13 101 13 [1,9,11,8,7,0,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step312784 : Forces 13 101 13 [1,9,11,8,7,12,3,0,5,0,4,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step312785 : Forces 13 101 13 [1,9,11,8,7,0,3,12,5,0,4,2] [] Required := by
  refine collision 1 3 6 9 20 ?_
  decide +kernel

theorem step312786 : Forces 13 101 13 [1,9,11,8,7,0,3,0,5,12,4,2] [] Required := by
  refine collision 0 3 8 11 21 ?_
  decide +kernel

theorem step219641 : Forces 13 101 12 [1,9,11,8,7,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312784⟩, True.intro⟩, step312785⟩, True.intro⟩, step312786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312787 : Forces 13 101 13 [1,9,0,8,7,11,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step312788 : Forces 13 101 13 [1,9,12,8,7,11,3,0,5,0,4,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step312789 : Forces 13 101 13 [1,9,0,8,7,11,3,12,5,0,4,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step312790 : Forces 13 101 13 [1,9,0,8,7,11,3,0,5,12,4,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step219642 : Forces 13 101 12 [1,9,0,8,7,11,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312789⟩, True.intro⟩, step312790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219643 : Forces 13 101 12 [1,9,0,8,7,0,3,11,5,0,4,2] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520628e4c931441883c518828c2),(416,p 0xc98a48c520628e4c8314418834518828c2),(1250,p 0x18c6)] ?_
  decide +kernel

theorem step219644 : Forces 13 101 12 [1,9,0,8,7,0,3,0,5,11,4,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step141752 : Forces 13 101 11 [1,9,0,8,7,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step219640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219641⟩, True.intro⟩, True.intro⟩, step219642⟩, True.intro⟩, step219643⟩, True.intro⟩, step219644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81093 : Forces 13 101 10 [1,9,0,8,7,0,3,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step141752
  decide +kernel

theorem step81094 : Forces 13 101 10 [1,0,9,8,7,0,3,0,5,0,4,2] [] Required := by
  refine priced 10003 [(417,p 0x19314932620e4c931439881cc3162882),(833,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step81095 : Forces 13 101 10 [1,0,0,8,7,9,3,0,5,0,4,2] [] Required := by
  refine priced 13 [(1,p 0xc98a49525071283084145922082),(1,p 0x64c52499283884184922082)] ?_
  decide +kernel

theorem step81096 : Forces 13 101 10 [1,0,0,8,7,0,3,9,5,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c99262883105962882),(417,p 0x731838a1082),(833,p 0x38a1082)] ?_
  decide +kernel

theorem step81097 : Forces 13 101 10 [1,0,0,8,7,0,3,0,5,9,4,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step38683 : Forces 13 101 9 [1,0,0,8,7,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step81092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step81093⟩, step81094⟩, True.intro⟩, True.intro⟩, step81095⟩, True.intro⟩, step81096⟩, True.intro⟩, step81097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81098 : Forces 13 101 10 [1,0,0,0,7,8,3,0,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step312791 : Forces 13 101 13 [1,9,0,0,7,8,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step383532 : Forces 13 101 14 [1,9,12,0,7,8,3,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step421782 : Forces 13 101 15 [1,9,12,13,7,8,3,0,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step421783 : Forces 13 101 15 [1,9,12,13,7,8,3,14,5,0,4,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step421784 : Forces 13 101 15 [1,9,12,13,7,8,3,0,5,14,4,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step383533 : Forces 13 101 14 [1,9,12,13,7,8,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step421782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421783⟩, True.intro⟩, step421784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383534 : Forces 13 101 14 [1,9,12,0,7,8,3,13,5,0,4,2] [] Required := by
  refine collision 4 7 7 9 18 ?_
  decide +kernel

theorem step383535 : Forces 13 101 14 [1,9,12,0,7,8,3,0,5,13,4,2] [] Required := by
  refine collision 0 3 8 11 22 ?_
  decide +kernel

theorem step312792 : Forces 13 101 13 [1,9,12,0,7,8,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step383532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383533⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383534⟩, True.intro⟩, step383535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312793 : Forces 13 101 13 [1,9,0,12,7,8,3,0,5,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a2c418820c2),(834,p 0x3262924c941c420c2c318818c2)] ?_
  decide +kernel

theorem step312794 : Forces 13 101 13 [1,9,0,0,7,8,3,12,5,0,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step312795 : Forces 13 101 13 [1,9,0,0,7,8,3,0,5,12,4,2] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step219645 : Forces 13 101 12 [1,9,0,0,7,8,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312792⟩, step312793⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312794⟩, True.intro⟩, step312795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141753 : Forces 13 101 11 [1,9,0,0,7,8,3,0,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step219645
  decide +kernel

theorem step81099 : Forces 13 101 10 [1,9,0,0,7,8,3,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step141753
  decide +kernel

theorem step141754 : Forces 13 101 11 [1,0,9,0,7,8,3,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step141755 : Forces 13 101 11 [1,10,9,0,7,8,3,0,5,0,4,2] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step141756 : Forces 13 101 11 [1,0,9,10,7,8,3,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step141757 : Forces 13 101 11 [1,0,9,0,7,8,3,10,5,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step141758 : Forces 13 101 11 [1,0,9,0,7,8,3,0,5,10,4,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step81100 : Forces 13 101 10 [1,0,9,0,7,8,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step141754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141755⟩, True.intro⟩, step141756⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141757⟩, True.intro⟩, step141758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81101 : Forces 13 101 10 [1,0,0,9,7,8,3,0,5,0,4,2] [] Required := by
  refine priced 13 [(1,p 0xc98a49525071283084145922082),(1,p 0x64c52499283884184922082)] ?_
  decide +kernel

theorem step81102 : Forces 13 101 10 [1,0,0,0,7,8,3,9,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629231481e5962882),(1,p 0x1931491a4922082),(1,p 0x314a1638e1882)] ?_
  decide +kernel

theorem step81103 : Forces 13 101 10 [1,0,0,0,7,8,3,0,5,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step38684 : Forces 13 101 9 [1,0,0,0,7,8,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step81098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step81099⟩, step81100⟩, step81101⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81102⟩, True.intro⟩, step81103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38685 : Forces 13 101 9 [1,0,0,0,7,0,3,8,5,0,4,2] [] Required := by
  refine priced 9997 [(98,p 0x326292314818a39930c52689e3882),(686,p 0x326292314818a39324c51e6962882),(1569,p 0x38a1082)] ?_
  decide +kernel

theorem step38686 : Forces 13 101 9 [1,0,0,0,7,0,3,0,5,8,4,2] [] Required := by
  refine priced 10004 [(313,p 0xc98839120c51e5962882),(625,p 0x992838f1cc51e58e1882),(312,p 0x992838f1cc51658e1882),(625,p 0x992838f1cc51648e1882)] ?_
  decide +kernel

theorem step17390 : Forces 13 101 8 [1,0,0,0,7,0,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step38680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38681⟩, step38682⟩, step38683⟩, True.intro⟩, step38684⟩, True.intro⟩, step38685⟩, True.intro⟩, step38686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38687 : Forces 13 101 9 [1,0,0,0,0,7,3,0,5,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92838941889e5962882),(1,p 0x64c524992838841879a4922082),(1,p 0x62944c841c69638e1882)] ?_
  decide +kernel

theorem step219646 : Forces 13 101 12 [1,8,0,0,0,7,3,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step312796 : Forces 13 101 13 [1,8,11,0,0,7,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step383536 : Forces 13 101 14 [1,8,11,12,0,7,3,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step383537 : Forces 13 101 14 [1,8,11,12,13,7,3,0,5,0,4,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step383538 : Forces 13 101 14 [1,8,11,12,0,7,3,13,5,0,4,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step383539 : Forces 13 101 14 [1,8,11,12,0,7,3,0,5,13,4,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step312797 : Forces 13 101 13 [1,8,11,12,0,7,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step383536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383537⟩, True.intro⟩, True.intro⟩, step383538⟩, True.intro⟩, step383539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312798 : Forces 13 101 13 [1,8,11,0,12,7,3,0,5,0,4,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step312799 : Forces 13 101 13 [1,8,11,0,0,7,3,12,5,0,4,2] [] Required := by
  refine collision 0 3 6 9 20 ?_
  decide +kernel

theorem step312800 : Forces 13 101 13 [1,8,11,0,0,7,3,0,5,12,4,2] [] Required := by
  refine priced 5 [(1,p 0x264a0e21061e58841842082102)] ?_
  decide +kernel

theorem step219647 : Forces 13 101 12 [1,8,11,0,0,7,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312797⟩, step312798⟩, True.intro⟩, True.intro⟩, step312799⟩, True.intro⟩, step312800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312801 : Forces 13 101 13 [1,8,0,11,0,7,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step383540 : Forces 13 101 14 [1,8,12,11,0,7,3,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step383541 : Forces 13 101 14 [1,8,12,11,13,7,3,0,5,0,4,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step383542 : Forces 13 101 14 [1,8,12,11,0,7,3,13,5,0,4,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step383543 : Forces 13 101 14 [1,8,12,11,0,7,3,0,5,13,4,2] [] Required := by
  refine priced 5 [(1,p 0x264a0e21061e3148)] ?_
  decide +kernel

theorem step312802 : Forces 13 101 13 [1,8,12,11,0,7,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step383540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383541⟩, True.intro⟩, True.intro⟩, step383542⟩, True.intro⟩, step383543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383544 : Forces 13 101 14 [1,8,0,11,12,7,3,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step383545 : Forces 13 101 14 [1,8,13,11,12,7,3,0,5,0,4,2] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step383546 : Forces 13 101 14 [1,8,0,11,12,7,3,13,5,0,4,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step383547 : Forces 13 101 14 [1,8,0,11,12,7,3,0,5,13,4,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step312803 : Forces 13 101 13 [1,8,0,11,12,7,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step383544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383546⟩, True.intro⟩, step383547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312804 : Forces 13 101 13 [1,8,0,11,0,7,3,12,5,0,4,2] [] Required := by
  refine priced 9996 [(370,p 0xc98a48c520628e31462649483c618830c2),(741,p 0x1931491e314824418820c2)] ?_
  decide +kernel

theorem step312805 : Forces 13 101 13 [1,8,0,11,0,7,3,0,5,12,4,2] [] Required := by
  refine priced 10 [(1,p 0x264a0e21061e314824418820c2),(1,p 0x264a0e21061e294824318818c2)] ?_
  decide +kernel

theorem step219648 : Forces 13 101 12 [1,8,0,11,0,7,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312802⟩, True.intro⟩, step312803⟩, True.intro⟩, True.intro⟩, step312804⟩, True.intro⟩, step312805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312806 : Forces 13 101 13 [1,8,0,0,11,7,3,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step312807 : Forces 13 101 13 [1,8,12,0,11,7,3,0,5,0,4,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step383548 : Forces 13 101 14 [1,8,0,12,11,7,3,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step383549 : Forces 13 101 14 [1,8,13,12,11,7,3,0,5,0,4,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step383550 : Forces 13 101 14 [1,8,0,12,11,7,3,13,5,0,4,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step383551 : Forces 13 101 14 [1,8,0,12,11,7,3,0,5,13,4,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step312808 : Forces 13 101 13 [1,8,0,12,11,7,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step383548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383550⟩, True.intro⟩, step383551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312809 : Forces 13 101 13 [1,8,0,0,11,7,3,12,5,0,4,2] [] Required := by
  refine priced 10005 [(536,p 0xc98a48c520628e314614a2933c718838c2),(357,p 0xc94a4891c318818c2)] ?_
  decide +kernel

theorem step312810 : Forces 13 101 13 [1,8,0,0,11,7,3,0,5,12,4,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step219649 : Forces 13 101 12 [1,8,0,0,11,7,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step312806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312807⟩, step312808⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312809⟩, True.intro⟩, step312810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219650 : Forces 13 101 12 [1,8,0,0,0,7,3,11,5,0,4,2] [] Required := by
  refine priced 9997 [(588,p 0xc98a48c5205a8e4cf2c418820c2),(588,p 0x3262923cd24418820c2),(1765,p 0x59218c6)] ?_
  decide +kernel

theorem step219651 : Forces 13 101 12 [1,8,0,0,0,7,3,0,5,11,4,2] [] Required := by
  refine priced 11 [(1,p 0x4c941c420c3cd24418820c2),(1,p 0x4c941c420c3cb24318818c2),(1,p 0x842069218c6)] ?_
  decide +kernel

theorem step141759 : Forces 13 101 11 [1,8,0,0,0,7,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step219646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219647⟩, step219648⟩, step219649⟩, True.intro⟩, True.intro⟩, step219650⟩, True.intro⟩, step219651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81104 : Forces 13 101 10 [1,8,0,0,0,7,3,0,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step141759
  decide +kernel

theorem step38688 : Forces 13 101 9 [1,8,0,0,0,7,3,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step81104
  decide +kernel

theorem step81105 : Forces 13 101 10 [1,0,8,0,0,7,3,0,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step81106 : Forces 13 101 10 [1,9,8,0,0,7,3,0,5,0,4,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step81107 : Forces 13 101 10 [1,0,8,9,0,7,3,0,5,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e394818a3122082),(1,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step219652 : Forces 13 101 12 [1,0,8,0,9,7,3,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step219653 : Forces 13 101 12 [1,11,8,0,9,7,3,0,5,0,4,2] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step219654 : Forces 13 101 12 [1,0,8,11,9,7,3,0,5,0,4,2] [] Required := by
  refine collision 2 4 4 7 19 ?_
  decide +kernel

theorem step219655 : Forces 13 101 12 [1,0,8,0,9,7,3,11,5,0,4,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step219656 : Forces 13 101 12 [1,0,8,0,9,7,3,0,5,11,4,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step141760 : Forces 13 101 11 [1,0,8,0,9,7,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step219652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step219653⟩, True.intro⟩, step219654⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219655⟩, True.intro⟩, step219656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81108 : Forces 13 101 10 [1,0,8,0,9,7,3,0,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step141760
  decide +kernel

theorem step81109 : Forces 13 101 10 [1,0,8,0,0,7,3,9,5,0,4,2] [] Required := by
  refine priced 9997 [(769,p 0xc98a48c520628e4cf1883162882),(769,p 0x52942c910830e1882)] ?_
  decide +kernel

theorem step81110 : Forces 13 101 10 [1,0,8,0,0,7,3,0,5,9,4,2] [] Required := by
  refine priced 10005 [(152,p 0x64c41c5a0c4cf1c83122082),(909,p 0x4c941c420c3cd1083122082),(757,p 0x4c841c420c3cd10830e1882)] ?_
  decide +kernel

theorem step38689 : Forces 13 101 9 [1,0,8,0,0,7,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step81105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step81106⟩, True.intro⟩, step81107⟩, step81108⟩, True.intro⟩, True.intro⟩, step81109⟩, True.intro⟩, step81110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38690 : Forces 13 101 9 [1,0,0,8,0,7,3,0,5,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c72904922082)] ?_
  decide +kernel

theorem step81111 : Forces 13 101 10 [1,0,0,0,8,7,3,0,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step81112 : Forces 13 101 10 [1,9,0,0,8,7,3,0,5,0,4,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step219657 : Forces 13 101 12 [1,0,9,0,8,7,3,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step383552 : Forces 13 101 14 [1,11,9,0,8,7,3,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step383553 : Forces 13 101 14 [1,11,9,13,8,7,3,0,5,0,4,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step383554 : Forces 13 101 14 [1,11,9,0,8,7,3,13,5,0,4,2] [] Required := by
  refine collision 4 7 7 9 18 ?_
  decide +kernel

theorem step383555 : Forces 13 101 14 [1,11,9,0,8,7,3,0,5,13,4,2] [] Required := by
  refine collision 4 7 8 10 18 ?_
  decide +kernel

theorem step312811 : Forces 13 101 13 [1,11,9,0,8,7,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step383552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383553⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383554⟩, True.intro⟩, step383555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219658 : Forces 13 101 12 [1,11,9,0,8,7,3,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step312811
  decide +kernel

theorem step219659 : Forces 13 101 12 [1,0,9,11,8,7,3,0,5,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x193149264a0e2106122082),(1,p 0x192949264a0e21060e1882)] ?_
  decide +kernel

theorem step219660 : Forces 13 101 12 [1,0,9,0,8,7,3,11,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step219661 : Forces 13 101 12 [1,0,9,0,8,7,3,0,5,11,4,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step141761 : Forces 13 101 11 [1,0,9,0,8,7,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step219657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step219658⟩, True.intro⟩, step219659⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219660⟩, True.intro⟩, step219661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81113 : Forces 13 101 10 [1,0,9,0,8,7,3,0,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step141761
  decide +kernel

theorem step81114 : Forces 13 101 10 [1,0,0,9,8,7,3,0,5,0,4,2] [] Required := by
  refine priced 13 [(1,p 0xc98a49525071283084145922082),(1,p 0x64c52499283884184922082)] ?_
  decide +kernel

theorem step81115 : Forces 13 101 10 [1,0,0,0,8,7,3,9,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629231481e5962882),(1,p 0x1931491a4922082),(1,p 0x314a1638e1882)] ?_
  decide +kernel

theorem step81116 : Forces 13 101 10 [1,0,0,0,8,7,3,0,5,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step38691 : Forces 13 101 9 [1,0,0,0,8,7,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step81111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step81112⟩, step81113⟩, step81114⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81115⟩, True.intro⟩, step81116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38692 : Forces 13 101 9 [1,0,0,0,0,7,3,8,5,0,4,2] [] Required := by
  refine priced 10000 [(161,p 0x326292314818a38c518aa689a3082),(1022,p 0x64c52479a4922082),(430,p 0xc52869638e1882),(269,p 0x69238a1082)] ?_
  decide +kernel

theorem step38693 : Forces 13 101 9 [1,0,0,0,0,7,3,0,5,8,4,2] [] Required := by
  refine priced 10000 [(183,p 0xc94838941889e5922082),(1056,p 0x992838841879a4922082),(183,p 0x992838841879a48e1882),(275,p 0x4c841c79a38e1882),(46,p 0x4c841c69638e1882),(275,p 0x4c841c69638a1082)] ?_
  decide +kernel

theorem step17391 : Forces 13 101 8 [1,0,0,0,0,7,3,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step38687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38688⟩, step38689⟩, step38690⟩, step38691⟩, True.intro⟩, True.intro⟩, step38692⟩, True.intro⟩, step38693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17392 : Forces 13 101 8 [1,0,0,0,0,0,3,7,5,0,4,2] [] Required := by
  refine priced 10002 [(133,p 0x64c52462903147329a67962882),(334,p 0x64c524629031472699e5962882),(333,p 0x64c524629031472689e5922082),(467,p 0x2259248e1882),(1200,p 0x59238a1082)] ?_
  decide +kernel

theorem step17393 : Forces 13 101 8 [1,0,0,0,0,0,3,0,5,7,4,2] [] Required := by
  refine priced 10002 [(455,p 0x1525072279e5922082),(454,p 0x1525072279a58e1882),(455,p 0x1325071e69648e1882),(909,p 0x1321071e69638e1882)] ?_
  decide +kernel

end Pure13L101
