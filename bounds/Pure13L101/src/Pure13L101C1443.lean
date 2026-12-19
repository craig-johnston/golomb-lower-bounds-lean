import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8391 : Forces 13 101 7 [1,0,0,0,4,0,0,0,3,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994d320c51e5962882),(1,p 0xc98a4934d11cc51a4922082),(1,p 0x18a51344f18c51638e1882)] ?_
  decide +kernel

theorem step8392 : Forces 13 101 7 [1,6,0,0,4,0,0,0,3,0,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step40304 : Forces 13 101 9 [1,0,6,0,4,0,0,0,3,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step144759 : Forces 13 101 11 [1,8,6,0,4,0,0,0,3,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step144760 : Forces 13 101 11 [1,8,6,10,4,0,0,0,3,0,5,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step144761 : Forces 13 101 11 [1,8,6,0,4,10,0,0,3,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step223216 : Forces 13 101 12 [1,8,6,0,4,0,10,0,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step223217 : Forces 13 101 12 [1,8,6,11,4,0,10,0,3,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step223218 : Forces 13 101 12 [1,8,6,0,4,11,10,0,3,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step223219 : Forces 13 101 12 [1,8,6,0,4,0,10,11,3,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step223220 : Forces 13 101 12 [1,8,6,0,4,0,10,0,3,11,5,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step144762 : Forces 13 101 11 [1,8,6,0,4,0,10,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step223216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223217⟩, True.intro⟩, step223218⟩, True.intro⟩, step223219⟩, True.intro⟩, step223220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144763 : Forces 13 101 11 [1,8,6,0,4,0,0,10,3,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a4154c931468c41852082902)] ?_
  decide +kernel

theorem step144764 : Forces 13 101 11 [1,8,6,0,4,0,0,0,3,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step83778 : Forces 13 101 10 [1,8,6,0,4,0,0,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step144759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144760⟩, True.intro⟩, step144761⟩, step144762⟩, step144763⟩, True.intro⟩, step144764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40305 : Forces 13 101 9 [1,8,6,0,4,0,0,0,3,0,5,2] [] Required := by
  refine advance 0 2 ?_ step83778
  decide +kernel

theorem step40306 : Forces 13 101 9 [1,0,6,8,4,0,0,0,3,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x193149329a6418a1cc4162882),(666,p 0x193149269a2398a18c4122082)] ?_
  decide +kernel

theorem step83779 : Forces 13 101 10 [1,0,6,0,4,8,0,0,3,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step223221 : Forces 13 101 12 [1,9,6,0,4,8,0,0,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step223222 : Forces 13 101 12 [1,9,6,11,4,8,0,0,3,0,5,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step386219 : Forces 13 101 14 [1,9,6,0,4,8,11,0,3,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386220 : Forces 13 101 14 [1,9,6,13,4,8,11,0,3,0,5,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step386221 : Forces 13 101 14 [1,9,6,0,4,8,11,13,3,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step386222 : Forces 13 101 14 [1,9,6,0,4,8,11,0,3,13,5,2] [] Required := by
  refine collision 4 7 8 12 23 ?_
  decide +kernel

theorem step316686 : Forces 13 101 13 [1,9,6,0,4,8,11,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step386219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386220⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386221⟩, True.intro⟩, step386222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223223 : Forces 13 101 12 [1,9,6,0,4,8,11,0,3,0,5,2] [] Required := by
  refine advance 4 6 ?_ step316686
  decide +kernel

theorem step223224 : Forces 13 101 12 [1,9,6,0,4,8,0,11,3,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520a92730939468c41852082902)] ?_
  decide +kernel

theorem step223225 : Forces 13 101 12 [1,9,6,0,4,8,0,0,3,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step144765 : Forces 13 101 11 [1,9,6,0,4,8,0,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step223221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223222⟩, True.intro⟩, True.intro⟩, step223223⟩, step223224⟩, True.intro⟩, step223225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83780 : Forces 13 101 10 [1,9,6,0,4,8,0,0,3,0,5,2] [] Required := by
  refine advance 0 2 ?_ step144765
  decide +kernel

theorem step83781 : Forces 13 101 10 [1,0,6,9,4,8,0,0,3,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step144766 : Forces 13 101 11 [1,0,6,0,4,8,9,0,3,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step144767 : Forces 13 101 11 [1,10,6,0,4,8,9,0,3,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step144768 : Forces 13 101 11 [1,0,6,10,4,8,9,0,3,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step144769 : Forces 13 101 11 [1,0,6,0,4,8,9,10,3,0,5,2] [] Required := by
  refine priced 10001 [(667,p 0x326292314814a38f1883162882),(333,p 0x326292314814a38d1883122082)] ?_
  decide +kernel

theorem step144770 : Forces 13 101 11 [1,0,6,0,4,8,9,0,3,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step83782 : Forces 13 101 10 [1,0,6,0,4,8,9,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step144766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step144767⟩, True.intro⟩, step144768⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144769⟩, True.intro⟩, step144770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83783 : Forces 13 101 10 [1,0,6,0,4,8,0,9,3,0,5,2] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step83784 : Forces 13 101 10 [1,0,6,0,4,8,0,0,3,9,5,2] [] Required := by
  refine collision 4 6 8 10 12 ?_
  decide +kernel

theorem step40307 : Forces 13 101 9 [1,0,6,0,4,8,0,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step83779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83780⟩, True.intro⟩, step83781⟩, True.intro⟩, True.intro⟩, step83782⟩, step83783⟩, True.intro⟩, step83784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83785 : Forces 13 101 10 [1,0,6,0,4,0,8,0,3,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step223226 : Forces 13 101 12 [1,9,6,0,4,0,8,0,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step223227 : Forces 13 101 12 [1,9,6,11,4,0,8,0,3,0,5,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step223228 : Forces 13 101 12 [1,9,6,0,4,11,8,0,3,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step223229 : Forces 13 101 12 [1,9,6,0,4,0,8,11,3,0,5,2] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e4c931478c41852082902)] ?_
  decide +kernel

theorem step223230 : Forces 13 101 12 [1,9,6,0,4,0,8,0,3,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step144771 : Forces 13 101 11 [1,9,6,0,4,0,8,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step223226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223227⟩, True.intro⟩, step223228⟩, True.intro⟩, step223229⟩, True.intro⟩, step223230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83786 : Forces 13 101 10 [1,9,6,0,4,0,8,0,3,0,5,2] [] Required := by
  refine advance 0 2 ?_ step144771
  decide +kernel

theorem step83787 : Forces 13 101 10 [1,0,6,9,4,0,8,0,3,0,5,2] [] Required := by
  refine priced 10000 [(128,p 0x193149324a0e4c931439881cc3162882),(513,p 0xc98a499250726418a1cc4162882),(128,p 0xc98a495250726418a1cc4162882),(128,p 0xc98a495250722398a18c4162882),(129,p 0xc98a49525071e398a18c4162882),(128,p 0xc98a49325071e398a18c4162882),(128,p 0xc98a49325071e398a18c4122082)] ?_
  decide +kernel

theorem step144772 : Forces 13 101 11 [1,0,6,0,4,9,8,0,3,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step144773 : Forces 13 101 11 [1,10,6,0,4,9,8,0,3,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step144774 : Forces 13 101 11 [1,0,6,10,4,9,8,0,3,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step144775 : Forces 13 101 11 [1,0,6,0,4,9,8,10,3,0,5,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step144776 : Forces 13 101 11 [1,0,6,0,4,9,8,0,3,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step83788 : Forces 13 101 10 [1,0,6,0,4,9,8,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step144772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step144773⟩, True.intro⟩, step144774⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144775⟩, True.intro⟩, step144776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83789 : Forces 13 101 10 [1,0,6,0,4,0,8,9,3,0,5,2] [] Required := by
  refine priced 10006 [(313,p 0x19314918a40c51c992628f1883162882),(312,p 0x19314918a40a51c992628f1883162882),(313,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step83790 : Forces 13 101 10 [1,0,6,0,4,0,8,0,3,9,5,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step40308 : Forces 13 101 9 [1,0,6,0,4,0,8,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step83785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83786⟩, True.intro⟩, step83787⟩, True.intro⟩, step83788⟩, True.intro⟩, step83789⟩, True.intro⟩, step83790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40309 : Forces 13 101 9 [1,0,6,0,4,0,0,8,3,0,5,2] [] Required := by
  refine priced 40 [(2,p 0x32629231482e992628d1883162882),(2,p 0x326292314826990628d1883162882),(1,p 0x44d18c50e1882)] ?_
  decide +kernel

theorem step40310 : Forces 13 101 9 [1,0,6,0,4,0,0,0,3,8,5,2] [] Required := by
  refine priced 10002 [(179,p 0xcaa78e628d1883162882),(357,p 0xaa678e628d18830e1882),(893,p 0xaa678e628b14830e1882),(357,p 0x9a278e628b14830e1882),(178,p 0x2689e318a14840e1882),(357,p 0x2679e318a14840e1882)] ?_
  decide +kernel

theorem step18198 : Forces 13 101 8 [1,0,6,0,4,0,0,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step40304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40305⟩, True.intro⟩, step40306⟩, True.intro⟩, step40307⟩, step40308⟩, step40309⟩, True.intro⟩, step40310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8393 : Forces 13 101 7 [1,0,6,0,4,0,0,0,3,0,5,2] [] Required := by
  refine advance 10 12 ?_ step18198
  decide +kernel

theorem step8394 : Forces 13 101 7 [1,0,0,6,4,0,0,0,3,0,5,2] [] Required := by
  refine priced 10001 [(357,p 0x64c524cae99062873106962882),(134,p 0x64c524caa98e62873106962882),(357,p 0x64c524ca698e62873106962882),(134,p 0x64c524ca678e62873105962882),(45,p 0x64c524aa678e62873105922082),(937,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step40311 : Forces 13 101 9 [1,0,0,0,4,6,0,0,3,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc20e51e5962882),(1,p 0x64c5249a641cc1ce51a4922082),(1,p 0x62944d11ce61638e1882)] ?_
  decide +kernel

theorem step223231 : Forces 13 101 12 [1,8,0,0,4,6,0,0,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step316687 : Forces 13 101 13 [1,8,11,0,4,6,0,0,3,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step316688 : Forces 13 101 13 [1,8,11,12,4,6,0,0,3,0,5,2] [] Required := by
  refine priced 10002 [(441,p 0x19314932992730939439c8),(147,p 0xc98a4994c939839ca),(687,p 0xc98a4934c839839ca),(49,p 0xc98a4933c739839ca),(147,p 0x54a52499e39cc)] ?_
  decide +kernel

theorem step386223 : Forces 13 101 14 [1,8,11,0,4,6,12,0,3,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386224 : Forces 13 101 14 [1,8,11,13,4,6,12,0,3,0,5,2] [] Required := by
  refine priced 10002 [(441,p 0x64c524c9283894184a0a),(147,p 0x32629264941c4a0c),(687,p 0x3262924c941c420c),(49,p 0x64c5244a10),(147,p 0x54a5244a10)] ?_
  decide +kernel

theorem step423361 : Forces 13 101 15 [1,8,11,0,4,6,12,13,3,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step423362 : Forces 13 101 15 [1,8,11,14,4,6,12,13,3,0,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step423363 : Forces 13 101 15 [1,8,11,0,4,6,12,13,3,14,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step386225 : Forces 13 101 14 [1,8,11,0,4,6,12,13,3,0,5,2] [] Required := by
  refine splitGap ?_ step423361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386226 : Forces 13 101 14 [1,8,11,0,4,6,12,0,3,13,5,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step316689 : Forces 13 101 13 [1,8,11,0,4,6,12,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step386223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386224⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386225⟩, True.intro⟩, step386226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386227 : Forces 13 101 14 [1,8,11,0,4,6,0,12,3,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step386228 : Forces 13 101 14 [1,8,11,13,4,6,0,12,3,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step386229 : Forces 13 101 14 [1,8,11,0,4,6,13,12,3,0,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step386230 : Forces 13 101 14 [1,8,11,0,4,6,0,12,3,13,5,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step316690 : Forces 13 101 13 [1,8,11,0,4,6,0,12,3,0,5,2] [] Required := by
  refine splitGap ?_ step386227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386228⟩, True.intro⟩, True.intro⟩, step386229⟩, True.intro⟩, True.intro⟩, step386230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316691 : Forces 13 101 13 [1,8,11,0,4,6,0,0,3,12,5,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step223232 : Forces 13 101 12 [1,8,11,0,4,6,0,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step316687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316688⟩, True.intro⟩, True.intro⟩, step316689⟩, step316690⟩, True.intro⟩, step316691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223233 : Forces 13 101 12 [1,8,0,11,4,6,0,0,3,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x19314932992730939439c834518828c2),(417,p 0xc98a4933c739839ca24318818c2)] ?_
  decide +kernel

theorem step316692 : Forces 13 101 13 [1,8,0,0,4,6,11,0,3,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step316693 : Forces 13 101 13 [1,8,12,0,4,6,11,0,3,0,5,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step386231 : Forces 13 101 14 [1,8,0,12,4,6,11,0,3,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step386232 : Forces 13 101 14 [1,8,13,12,4,6,11,0,3,0,5,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step386233 : Forces 13 101 14 [1,8,0,12,4,6,11,13,3,0,5,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step386234 : Forces 13 101 14 [1,8,0,12,4,6,11,0,3,13,5,2] [] Required := by
  refine collision 4 7 8 11 21 ?_
  decide +kernel

theorem step316694 : Forces 13 101 13 [1,8,0,12,4,6,11,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step386231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386233⟩, True.intro⟩, step386234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316695 : Forces 13 101 13 [1,8,0,0,4,6,11,12,3,0,5,2] [] Required := by
  refine priced 50 [(4,p 0x326292314814a38f34518828c2),(1,p 0x326292314814a38d24418820c2)] ?_
  decide +kernel

theorem step316696 : Forces 13 101 13 [1,8,0,0,4,6,11,0,3,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step223234 : Forces 13 101 12 [1,8,0,0,4,6,11,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step316692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316693⟩, step316694⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316695⟩, True.intro⟩, step316696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316697 : Forces 13 101 13 [1,8,0,0,4,6,0,11,3,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step386235 : Forces 13 101 14 [1,8,12,0,4,6,0,11,3,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step386236 : Forces 13 101 14 [1,8,12,13,4,6,0,11,3,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step386237 : Forces 13 101 14 [1,8,12,0,4,6,13,11,3,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x19314918a40a51c78c41852082902),(1,p 0x5294)] ?_
  decide +kernel

theorem step386238 : Forces 13 101 14 [1,8,12,0,4,6,0,11,3,13,5,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step316698 : Forces 13 101 13 [1,8,12,0,4,6,0,11,3,0,5,2] [] Required := by
  refine splitGap ?_ step386235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386236⟩, True.intro⟩, True.intro⟩, step386237⟩, True.intro⟩, True.intro⟩, step386238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316699 : Forces 13 101 13 [1,8,0,12,4,6,0,11,3,0,5,2] [] Required := by
  refine priced 10000 [(179,p 0xc98a48c520a92730939439c834618830c2),(535,p 0xc98a48c520a92730939439c834518828c2),(179,p 0xc98a48c520992730939439c834518828c2),(178,p 0x32629229481e39cc24318818c2)] ?_
  decide +kernel

theorem step316700 : Forces 13 101 13 [1,8,0,0,4,6,12,11,3,0,5,2] [] Required := by
  refine priced 50 [(4,p 0x326292314814a38f34518828c2),(1,p 0x326292314814a38d24418820c2)] ?_
  decide +kernel

theorem step316701 : Forces 13 101 13 [1,8,0,0,4,6,0,11,3,12,5,2] [] Required := by
  refine priced 10000 [(417,p 0x1324e610728d2c318818c2),(1250,p 0x111ce60e728d2c318818c2),(416,p 0x111ce60e728d24318818c2)] ?_
  decide +kernel

theorem step223235 : Forces 13 101 12 [1,8,0,0,4,6,0,11,3,0,5,2] [] Required := by
  refine splitGap ?_ step316697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316698⟩, step316699⟩, True.intro⟩, True.intro⟩, step316700⟩, True.intro⟩, True.intro⟩, step316701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223236 : Forces 13 101 12 [1,8,0,0,4,6,0,0,3,11,5,2] [] Required := by
  refine priced 3 [(1,p 0x54f1ce60e728d1c318818c2)] ?_
  decide +kernel

theorem step144777 : Forces 13 101 11 [1,8,0,0,4,6,0,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step223231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223232⟩, step223233⟩, True.intro⟩, True.intro⟩, step223234⟩, step223235⟩, True.intro⟩, step223236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83791 : Forces 13 101 10 [1,8,0,0,4,6,0,0,3,0,5,2] [] Required := by
  refine advance 4 6 ?_ step144777
  decide +kernel

theorem step40312 : Forces 13 101 9 [1,8,0,0,4,6,0,0,3,0,5,2] [] Required := by
  refine advance 0 2 ?_ step83791
  decide +kernel

theorem step83792 : Forces 13 101 10 [1,0,8,0,4,6,0,0,3,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step83793 : Forces 13 101 10 [1,9,8,0,4,6,0,0,3,0,5,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step83794 : Forces 13 101 10 [1,0,8,9,4,6,0,0,3,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step83795 : Forces 13 101 10 [1,0,8,0,4,6,9,0,3,0,5,2] [] Required := by
  refine priced 10005 [(455,p 0x19314932520e250612828f1c83162882),(909,p 0xc98a493250710830d14830e1882),(1363,p 0xa1082)] ?_
  decide +kernel

theorem step83796 : Forces 13 101 10 [1,0,8,0,4,6,0,9,3,0,5,2] [] Required := by
  refine priced 10001 [(182,p 0x19314918a41524e612728d1883162882),(727,p 0x19314918a41324e612728d1883162882),(182,p 0x19314918a41324e612728d14830e1882),(1000,p 0xa1082)] ?_
  decide +kernel

theorem step83797 : Forces 13 101 10 [1,0,8,0,4,6,0,0,3,9,5,2] [] Required := by
  refine priced 16 [(1,p 0x65324e610728f1c83162882),(2,p 0x9a239cc14840e1882)] ?_
  decide +kernel

theorem step40313 : Forces 13 101 9 [1,0,8,0,4,6,0,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step83792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83793⟩, True.intro⟩, step83794⟩, True.intro⟩, True.intro⟩, step83795⟩, step83796⟩, True.intro⟩, step83797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40314 : Forces 13 101 9 [1,0,0,8,4,6,0,0,3,0,5,2] [] Required := by
  refine priced 10003 [(261,p 0x32629265928e612728939079a3082),(348,p 0x32629265324e60e72873906962882),(348,p 0x32629255320e60e72873906922082),(173,p 0xc98a4933c739848a1082)] ?_
  decide +kernel

theorem step83798 : Forces 13 101 10 [1,0,0,0,4,6,8,0,3,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step83799 : Forces 13 101 10 [1,9,0,0,4,6,8,0,3,0,5,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step83800 : Forces 13 101 10 [1,0,9,0,4,6,8,0,3,0,5,2] [] Required := by
  refine priced 10005 [(455,p 0x19314932520e250612828f1c83162882),(909,p 0xc98a493250710830d14830e1882),(1363,p 0xa1082)] ?_
  decide +kernel

theorem step83801 : Forces 13 101 10 [1,0,0,9,4,6,8,0,3,0,5,2] [] Required := by
  refine priced 10002 [(247,p 0xc98a499310712830941469a3082),(123,p 0xc98a499250712830941469a3082),(247,p 0xc98a49925071283094146962882),(618,p 0x3262924c941c58e1882)] ?_
  decide +kernel

theorem step83802 : Forces 13 101 10 [1,0,0,0,4,6,8,9,3,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629231481e5962882),(1,p 0x1931491a4922082),(1,p 0x314a1638e1882)] ?_
  decide +kernel

theorem step83803 : Forces 13 101 10 [1,0,0,0,4,6,8,0,3,9,5,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step40315 : Forces 13 101 9 [1,0,0,0,4,6,8,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step83798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83799⟩, step83800⟩, step83801⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83802⟩, True.intro⟩, step83803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40316 : Forces 13 101 9 [1,0,0,0,4,6,0,8,3,0,5,2] [] Required := by
  refine priced 9999 [(622,p 0x32629231482649cc24e51e6962882),(400,p 0x32629231482649cc24e51a5922082),(89,p 0x64c524629020e71a48e1882),(622,p 0x38a1082)] ?_
  decide +kernel

theorem step40317 : Forces 13 101 9 [1,0,0,0,4,6,0,0,3,8,5,2] [] Required := by
  refine priced 80 [(1,p 0xcaa49cc20e51e7962882),(4,p 0xca649cc20e51e5962882),(2,p 0x9a239cc1ce51a58e1882),(7,p 0x4d11ce61638e1882),(2,p 0x44f1ce61638a1082)] ?_
  decide +kernel

theorem step18199 : Forces 13 101 8 [1,0,0,0,4,6,0,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step40311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40312⟩, step40313⟩, step40314⟩, True.intro⟩, True.intro⟩, step40315⟩, step40316⟩, True.intro⟩, step40317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8395 : Forces 13 101 7 [1,0,0,0,4,6,0,0,3,0,5,2] [] Required := by
  refine advance 10 12 ?_ step18199
  decide +kernel

theorem step40318 : Forces 13 101 9 [1,0,0,0,4,0,6,0,3,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step144778 : Forces 13 101 11 [1,8,0,0,4,0,6,0,3,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step223237 : Forces 13 101 12 [1,8,10,0,4,0,6,0,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step316702 : Forces 13 101 13 [1,8,10,11,4,0,6,0,3,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step316703 : Forces 13 101 13 [1,8,10,11,4,12,6,0,3,0,5,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step316704 : Forces 13 101 13 [1,8,10,11,4,0,6,12,3,0,5,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step316705 : Forces 13 101 13 [1,8,10,11,4,0,6,0,3,12,5,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step223238 : Forces 13 101 12 [1,8,10,11,4,0,6,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step316702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316703⟩, True.intro⟩, step316704⟩, True.intro⟩, step316705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316706 : Forces 13 101 13 [1,8,10,0,4,11,6,0,3,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step316707 : Forces 13 101 13 [1,8,10,12,4,11,6,0,3,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step316708 : Forces 13 101 13 [1,8,10,0,4,11,6,12,3,0,5,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step316709 : Forces 13 101 13 [1,8,10,0,4,11,6,0,3,12,5,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step223239 : Forces 13 101 12 [1,8,10,0,4,11,6,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step316706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316707⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316708⟩, True.intro⟩, step316709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223240 : Forces 13 101 12 [1,8,10,0,4,0,6,11,3,0,5,2] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520628e4c931488e41852082902),(416,p 0xc98a48c520628e4c931478c41852082902)] ?_
  decide +kernel

theorem step223241 : Forces 13 101 12 [1,8,10,0,4,0,6,0,3,11,5,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step144779 : Forces 13 101 11 [1,8,10,0,4,0,6,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step223237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223238⟩, True.intro⟩, step223239⟩, True.intro⟩, step223240⟩, True.intro⟩, step223241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223242 : Forces 13 101 12 [1,8,0,10,4,0,6,0,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step223243 : Forces 13 101 12 [1,8,11,10,4,0,6,0,3,0,5,2] [] Required := by
  refine priced 41 [(2,p 0x32629264a41c99262873103186),(2,p 0x1931492a4a0e4473143988),(1,p 0x1931492a4a0e3c73143188)] ?_
  decide +kernel

theorem step316710 : Forces 13 101 13 [1,8,0,10,4,11,6,0,3,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316711 : Forces 13 101 13 [1,8,12,10,4,11,6,0,3,0,5,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step316712 : Forces 13 101 13 [1,8,0,10,4,11,6,12,3,0,5,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step316713 : Forces 13 101 13 [1,8,0,10,4,11,6,0,3,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step223244 : Forces 13 101 12 [1,8,0,10,4,11,6,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step316710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316712⟩, True.intro⟩, step316713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223245 : Forces 13 101 12 [1,8,0,10,4,0,6,11,3,0,5,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step223246 : Forces 13 101 12 [1,8,0,10,4,0,6,0,3,11,5,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step144780 : Forces 13 101 11 [1,8,0,10,4,0,6,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step223242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223243⟩, True.intro⟩, True.intro⟩, step223244⟩, True.intro⟩, step223245⟩, True.intro⟩, step223246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223247 : Forces 13 101 12 [1,8,0,0,4,10,6,0,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step223248 : Forces 13 101 12 [1,8,11,0,4,10,6,0,3,0,5,2] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step316714 : Forces 13 101 13 [1,8,0,11,4,10,6,0,3,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316715 : Forces 13 101 13 [1,8,12,11,4,10,6,0,3,0,5,2] [] Required := by
  refine collision 1 3 4 7 20 ?_
  decide +kernel

theorem step316716 : Forces 13 101 13 [1,8,0,11,4,10,6,12,3,0,5,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step316717 : Forces 13 101 13 [1,8,0,11,4,10,6,0,3,12,5,2] [] Required := by
  refine collision 4 7 8 11 20 ?_
  decide +kernel

theorem step223249 : Forces 13 101 12 [1,8,0,11,4,10,6,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step316714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316716⟩, True.intro⟩, step316717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223250 : Forces 13 101 12 [1,8,0,0,4,10,6,11,3,0,5,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step223251 : Forces 13 101 12 [1,8,0,0,4,10,6,0,3,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step144781 : Forces 13 101 11 [1,8,0,0,4,10,6,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step223247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223248⟩, step223249⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223250⟩, True.intro⟩, step223251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144782 : Forces 13 101 11 [1,8,0,0,4,0,6,10,3,0,5,2] [] Required := by
  refine priced 50 [(1,p 0x19314918a40a51c992629134518828c2),(4,p 0x19314918a40a51c992628d2c518828c2),(2,p 0x18c61218c6),(2,p 0x18c6)] ?_
  decide +kernel

theorem step144783 : Forces 13 101 11 [1,8,0,0,4,0,6,0,3,10,5,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step83804 : Forces 13 101 10 [1,8,0,0,4,0,6,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step144778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144779⟩, step144780⟩, True.intro⟩, step144781⟩, True.intro⟩, step144782⟩, True.intro⟩, step144783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40319 : Forces 13 101 9 [1,8,0,0,4,0,6,0,3,0,5,2] [] Required := by
  refine advance 0 2 ?_ step83804
  decide +kernel

theorem step83805 : Forces 13 101 10 [1,0,8,0,4,0,6,0,3,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step223252 : Forces 13 101 12 [1,9,8,0,4,0,6,0,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step223253 : Forces 13 101 12 [1,9,8,11,4,0,6,0,3,0,5,2] [] Required := by
  refine priced 41 [(2,p 0x32629264a41c99262873103186),(2,p 0x1931492a4a0e4473143988),(1,p 0x1931492a4a0e3c73143188)] ?_
  decide +kernel

theorem step223254 : Forces 13 101 12 [1,9,8,0,4,11,6,0,3,0,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step223255 : Forces 13 101 12 [1,9,8,0,4,0,6,11,3,0,5,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step223256 : Forces 13 101 12 [1,9,8,0,4,0,6,0,3,11,5,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step144784 : Forces 13 101 11 [1,9,8,0,4,0,6,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step223252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223253⟩, True.intro⟩, step223254⟩, True.intro⟩, step223255⟩, True.intro⟩, step223256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83806 : Forces 13 101 10 [1,9,8,0,4,0,6,0,3,0,5,2] [] Required := by
  refine advance 0 2 ?_ step144784
  decide +kernel

theorem step83807 : Forces 13 101 10 [1,0,8,9,4,0,6,0,3,0,5,2] [] Required := by
  refine priced 10000 [(128,p 0x193149324a0e4c931439881cc3162882),(513,p 0xc98a499250726418a1cc4162882),(128,p 0xc98a495250726418a1cc4162882),(128,p 0xc98a495250722398a18c4162882),(129,p 0xc98a49525071e398a18c4162882),(128,p 0xc98a49325071e398a18c4162882),(128,p 0xc98a49325071e398a18c4122082)] ?_
  decide +kernel

theorem step144785 : Forces 13 101 11 [1,0,8,0,4,9,6,0,3,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step144786 : Forces 13 101 11 [1,10,8,0,4,9,6,0,3,0,5,2] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step144787 : Forces 13 101 11 [1,0,8,10,4,9,6,0,3,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step144788 : Forces 13 101 11 [1,0,8,0,4,9,6,10,3,0,5,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step144789 : Forces 13 101 11 [1,0,8,0,4,9,6,0,3,10,5,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step83808 : Forces 13 101 10 [1,0,8,0,4,9,6,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step144785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step144786⟩, True.intro⟩, step144787⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144788⟩, True.intro⟩, step144789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83809 : Forces 13 101 10 [1,0,8,0,4,0,6,9,3,0,5,2] [] Required := by
  refine priced 10006 [(313,p 0x19314918a40c51c992628f1883162882),(312,p 0x19314918a40a51c992628f1883162882),(313,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step83810 : Forces 13 101 10 [1,0,8,0,4,0,6,0,3,9,5,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step40320 : Forces 13 101 9 [1,0,8,0,4,0,6,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step83805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83806⟩, True.intro⟩, step83807⟩, True.intro⟩, step83808⟩, True.intro⟩, step83809⟩, True.intro⟩, step83810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40321 : Forces 13 101 9 [1,0,0,8,4,0,6,0,3,0,5,2] [] Required := by
  refine priced 10001 [(145,p 0x32629264a41c99262873106962882),(580,p 0x32629264a41c99062873106962882),(145,p 0x32629254941c78e62873105962882),(289,p 0x3262924c941c78e628731058e1882)] ?_
  decide +kernel

theorem step83811 : Forces 13 101 10 [1,0,0,0,4,8,6,0,3,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step223257 : Forces 13 101 12 [1,9,0,0,4,8,6,0,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step386239 : Forces 13 101 14 [1,9,11,0,4,8,6,0,3,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386240 : Forces 13 101 14 [1,9,11,13,4,8,6,0,3,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x64c524a9483894184a0a),(2,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step386241 : Forces 13 101 14 [1,9,11,0,4,8,6,13,3,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x19314918a40a51c78c41852082902),(1,p 0x5294)] ?_
  decide +kernel

theorem step386242 : Forces 13 101 14 [1,9,11,0,4,8,6,0,3,13,5,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step316718 : Forces 13 101 13 [1,9,11,0,4,8,6,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step386239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386240⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386241⟩, True.intro⟩, step386242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223258 : Forces 13 101 12 [1,9,11,0,4,8,6,0,3,0,5,2] [] Required := by
  refine advance 4 6 ?_ step316718
  decide +kernel

theorem step223259 : Forces 13 101 12 [1,9,0,11,4,8,6,0,3,0,5,2] [] Required := by
  refine priced 9998 [(208,p 0xc98a499310714830a4144a083c718838c2),(417,p 0x64c524a948389418420a2c518828c2),(625,p 0x193149264a0e2c318818c2)] ?_
  decide +kernel

theorem step223260 : Forces 13 101 12 [1,9,0,0,4,8,6,11,3,0,5,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step223261 : Forces 13 101 12 [1,9,0,0,4,8,6,0,3,11,5,2] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step144790 : Forces 13 101 11 [1,9,0,0,4,8,6,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step223257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223258⟩, step223259⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223260⟩, True.intro⟩, step223261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83812 : Forces 13 101 10 [1,9,0,0,4,8,6,0,3,0,5,2] [] Required := by
  refine advance 0 2 ?_ step144790
  decide +kernel

theorem step144791 : Forces 13 101 11 [1,0,9,0,4,8,6,0,3,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step386243 : Forces 13 101 14 [1,10,9,0,4,8,6,0,3,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386244 : Forces 13 101 14 [1,10,9,13,4,8,6,0,3,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x64c524a9483894184a0a),(2,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step386245 : Forces 13 101 14 [1,10,9,0,4,8,6,13,3,0,5,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step386246 : Forces 13 101 14 [1,10,9,0,4,8,6,0,3,13,5,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step316719 : Forces 13 101 13 [1,10,9,0,4,8,6,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step386243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386244⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386245⟩, True.intro⟩, step386246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223262 : Forces 13 101 12 [1,10,9,0,4,8,6,0,3,0,5,2] [] Required := by
  refine advance 4 6 ?_ step316719
  decide +kernel

theorem step144792 : Forces 13 101 11 [1,10,9,0,4,8,6,0,3,0,5,2] [] Required := by
  refine advance 0 2 ?_ step223262
  decide +kernel

theorem step144793 : Forces 13 101 11 [1,0,9,10,4,8,6,0,3,0,5,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step144794 : Forces 13 101 11 [1,0,9,0,4,8,6,10,3,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step144795 : Forces 13 101 11 [1,0,9,0,4,8,6,0,3,10,5,2] [] Required := by
  refine collision 4 7 8 11 18 ?_
  decide +kernel

theorem step83813 : Forces 13 101 10 [1,0,9,0,4,8,6,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step144791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step144792⟩, True.intro⟩, step144793⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144794⟩, True.intro⟩, step144795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83814 : Forces 13 101 10 [1,0,0,9,4,8,6,0,3,0,5,2] [] Required := by
  refine priced 10002 [(247,p 0xc98a499310712830941469a3082),(123,p 0xc98a499250712830941469a3082),(247,p 0xc98a49925071283094146962882),(618,p 0x3262924c941c58e1882)] ?_
  decide +kernel

theorem step83815 : Forces 13 101 10 [1,0,0,0,4,8,6,9,3,0,5,2] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step83816 : Forces 13 101 10 [1,0,0,0,4,8,6,0,3,9,5,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step40322 : Forces 13 101 9 [1,0,0,0,4,8,6,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step83811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83812⟩, step83813⟩, step83814⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83815⟩, True.intro⟩, step83816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40323 : Forces 13 101 9 [1,0,0,0,4,0,6,8,3,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x326292314818a39324c51e6962882),(834,p 0x631838a1082)] ?_
  decide +kernel

theorem step40324 : Forces 13 101 9 [1,0,0,0,4,0,6,0,3,8,5,2] [] Required := by
  refine priced 10000 [(307,p 0xc96839324c51e7962882),(175,p 0xb9483911cc51e7962882),(44,p 0x990838f1cc51e58e1882),(1492,p 0x990838f18c51638e1882)] ?_
  decide +kernel

theorem step18200 : Forces 13 101 8 [1,0,0,0,4,0,6,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step40318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40319⟩, step40320⟩, step40321⟩, True.intro⟩, step40322⟩, True.intro⟩, step40323⟩, True.intro⟩, step40324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8396 : Forces 13 101 7 [1,0,0,0,4,0,6,0,3,0,5,2] [] Required := by
  refine advance 10 12 ?_ step18200
  decide +kernel

theorem step8397 : Forces 13 101 7 [1,0,0,0,4,0,0,6,3,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x64c524629055324c51a6962882)] ?_
  decide +kernel

theorem step8398 : Forces 13 101 7 [1,0,0,0,4,0,0,0,3,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x1955320c51e7962882),(3,p 0x1344f18c51638e1882)] ?_
  decide +kernel

theorem step3216 : Forces 13 101 6 [1,0,0,0,4,0,0,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step8391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8392⟩, step8393⟩, step8394⟩, True.intro⟩, step8395⟩, step8396⟩, step8397⟩, True.intro⟩, step8398⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
