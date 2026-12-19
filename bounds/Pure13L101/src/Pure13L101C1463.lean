import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40605 : Forces 13 101 9 [1,0,0,0,5,7,0,0,3,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc20e51e5962882),(1,p 0x64c5249a641cc1ce51a4922082),(1,p 0x62944d11ce61638e1882)] ?_
  decide +kernel

theorem step145245 : Forces 13 101 11 [1,8,0,0,5,7,0,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step223972 : Forces 13 101 12 [1,8,10,0,5,7,0,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step223973 : Forces 13 101 12 [1,8,10,11,5,7,0,0,3,0,4,2] [] Required := by
  refine priced 9999 [(833,p 0x19314932992730939439c8),(417,p 0xc98a4933c739839ca)] ?_
  decide +kernel

theorem step223974 : Forces 13 101 12 [1,8,10,0,5,7,11,0,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step386584 : Forces 13 101 14 [1,8,10,0,5,7,0,11,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step386585 : Forces 13 101 14 [1,8,10,13,5,7,0,11,3,0,4,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step440812 : Forces 13 101 16 [1,8,10,0,5,7,13,11,3,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step440813 : Forces 13 101 16 [1,8,10,15,5,7,13,11,3,0,4,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step440814 : Forces 13 101 16 [1,8,10,0,5,7,13,11,3,15,4,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step423535 : Forces 13 101 15 [1,8,10,0,5,7,13,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step440812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386586 : Forces 13 101 14 [1,8,10,0,5,7,13,11,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step423535
  decide +kernel

theorem step386587 : Forces 13 101 14 [1,8,10,0,5,7,0,11,3,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step317378 : Forces 13 101 13 [1,8,10,0,5,7,0,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step386584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386585⟩, True.intro⟩, True.intro⟩, step386586⟩, True.intro⟩, True.intro⟩, step386587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223975 : Forces 13 101 12 [1,8,10,0,5,7,0,11,3,0,4,2] [] Required := by
  refine advance 4 6 ?_ step317378
  decide +kernel

theorem step223976 : Forces 13 101 12 [1,8,10,0,5,7,0,0,3,11,4,2] [] Required := by
  refine collision 1 3 8 11 18 ?_
  decide +kernel

theorem step145246 : Forces 13 101 11 [1,8,10,0,5,7,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223973⟩, True.intro⟩, True.intro⟩, step223974⟩, step223975⟩, True.intro⟩, step223976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223977 : Forces 13 101 12 [1,8,0,10,5,7,0,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step223978 : Forces 13 101 12 [1,8,11,10,5,7,0,0,3,0,4,2] [] Required := by
  refine priced 9999 [(833,p 0x19314932992730939439c8),(417,p 0xc98a4933c739839ca)] ?_
  decide +kernel

theorem step386588 : Forces 13 101 14 [1,8,0,10,5,7,11,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step386589 : Forces 13 101 14 [1,8,13,10,5,7,11,0,3,0,4,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step386590 : Forces 13 101 14 [1,8,0,10,5,7,11,13,3,0,4,2] [] Required := by
  refine priced 9998 [(556,p 0x19314918a40c51c528c34618830c2),(277,p 0xc98a48c520528e34618830c2)] ?_
  decide +kernel

theorem step386591 : Forces 13 101 14 [1,8,0,10,5,7,11,0,3,13,4,2] [] Required := by
  refine collision 3 6 8 12 22 ?_
  decide +kernel

theorem step317379 : Forces 13 101 13 [1,8,0,10,5,7,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386590⟩, True.intro⟩, step386591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223979 : Forces 13 101 12 [1,8,0,10,5,7,11,0,3,0,4,2] [] Required := by
  refine advance 4 6 ?_ step317379
  decide +kernel

theorem step223980 : Forces 13 101 12 [1,8,0,10,5,7,0,11,3,0,4,2] [] Required := by
  refine priced 10000 [(270,p 0xc98a48c520a92730939439c834518828c2),(541,p 0xc98a48c520992730839439c834518828c2),(270,p 0xc98a48c520992730739439c82c418820c2)] ?_
  decide +kernel

theorem step223981 : Forces 13 101 12 [1,8,0,10,5,7,0,0,3,11,4,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step145247 : Forces 13 101 11 [1,8,0,10,5,7,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223978⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223979⟩, step223980⟩, True.intro⟩, step223981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223982 : Forces 13 101 12 [1,8,0,0,5,7,10,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step386592 : Forces 13 101 14 [1,8,11,0,5,7,10,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step423536 : Forces 13 101 15 [1,8,11,13,5,7,10,0,3,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step423537 : Forces 13 101 15 [1,8,11,13,5,7,10,14,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step423538 : Forces 13 101 15 [1,8,11,13,5,7,10,0,3,14,4,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step386593 : Forces 13 101 14 [1,8,11,13,5,7,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step423536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423537⟩, True.intro⟩, step423538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423539 : Forces 13 101 15 [1,8,11,0,5,7,10,13,3,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step423540 : Forces 13 101 15 [1,8,11,14,5,7,10,13,3,0,4,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step423541 : Forces 13 101 15 [1,8,11,0,5,7,10,13,3,14,4,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step386594 : Forces 13 101 14 [1,8,11,0,5,7,10,13,3,0,4,2] [] Required := by
  refine splitGap ?_ step423539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386595 : Forces 13 101 14 [1,8,11,0,5,7,10,0,3,13,4,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step317380 : Forces 13 101 13 [1,8,11,0,5,7,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386593⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386594⟩, True.intro⟩, step386595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223983 : Forces 13 101 12 [1,8,11,0,5,7,10,0,3,0,4,2] [] Required := by
  refine advance 4 6 ?_ step317380
  decide +kernel

theorem step386596 : Forces 13 101 14 [1,8,0,11,5,7,10,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step386597 : Forces 13 101 14 [1,8,13,11,5,7,10,0,3,0,4,2] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step386598 : Forces 13 101 14 [1,8,0,11,5,7,10,13,3,0,4,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step386599 : Forces 13 101 14 [1,8,0,11,5,7,10,0,3,13,4,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step317381 : Forces 13 101 13 [1,8,0,11,5,7,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386598⟩, True.intro⟩, step386599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223984 : Forces 13 101 12 [1,8,0,11,5,7,10,0,3,0,4,2] [] Required := by
  refine advance 4 6 ?_ step317381
  decide +kernel

theorem step223985 : Forces 13 101 12 [1,8,0,0,5,7,10,11,3,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f34518828c2),(454,p 0x326292314814a38f34518828c2),(909,p 0x18c6)] ?_
  decide +kernel

theorem step223986 : Forces 13 101 12 [1,8,0,0,5,7,10,0,3,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step145248 : Forces 13 101 11 [1,8,0,0,5,7,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223983⟩, step223984⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223985⟩, True.intro⟩, step223986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223987 : Forces 13 101 12 [1,8,0,0,5,7,0,10,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step423542 : Forces 13 101 15 [1,8,11,0,5,7,0,10,3,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step423543 : Forces 13 101 15 [1,8,11,14,5,7,0,10,3,0,4,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step440815 : Forces 13 101 16 [1,8,11,0,5,7,14,10,3,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step440816 : Forces 13 101 16 [1,8,11,15,5,7,14,10,3,0,4,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step440817 : Forces 13 101 16 [1,8,11,0,5,7,14,10,3,15,4,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step423544 : Forces 13 101 15 [1,8,11,0,5,7,14,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step440815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423545 : Forces 13 101 15 [1,8,11,0,5,7,0,10,3,14,4,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step386600 : Forces 13 101 14 [1,8,11,0,5,7,0,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step423542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423543⟩, True.intro⟩, True.intro⟩, step423544⟩, True.intro⟩, True.intro⟩, step423545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317382 : Forces 13 101 13 [1,8,11,0,5,7,0,10,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step386600
  decide +kernel

theorem step223988 : Forces 13 101 12 [1,8,11,0,5,7,0,10,3,0,4,2] [] Required := by
  refine advance 4 6 ?_ step317382
  decide +kernel

theorem step223989 : Forces 13 101 12 [1,8,0,11,5,7,0,10,3,0,4,2] [] Required := by
  refine priced 10000 [(270,p 0xc98a48c520a92730939439c834518828c2),(541,p 0xc98a48c520992730839439c834518828c2),(270,p 0xc98a48c520992730739439c82c418820c2)] ?_
  decide +kernel

theorem step223990 : Forces 13 101 12 [1,8,0,0,5,7,11,10,3,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f34518828c2),(454,p 0x326292314814a38f34518828c2),(909,p 0x18c6)] ?_
  decide +kernel

theorem step223991 : Forces 13 101 12 [1,8,0,0,5,7,0,10,3,11,4,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step145249 : Forces 13 101 11 [1,8,0,0,5,7,0,10,3,0,4,2] [] Required := by
  refine splitGap ?_ step223987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223988⟩, step223989⟩, True.intro⟩, True.intro⟩, step223990⟩, True.intro⟩, True.intro⟩, step223991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145250 : Forces 13 101 11 [1,8,0,0,5,7,0,0,3,10,4,2] [] Required := by
  refine priced 9999 [(1176,p 0x5531ce60e728d24318818c2),(589,p 0x54f1ce60e728d1c318818c2),(588,p 0x4cf1ce60e728d1c318818c2),(588,p 0x98e738d1c318818c2)] ?_
  decide +kernel

theorem step84248 : Forces 13 101 10 [1,8,0,0,5,7,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145246⟩, step145247⟩, True.intro⟩, True.intro⟩, step145248⟩, step145249⟩, True.intro⟩, step145250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40606 : Forces 13 101 9 [1,8,0,0,5,7,0,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step84248
  decide +kernel

theorem step84249 : Forces 13 101 10 [1,0,8,0,5,7,0,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step223992 : Forces 13 101 12 [1,9,8,0,5,7,0,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step223993 : Forces 13 101 12 [1,9,8,11,5,7,0,0,3,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step223994 : Forces 13 101 12 [1,9,8,0,5,7,11,0,3,0,4,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step386601 : Forces 13 101 14 [1,9,8,0,5,7,0,11,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step386602 : Forces 13 101 14 [1,9,8,13,5,7,0,11,3,0,4,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step440818 : Forces 13 101 16 [1,9,8,0,5,7,13,11,3,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step440819 : Forces 13 101 16 [1,9,8,15,5,7,13,11,3,0,4,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step440820 : Forces 13 101 16 [1,9,8,0,5,7,13,11,3,15,4,2] [] Required := by
  refine collision 6 8 8 12 24 ?_
  decide +kernel

theorem step423546 : Forces 13 101 15 [1,9,8,0,5,7,13,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step440818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440819⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386603 : Forces 13 101 14 [1,9,8,0,5,7,13,11,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step423546
  decide +kernel

theorem step386604 : Forces 13 101 14 [1,9,8,0,5,7,0,11,3,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step317383 : Forces 13 101 13 [1,9,8,0,5,7,0,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step386601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386602⟩, True.intro⟩, True.intro⟩, step386603⟩, True.intro⟩, True.intro⟩, step386604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223995 : Forces 13 101 12 [1,9,8,0,5,7,0,11,3,0,4,2] [] Required := by
  refine advance 4 6 ?_ step317383
  decide +kernel

theorem step223996 : Forces 13 101 12 [1,9,8,0,5,7,0,0,3,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step145251 : Forces 13 101 11 [1,9,8,0,5,7,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223993⟩, True.intro⟩, True.intro⟩, step223994⟩, step223995⟩, True.intro⟩, step223996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84250 : Forces 13 101 10 [1,9,8,0,5,7,0,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step145251
  decide +kernel

theorem step84251 : Forces 13 101 10 [1,0,8,9,5,7,0,0,3,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step145252 : Forces 13 101 11 [1,0,8,0,5,7,9,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step386605 : Forces 13 101 14 [1,10,8,0,5,7,9,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386606 : Forces 13 101 14 [1,10,8,13,5,7,9,0,3,0,4,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step386607 : Forces 13 101 14 [1,10,8,0,5,7,9,13,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step386608 : Forces 13 101 14 [1,10,8,0,5,7,9,0,3,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step317384 : Forces 13 101 13 [1,10,8,0,5,7,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386606⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386607⟩, True.intro⟩, step386608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223997 : Forces 13 101 12 [1,10,8,0,5,7,9,0,3,0,4,2] [] Required := by
  refine advance 4 6 ?_ step317384
  decide +kernel

theorem step145253 : Forces 13 101 11 [1,10,8,0,5,7,9,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step223997
  decide +kernel

theorem step145254 : Forces 13 101 11 [1,0,8,10,5,7,9,0,3,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step145255 : Forces 13 101 11 [1,0,8,0,5,7,9,10,3,0,4,2] [] Required := by
  refine priced 10001 [(667,p 0x326292314814a38f1883162882),(333,p 0x326292314814a38d1883122082)] ?_
  decide +kernel

theorem step145256 : Forces 13 101 11 [1,0,8,0,5,7,9,0,3,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step84252 : Forces 13 101 10 [1,0,8,0,5,7,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step145253⟩, True.intro⟩, step145254⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145255⟩, True.intro⟩, step145256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84253 : Forces 13 101 10 [1,0,8,0,5,7,0,9,3,0,4,2] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step84254 : Forces 13 101 10 [1,0,8,0,5,7,0,0,3,9,4,2] [] Required := by
  refine collision 4 6 8 10 12 ?_
  decide +kernel

theorem step40607 : Forces 13 101 9 [1,0,8,0,5,7,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84250⟩, True.intro⟩, step84251⟩, True.intro⟩, True.intro⟩, step84252⟩, step84253⟩, True.intro⟩, step84254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40608 : Forces 13 101 9 [1,0,0,8,5,7,0,0,3,0,4,2] [] Required := by
  refine priced 10001 [(741,p 0x32629265324e61272873906962882),(185,p 0x3262924d31ce60e728739058e1882),(185,p 0x1931492688e730739458e1882),(185,p 0x1931492688e730739448e1882)] ?_
  decide +kernel

theorem step84255 : Forces 13 101 10 [1,0,0,0,5,7,8,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step223998 : Forces 13 101 12 [1,9,0,0,5,7,8,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step223999 : Forces 13 101 12 [1,9,11,0,5,7,8,0,3,0,4,2] [] Required := by
  refine collision 1 3 4 7 20 ?_
  decide +kernel

theorem step386609 : Forces 13 101 14 [1,9,0,11,5,7,8,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step386610 : Forces 13 101 14 [1,9,13,11,5,7,8,0,3,0,4,2] [] Required := by
  refine collision 0 3 3 6 23 ?_
  decide +kernel

theorem step386611 : Forces 13 101 14 [1,9,0,11,5,7,8,13,3,0,4,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step386612 : Forces 13 101 14 [1,9,0,11,5,7,8,0,3,13,4,2] [] Required := by
  refine collision 4 7 8 11 20 ?_
  decide +kernel

theorem step317385 : Forces 13 101 13 [1,9,0,11,5,7,8,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386611⟩, True.intro⟩, step386612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224000 : Forces 13 101 12 [1,9,0,11,5,7,8,0,3,0,4,2] [] Required := by
  refine advance 4 6 ?_ step317385
  decide +kernel

theorem step224001 : Forces 13 101 12 [1,9,0,0,5,7,8,11,3,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f34518828c2),(454,p 0x326292314814a38f34518828c2),(909,p 0x18c6)] ?_
  decide +kernel

theorem step224002 : Forces 13 101 12 [1,9,0,0,5,7,8,0,3,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step145257 : Forces 13 101 11 [1,9,0,0,5,7,8,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223999⟩, step224000⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224001⟩, True.intro⟩, step224002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84256 : Forces 13 101 10 [1,9,0,0,5,7,8,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step145257
  decide +kernel

theorem step145258 : Forces 13 101 11 [1,0,9,0,5,7,8,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step145259 : Forces 13 101 11 [1,10,9,0,5,7,8,0,3,0,4,2] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step145260 : Forces 13 101 11 [1,0,9,10,5,7,8,0,3,0,4,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step145261 : Forces 13 101 11 [1,0,9,0,5,7,8,10,3,0,4,2] [] Required := by
  refine priced 10000 [(435,p 0x64c52462902d4714a30f1c831a3082),(217,p 0x326292314814a38f1c831a3082),(435,p 0x32629214840e1882)] ?_
  decide +kernel

theorem step145262 : Forces 13 101 11 [1,0,9,0,5,7,8,0,3,10,4,2] [] Required := by
  refine priced 5000 [(156,p 0x32520e250612828f18830e1882),(521,p 0x990838d14830e1882),(52,p 0x12840d14830e1882),(521,p 0x4a1014840e1882)] ?_
  decide +kernel

theorem step84257 : Forces 13 101 10 [1,0,9,0,5,7,8,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step145259⟩, True.intro⟩, step145260⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145261⟩, True.intro⟩, step145262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84258 : Forces 13 101 10 [1,0,0,9,5,7,8,0,3,0,4,2] [] Required := by
  refine priced 10001 [(345,p 0x19314932620e290612828941079a3082),(766,p 0x64c52499283884185922082),(153,p 0xc98a48942038a1082)] ?_
  decide +kernel

theorem step84259 : Forces 13 101 10 [1,0,0,0,5,7,8,9,3,0,4,2] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step84260 : Forces 13 101 10 [1,0,0,0,5,7,8,0,3,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step40609 : Forces 13 101 9 [1,0,0,0,5,7,8,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84256⟩, step84257⟩, step84258⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84259⟩, True.intro⟩, step84260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40610 : Forces 13 101 9 [1,0,0,0,5,7,0,8,3,0,4,2] [] Required := by
  refine priced 9999 [(622,p 0x32629231482649cc24e51e6962882),(400,p 0x32629231482649cc24e51a5922082),(89,p 0x64c524629020e71a48e1882),(622,p 0x38a1082)] ?_
  decide +kernel

theorem step40611 : Forces 13 101 9 [1,0,0,0,5,7,0,0,3,8,4,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step18342 : Forces 13 101 8 [1,0,0,0,5,7,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step40605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40606⟩, step40607⟩, step40608⟩, True.intro⟩, True.intro⟩, step40609⟩, step40610⟩, True.intro⟩, step40611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40612 : Forces 13 101 9 [1,0,0,0,5,0,7,0,3,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step145263 : Forces 13 101 11 [1,8,0,0,5,0,7,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step224003 : Forces 13 101 12 [1,8,10,0,5,0,7,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step317386 : Forces 13 101 13 [1,8,10,11,5,0,7,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step317387 : Forces 13 101 13 [1,8,10,11,5,12,7,0,3,0,4,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step317388 : Forces 13 101 13 [1,8,10,11,5,0,7,12,3,0,4,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step317389 : Forces 13 101 13 [1,8,10,11,5,0,7,0,3,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step224004 : Forces 13 101 12 [1,8,10,11,5,0,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317387⟩, True.intro⟩, step317388⟩, True.intro⟩, step317389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224005 : Forces 13 101 12 [1,8,10,0,5,11,7,0,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step224006 : Forces 13 101 12 [1,8,10,0,5,0,7,11,3,0,4,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step224007 : Forces 13 101 12 [1,8,10,0,5,0,7,0,3,11,4,2] [] Required := by
  refine collision 1 3 8 11 18 ?_
  decide +kernel

theorem step145264 : Forces 13 101 11 [1,8,10,0,5,0,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step224004⟩, True.intro⟩, step224005⟩, True.intro⟩, step224006⟩, True.intro⟩, step224007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224008 : Forces 13 101 12 [1,8,0,10,5,0,7,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step317390 : Forces 13 101 13 [1,8,11,10,5,0,7,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step317391 : Forces 13 101 13 [1,8,11,10,5,12,7,0,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step317392 : Forces 13 101 13 [1,8,11,10,5,0,7,12,3,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step317393 : Forces 13 101 13 [1,8,11,10,5,0,7,0,3,12,4,2] [] Required := by
  refine collision 2 4 8 12 21 ?_
  decide +kernel

theorem step224009 : Forces 13 101 12 [1,8,11,10,5,0,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317391⟩, True.intro⟩, step317392⟩, True.intro⟩, step317393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317394 : Forces 13 101 13 [1,8,0,10,5,11,7,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step317395 : Forces 13 101 13 [1,8,12,10,5,11,7,0,3,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step317396 : Forces 13 101 13 [1,8,0,10,5,11,7,12,3,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step317397 : Forces 13 101 13 [1,8,0,10,5,11,7,0,3,12,4,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step224010 : Forces 13 101 12 [1,8,0,10,5,11,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317396⟩, True.intro⟩, step317397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224011 : Forces 13 101 12 [1,8,0,10,5,0,7,11,3,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520628e4c9314418834518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step224012 : Forces 13 101 12 [1,8,0,10,5,0,7,0,3,11,4,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step145265 : Forces 13 101 11 [1,8,0,10,5,0,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224009⟩, True.intro⟩, True.intro⟩, step224010⟩, True.intro⟩, step224011⟩, True.intro⟩, step224012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224013 : Forces 13 101 12 [1,8,0,0,5,10,7,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step317398 : Forces 13 101 13 [1,8,11,0,5,10,7,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step317399 : Forces 13 101 13 [1,8,11,12,5,10,7,0,3,0,4,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step317400 : Forces 13 101 13 [1,8,11,0,5,10,7,12,3,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step317401 : Forces 13 101 13 [1,8,11,0,5,10,7,0,3,12,4,2] [] Required := by
  refine collision 1 3 8 11 19 ?_
  decide +kernel

theorem step224014 : Forces 13 101 12 [1,8,11,0,5,10,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317399⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317400⟩, True.intro⟩, step317401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317402 : Forces 13 101 13 [1,8,0,11,5,10,7,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step386613 : Forces 13 101 14 [1,8,12,11,5,10,7,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step386614 : Forces 13 101 14 [1,8,12,11,5,10,7,13,3,0,4,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step386615 : Forces 13 101 14 [1,8,12,11,5,10,7,0,3,13,4,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step317403 : Forces 13 101 13 [1,8,12,11,5,10,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386614⟩, True.intro⟩, step386615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317404 : Forces 13 101 13 [1,8,0,11,5,10,7,12,3,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step317405 : Forces 13 101 13 [1,8,0,11,5,10,7,0,3,12,4,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step224015 : Forces 13 101 12 [1,8,0,11,5,10,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317404⟩, True.intro⟩, step317405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224016 : Forces 13 101 12 [1,8,0,0,5,10,7,11,3,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f34518828c2),(454,p 0x326292314814a38f34518828c2),(909,p 0x18c6)] ?_
  decide +kernel

theorem step224017 : Forces 13 101 12 [1,8,0,0,5,10,7,0,3,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step145266 : Forces 13 101 11 [1,8,0,0,5,10,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224014⟩, step224015⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224016⟩, True.intro⟩, step224017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145267 : Forces 13 101 11 [1,8,0,0,5,0,7,10,3,0,4,2] [] Required := by
  refine priced 9998 [(167,p 0x19314918a40c51c99262933c618830c2),(666,p 0x19314918a40c51c992628f34518828c2)] ?_
  decide +kernel

theorem step145268 : Forces 13 101 11 [1,8,0,0,5,0,7,0,3,10,4,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step84261 : Forces 13 101 10 [1,8,0,0,5,0,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145264⟩, step145265⟩, True.intro⟩, step145266⟩, True.intro⟩, step145267⟩, True.intro⟩, step145268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40613 : Forces 13 101 9 [1,8,0,0,5,0,7,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step84261
  decide +kernel

theorem step84262 : Forces 13 101 10 [1,0,8,0,5,0,7,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step224018 : Forces 13 101 12 [1,9,8,0,5,0,7,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step317406 : Forces 13 101 13 [1,9,8,11,5,0,7,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step317407 : Forces 13 101 13 [1,9,8,11,5,12,7,0,3,0,4,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step317408 : Forces 13 101 13 [1,9,8,11,5,0,7,12,3,0,4,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step317409 : Forces 13 101 13 [1,9,8,11,5,0,7,0,3,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step224019 : Forces 13 101 12 [1,9,8,11,5,0,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317407⟩, True.intro⟩, step317408⟩, True.intro⟩, step317409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224020 : Forces 13 101 12 [1,9,8,0,5,11,7,0,3,0,4,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step224021 : Forces 13 101 12 [1,9,8,0,5,0,7,11,3,0,4,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step224022 : Forces 13 101 12 [1,9,8,0,5,0,7,0,3,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step145269 : Forces 13 101 11 [1,9,8,0,5,0,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step224019⟩, True.intro⟩, step224020⟩, True.intro⟩, step224021⟩, True.intro⟩, step224022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84263 : Forces 13 101 10 [1,9,8,0,5,0,7,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step145269
  decide +kernel

theorem step84264 : Forces 13 101 10 [1,0,8,9,5,0,7,0,3,0,4,2] [] Required := by
  refine priced 10005 [(313,p 0x19314932620e4c931439881cc3162882),(625,p 0xc98a495250726398a1cc4162882),(312,p 0x64c524992838f1cc5122082)] ?_
  decide +kernel

theorem step145270 : Forces 13 101 11 [1,0,8,0,5,9,7,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step317410 : Forces 13 101 13 [1,10,8,0,5,9,7,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step317411 : Forces 13 101 13 [1,10,8,12,5,9,7,0,3,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step317412 : Forces 13 101 13 [1,10,8,0,5,9,7,12,3,0,4,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step317413 : Forces 13 101 13 [1,10,8,0,5,9,7,0,3,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step224023 : Forces 13 101 12 [1,10,8,0,5,9,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317411⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317412⟩, True.intro⟩, step317413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145271 : Forces 13 101 11 [1,10,8,0,5,9,7,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step224023
  decide +kernel

theorem step145272 : Forces 13 101 11 [1,0,8,10,5,9,7,0,3,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step145273 : Forces 13 101 11 [1,0,8,0,5,9,7,10,3,0,4,2] [] Required := by
  refine priced 10001 [(667,p 0x326292314814a38f1883162882),(333,p 0x326292314814a38d1883122082)] ?_
  decide +kernel

theorem step145274 : Forces 13 101 11 [1,0,8,0,5,9,7,0,3,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step84265 : Forces 13 101 10 [1,0,8,0,5,9,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step145271⟩, True.intro⟩, step145272⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145273⟩, True.intro⟩, step145274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84266 : Forces 13 101 10 [1,0,8,0,5,0,7,9,3,0,4,2] [] Required := by
  refine priced 10006 [(313,p 0x19314918a40c51c992628f1883162882),(312,p 0x19314918a40a51c992628f1883162882),(313,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step84267 : Forces 13 101 10 [1,0,8,0,5,0,7,0,3,9,4,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step40614 : Forces 13 101 9 [1,0,8,0,5,0,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84263⟩, True.intro⟩, step84264⟩, True.intro⟩, step84265⟩, True.intro⟩, step84266⟩, True.intro⟩, step84267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84268 : Forces 13 101 10 [1,0,0,8,5,0,7,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step224024 : Forces 13 101 12 [1,9,0,8,5,0,7,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step224025 : Forces 13 101 12 [1,9,11,8,5,0,7,0,3,0,4,2] [] Required := by
  refine priced 41 [(2,p 0x32629264a41c99262873103186),(2,p 0x1931492a4a0e4473143988),(1,p 0x1931492a4a0e3c73143188)] ?_
  decide +kernel

theorem step317414 : Forces 13 101 13 [1,9,0,8,5,11,7,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step317415 : Forces 13 101 13 [1,9,12,8,5,11,7,0,3,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step317416 : Forces 13 101 13 [1,9,0,8,5,11,7,12,3,0,4,2] [] Required := by
  refine priced 4998 [(345,p 0xc98a48c520528e34518828c2),(172,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step317417 : Forces 13 101 13 [1,9,0,8,5,11,7,0,3,12,4,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step224026 : Forces 13 101 12 [1,9,0,8,5,11,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317415⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317416⟩, True.intro⟩, step317417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224027 : Forces 13 101 12 [1,9,0,8,5,0,7,11,3,0,4,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c931439882c518828c2),(185,p 0xc98a48c520528e4c731439882c518828c2),(370,p 0x64c52452904c731439882c518828c2)] ?_
  decide +kernel

theorem step224028 : Forces 13 101 12 [1,9,0,8,5,0,7,0,3,11,4,2] [] Required := by
  refine priced 9999 [(256,p 0x32620e4c831439882c518828c2),(1026,p 0x2a4a0e3c731439882c418820c2),(513,p 0x26420e3c631418c6)] ?_
  decide +kernel

theorem step145275 : Forces 13 101 11 [1,9,0,8,5,0,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224025⟩, True.intro⟩, True.intro⟩, step224026⟩, True.intro⟩, step224027⟩, True.intro⟩, step224028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84269 : Forces 13 101 10 [1,9,0,8,5,0,7,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step145275
  decide +kernel

theorem step84270 : Forces 13 101 10 [1,0,9,8,5,0,7,0,3,0,4,2] [] Required := by
  refine priced 10005 [(313,p 0x19314932620e4c931439881cc3162882),(625,p 0xc98a495250726398a1cc4162882),(312,p 0x64c524992838f1cc5122082)] ?_
  decide +kernel

theorem step84271 : Forces 13 101 10 [1,0,0,8,5,9,7,0,3,0,4,2] [] Required := by
  refine priced 10001 [(345,p 0x19314932620e290612828941079a3082),(766,p 0x64c52499283884185922082),(153,p 0xc98a48942038a1082)] ?_
  decide +kernel

theorem step84272 : Forces 13 101 10 [1,0,0,8,5,0,7,9,3,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52099062873105962882)] ?_
  decide +kernel

theorem step84273 : Forces 13 101 10 [1,0,0,8,5,0,7,0,3,9,4,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step40615 : Forces 13 101 9 [1,0,0,8,5,0,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84269⟩, step84270⟩, True.intro⟩, True.intro⟩, step84271⟩, True.intro⟩, step84272⟩, True.intro⟩, step84273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84274 : Forces 13 101 10 [1,0,0,0,5,8,7,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step224029 : Forces 13 101 12 [1,9,0,0,5,8,7,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step224030 : Forces 13 101 12 [1,9,11,0,5,8,7,0,3,0,4,2] [] Required := by
  refine collision 1 3 4 7 20 ?_
  decide +kernel

theorem step317418 : Forces 13 101 13 [1,9,0,11,5,8,7,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step317419 : Forces 13 101 13 [1,9,12,11,5,8,7,0,3,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step317420 : Forces 13 101 13 [1,9,0,11,5,8,7,12,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step317421 : Forces 13 101 13 [1,9,0,11,5,8,7,0,3,12,4,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step224031 : Forces 13 101 12 [1,9,0,11,5,8,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317419⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317420⟩, True.intro⟩, step317421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224032 : Forces 13 101 12 [1,9,0,0,5,8,7,11,3,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f34518828c2),(454,p 0x326292314814a38f34518828c2),(909,p 0x18c6)] ?_
  decide +kernel

theorem step224033 : Forces 13 101 12 [1,9,0,0,5,8,7,0,3,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step145276 : Forces 13 101 11 [1,9,0,0,5,8,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224030⟩, step224031⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224032⟩, True.intro⟩, step224033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84275 : Forces 13 101 10 [1,9,0,0,5,8,7,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step145276
  decide +kernel

theorem step145277 : Forces 13 101 11 [1,0,9,0,5,8,7,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step145278 : Forces 13 101 11 [1,10,9,0,5,8,7,0,3,0,4,2] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step145279 : Forces 13 101 11 [1,0,9,10,5,8,7,0,3,0,4,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step145280 : Forces 13 101 11 [1,0,9,0,5,8,7,10,3,0,4,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step145281 : Forces 13 101 11 [1,0,9,0,5,8,7,0,3,10,4,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step84276 : Forces 13 101 10 [1,0,9,0,5,8,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step145278⟩, True.intro⟩, step145279⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145280⟩, True.intro⟩, step145281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84277 : Forces 13 101 10 [1,0,0,9,5,8,7,0,3,0,4,2] [] Required := by
  refine priced 10001 [(345,p 0x19314932620e290612828941079a3082),(766,p 0x64c52499283884185922082),(153,p 0xc98a48942038a1082)] ?_
  decide +kernel

theorem step84278 : Forces 13 101 10 [1,0,0,0,5,8,7,9,3,0,4,2] [] Required := by
  refine priced 10002 [(247,p 0x64c524629031471e69a3082),(123,p 0x32629231481e69a3082),(247,p 0x32629231481e6962882),(618,p 0x1931491658e1882)] ?_
  decide +kernel

theorem step84279 : Forces 13 101 10 [1,0,0,0,5,8,7,0,3,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step40616 : Forces 13 101 9 [1,0,0,0,5,8,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84275⟩, step84276⟩, step84277⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84278⟩, True.intro⟩, step84279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40617 : Forces 13 101 9 [1,0,0,0,5,0,7,8,3,0,4,2] [] Required := by
  refine priced 11 [(1,p 0x326292314816a39324c51e6962882)] ?_
  decide +kernel

theorem step40618 : Forces 13 101 9 [1,0,0,0,5,0,7,0,3,8,4,2] [] Required := by
  refine priced 10000 [(307,p 0xc96839324c51e7962882),(175,p 0xb9483911cc51e7962882),(44,p 0x990838f1cc51e58e1882),(1492,p 0x990838f18c51638e1882)] ?_
  decide +kernel

theorem step18343 : Forces 13 101 8 [1,0,0,0,5,0,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step40612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40613⟩, step40614⟩, step40615⟩, True.intro⟩, step40616⟩, True.intro⟩, step40617⟩, True.intro⟩, step40618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18344 : Forces 13 101 8 [1,0,0,0,5,0,0,7,3,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x64c524629055324c51a6962882)] ?_
  decide +kernel

theorem step18345 : Forces 13 101 8 [1,0,0,0,5,0,0,0,3,7,4,2] [] Required := by
  refine priced 9998 [(105,p 0x1955320c51e6962882),(489,p 0x194d320c51e5962882),(105,p 0x194cf1cc51e5962882),(175,p 0x1344f1cc51a58e1882),(839,p 0x1344f18c51638e1882),(175,p 0x113cf18c51638a1082)] ?_
  decide +kernel

theorem step18346 : Forces 13 101 8 [1,0,0,0,0,5,0,0,3,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994c939889e5962882),(1,p 0xc98a4934c839879a4922082),(1,p 0x18a51344739869638e1882)] ?_
  decide +kernel

theorem step84280 : Forces 13 101 10 [1,7,0,0,0,5,0,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
