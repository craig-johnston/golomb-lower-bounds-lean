import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5090 : Forces 13 101 7 [1,0,0,0,2,0,0,0,5,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994d320c51e5962882),(1,p 0xc98a4934d11cc51a4922082),(1,p 0x18a51344f18c51638e1882)] ?_
  decide +kernel

theorem step5091 : Forces 13 101 7 [1,6,0,0,2,0,0,0,5,0,4,3] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step26207 : Forces 13 101 9 [1,0,6,0,2,0,0,0,5,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step109725 : Forces 13 101 11 [1,8,6,0,2,0,0,0,5,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step109726 : Forces 13 101 11 [1,8,6,10,2,0,0,0,5,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step176573 : Forces 13 101 12 [1,8,6,0,2,10,0,0,5,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step176574 : Forces 13 101 12 [1,8,6,11,2,10,0,0,5,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step354497 : Forces 13 101 14 [1,8,6,0,2,10,11,0,5,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step354498 : Forces 13 101 14 [1,8,6,13,2,10,11,0,5,0,4,3] [] Required := by
  refine collision 2 5 5 7 21 ?_
  decide +kernel

theorem step444929 : Forces 13 101 17 [1,8,6,0,2,10,11,13,5,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444930 : Forces 13 101 17 [1,8,6,16,2,10,11,13,5,0,4,3] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step444931 : Forces 13 101 17 [1,8,6,0,2,10,11,13,5,16,4,3] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step433270 : Forces 13 101 16 [1,8,6,0,2,10,11,13,5,0,4,3] [] Required := by
  refine splitGap ?_ step444929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444930⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406641 : Forces 13 101 15 [1,8,6,0,2,10,11,13,5,0,4,3] [] Required := by
  refine advance 0 3 ?_ step433270
  decide +kernel

theorem step354499 : Forces 13 101 14 [1,8,6,0,2,10,11,13,5,0,4,3] [] Required := by
  refine advance 1 3 ?_ step406641
  decide +kernel

theorem step354500 : Forces 13 101 14 [1,8,6,0,2,10,11,0,5,13,4,3] [] Required := by
  refine priced 4 [(1,p 0x4c841c2908),(1,p 0x84202908)] ?_
  decide +kernel

theorem step264496 : Forces 13 101 13 [1,8,6,0,2,10,11,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step354497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354498⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354499⟩, True.intro⟩, step354500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176575 : Forces 13 101 12 [1,8,6,0,2,10,11,0,5,0,4,3] [] Required := by
  refine advance 4 6 ?_ step264496
  decide +kernel

theorem step176576 : Forces 13 101 12 [1,8,6,0,2,10,0,11,5,0,4,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730939468c41852082902),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step176577 : Forces 13 101 12 [1,8,6,0,2,10,0,0,5,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step109727 : Forces 13 101 11 [1,8,6,0,2,10,0,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step176573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176574⟩, True.intro⟩, True.intro⟩, step176575⟩, step176576⟩, True.intro⟩, step176577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176578 : Forces 13 101 12 [1,8,6,0,2,0,10,0,5,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step176579 : Forces 13 101 12 [1,8,6,11,2,0,10,0,5,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step264497 : Forces 13 101 13 [1,8,6,0,2,11,10,0,5,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step264498 : Forces 13 101 13 [1,8,6,12,2,11,10,0,5,0,4,3] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step444932 : Forces 13 101 17 [1,8,6,0,2,11,10,12,5,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444933 : Forces 13 101 17 [1,8,6,16,2,11,10,12,5,0,4,3] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step444934 : Forces 13 101 17 [1,8,6,0,2,11,10,12,5,16,4,3] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step433271 : Forces 13 101 16 [1,8,6,0,2,11,10,12,5,0,4,3] [] Required := by
  refine splitGap ?_ step444932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406642 : Forces 13 101 15 [1,8,6,0,2,11,10,12,5,0,4,3] [] Required := by
  refine advance 0 3 ?_ step433271
  decide +kernel

theorem step354501 : Forces 13 101 14 [1,8,6,0,2,11,10,12,5,0,4,3] [] Required := by
  refine advance 1 3 ?_ step406642
  decide +kernel

theorem step264499 : Forces 13 101 13 [1,8,6,0,2,11,10,12,5,0,4,3] [] Required := by
  refine advance 4 6 ?_ step354501
  decide +kernel

theorem step264500 : Forces 13 101 13 [1,8,6,0,2,11,10,0,5,12,4,3] [] Required := by
  refine collision 5 7 8 11 21 ?_
  decide +kernel

theorem step176580 : Forces 13 101 12 [1,8,6,0,2,11,10,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step264497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264498⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264499⟩, True.intro⟩, step264500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264501 : Forces 13 101 13 [1,8,6,0,2,0,10,11,5,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step264502 : Forces 13 101 13 [1,8,6,12,2,0,10,11,5,0,4,3] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step264503 : Forces 13 101 13 [1,8,6,0,2,12,10,11,5,0,4,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step264504 : Forces 13 101 13 [1,8,6,0,2,0,10,11,5,12,4,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step176581 : Forces 13 101 12 [1,8,6,0,2,0,10,11,5,0,4,3] [] Required := by
  refine splitGap ?_ step264501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264502⟩, True.intro⟩, step264503⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176582 : Forces 13 101 12 [1,8,6,0,2,0,10,0,5,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step109728 : Forces 13 101 11 [1,8,6,0,2,0,10,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step176578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176579⟩, True.intro⟩, step176580⟩, True.intro⟩, step176581⟩, True.intro⟩, step176582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109729 : Forces 13 101 11 [1,8,6,0,2,0,0,10,5,0,4,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step109730 : Forces 13 101 11 [1,8,6,0,2,0,0,0,5,10,4,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step57521 : Forces 13 101 10 [1,8,6,0,2,0,0,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step109725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109726⟩, True.intro⟩, step109727⟩, step109728⟩, step109729⟩, True.intro⟩, step109730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26208 : Forces 13 101 9 [1,8,6,0,2,0,0,0,5,0,4,3] [] Required := by
  refine advance 0 2 ?_ step57521
  decide +kernel

theorem step26209 : Forces 13 101 9 [1,0,6,8,2,0,0,0,5,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x193149329a6418a1cc4162882),(1,p 0x193149269a2398a18c4122082),(1,p 0x18a51344f18c50e1882)] ?_
  decide +kernel

theorem step57522 : Forces 13 101 10 [1,0,6,0,2,8,0,0,5,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step57523 : Forces 13 101 10 [1,9,6,0,2,8,0,0,5,0,4,3] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step57524 : Forces 13 101 10 [1,0,6,9,2,8,0,0,5,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step57525 : Forces 13 101 10 [1,0,6,0,2,8,9,0,5,0,4,3] [] Required := by
  refine priced 16 [(1,p 0x19314932520e250612828f1c83162882),(1,p 0x64c524992838b14830e1882),(2,p 0xa1082)] ?_
  decide +kernel

theorem step57526 : Forces 13 101 10 [1,0,6,0,2,8,0,9,5,0,4,3] [] Required := by
  refine priced 9998 [(238,p 0x19314918a41724e612728d18831a3082),(476,p 0x19314918a41724e612728d1883162882),(238,p 0x19314918a41324e612728d1883162882),(953,p 0xa1082)] ?_
  decide +kernel

theorem step57527 : Forces 13 101 10 [1,0,6,0,2,8,0,0,5,9,4,3] [] Required := by
  refine priced 10001 [(1071,p 0x55120e610728d18830e1882),(715,p 0x4d11ce60e728d14830e1882),(714,p 0x111ce70e1882)] ?_
  decide +kernel

theorem step26210 : Forces 13 101 9 [1,0,6,0,2,8,0,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step57522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step57523⟩, True.intro⟩, step57524⟩, True.intro⟩, True.intro⟩, step57525⟩, step57526⟩, True.intro⟩, step57527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57528 : Forces 13 101 10 [1,0,6,0,2,0,8,0,5,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step176583 : Forces 13 101 12 [1,9,6,0,2,0,8,0,5,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step176584 : Forces 13 101 12 [1,9,6,11,2,0,8,0,5,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step264505 : Forces 13 101 13 [1,9,6,0,2,11,8,0,5,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step264506 : Forces 13 101 13 [1,9,6,12,2,11,8,0,5,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step264507 : Forces 13 101 13 [1,9,6,0,2,11,8,12,5,0,4,3] [] Required := by
  refine priced 10004 [(870,p 0x19314918a40a51c78c41852082902),(217,p 0x64c5242908)] ?_
  decide +kernel

theorem step264508 : Forces 13 101 13 [1,9,6,0,2,11,8,0,5,12,4,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step176585 : Forces 13 101 12 [1,9,6,0,2,11,8,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step264505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264506⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264507⟩, True.intro⟩, step264508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176586 : Forces 13 101 12 [1,9,6,0,2,0,8,11,5,0,4,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step176587 : Forces 13 101 12 [1,9,6,0,2,0,8,0,5,11,4,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step109731 : Forces 13 101 11 [1,9,6,0,2,0,8,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step176583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176584⟩, True.intro⟩, step176585⟩, True.intro⟩, step176586⟩, True.intro⟩, step176587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57529 : Forces 13 101 10 [1,9,6,0,2,0,8,0,5,0,4,3] [] Required := by
  refine advance 0 2 ?_ step109731
  decide +kernel

theorem step57530 : Forces 13 101 10 [1,0,6,9,2,0,8,0,5,0,4,3] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step57531 : Forces 13 101 10 [1,0,6,0,2,9,8,0,5,0,4,3] [] Required := by
  refine priced 16 [(1,p 0x19314932520e250612828f1c83162882),(1,p 0x64c524992838b14830e1882),(2,p 0xa1082)] ?_
  decide +kernel

theorem step57532 : Forces 13 101 10 [1,0,6,0,2,0,8,9,5,0,4,3] [] Required := by
  refine priced 68 [(1,p 0x19314918a40c51ca9462911c831a3082),(3,p 0x19314918a40c51c992628f1883162882),(2,p 0xc98a48c520990628f1483162882)] ?_
  decide +kernel

theorem step57533 : Forces 13 101 10 [1,0,6,0,2,0,8,0,5,9,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step26211 : Forces 13 101 9 [1,0,6,0,2,0,8,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step57528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step57529⟩, True.intro⟩, step57530⟩, True.intro⟩, step57531⟩, True.intro⟩, step57532⟩, True.intro⟩, step57533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26212 : Forces 13 101 9 [1,0,6,0,2,0,0,8,5,0,4,3] [] Required := by
  refine priced 125 [(1,p 0x32629231482e99262911c831a3082),(7,p 0x32629231482e992628d1883162882),(1,p 0x32629231482a992628d1883162882),(3,p 0x326292314826890628d1883162882),(3,p 0x3cd18c50e1882)] ?_
  decide +kernel

theorem step26213 : Forces 13 101 9 [1,0,6,0,2,0,0,0,5,8,4,3] [] Required := by
  refine priced 4 [(1,p 0x9a278e628b14830e1882)] ?_
  decide +kernel

theorem step11921 : Forces 13 101 8 [1,0,6,0,2,0,0,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step26207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step26208⟩, True.intro⟩, step26209⟩, True.intro⟩, step26210⟩, step26211⟩, step26212⟩, True.intro⟩, step26213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5092 : Forces 13 101 7 [1,0,6,0,2,0,0,0,5,0,4,3] [] Required := by
  refine advance 10 12 ?_ step11921
  decide +kernel

theorem step5093 : Forces 13 101 7 [1,0,0,6,2,0,0,0,5,0,4,3] [] Required := by
  refine priced 9998 [(98,p 0x64c524cae99062873106962882),(22,p 0x64c524cae99062873105962882),(655,p 0x64c524ca699062873105962882),(120,p 0x64c524ca688e62873105962882),(11,p 0x64c524ba688e62873105962882),(87,p 0x64c524ba678e62873105962882),(33,p 0x64c5249a678e62873105922082),(98,p 0x64c5249a278e62873105922082),(22,p 0x64c52489e78c628631048a1082),(612,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step5094 : Forces 13 101 7 [1,0,0,0,2,6,0,0,5,0,4,3] [] Required := by
  refine priced 9999 [(769,p 0x64c524ca649cc24e51e6962882),(513,p 0x64c5249a239cc1ce51a38e1882),(256,p 0x739c38a1082),(513,p 0x38a1082),(128,p 0xa1082)] ?_
  decide +kernel

theorem step26214 : Forces 13 101 9 [1,0,0,0,2,0,6,0,5,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step109732 : Forces 13 101 11 [1,8,0,0,2,0,6,0,5,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step176588 : Forces 13 101 12 [1,8,10,0,2,0,6,0,5,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step176589 : Forces 13 101 12 [1,8,10,11,2,0,6,0,5,0,4,3] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step176590 : Forces 13 101 12 [1,8,10,0,2,11,6,0,5,0,4,3] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step176591 : Forces 13 101 12 [1,8,10,0,2,0,6,11,5,0,4,3] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520628e4c931478e41852082902),(1,p 0xc98a48c5205a8e4c931478c41852082902)] ?_
  decide +kernel

theorem step176592 : Forces 13 101 12 [1,8,10,0,2,0,6,0,5,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step109733 : Forces 13 101 11 [1,8,10,0,2,0,6,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step176588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176589⟩, True.intro⟩, step176590⟩, True.intro⟩, step176591⟩, True.intro⟩, step176592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109734 : Forces 13 101 11 [1,8,0,10,2,0,6,0,5,0,4,3] [] Required := by
  refine priced 122 [(7,p 0x19314932520e4c9314398834518828c2),(1,p 0x19314932520e44831439882c518828c2),(2,p 0x193149264a0e3c731439882c518828c2),(5,p 0x193149264a0e3c731431882c318818c2)] ?_
  decide +kernel

theorem step176593 : Forces 13 101 12 [1,8,0,0,2,10,6,0,5,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step354502 : Forces 13 101 14 [1,8,11,0,2,10,6,0,5,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step354503 : Forces 13 101 14 [1,8,11,13,2,10,6,0,5,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step354504 : Forces 13 101 14 [1,8,11,0,2,10,6,13,5,0,4,3] [] Required := by
  refine collision 4 7 7 9 18 ?_
  decide +kernel

theorem step354505 : Forces 13 101 14 [1,8,11,0,2,10,6,0,5,13,4,3] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step264509 : Forces 13 101 13 [1,8,11,0,2,10,6,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step354502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354503⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354504⟩, True.intro⟩, step354505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176594 : Forces 13 101 12 [1,8,11,0,2,10,6,0,5,0,4,3] [] Required := by
  refine advance 4 6 ?_ step264509
  decide +kernel

theorem step176595 : Forces 13 101 12 [1,8,0,11,2,10,6,0,5,0,4,3] [] Required := by
  refine priced 10002 [(247,p 0x64c524c9883894184a0a34618830c2),(123,p 0x64c524c9283894184a0a34618830c2),(247,p 0x64c524c9283894184a0a34518828c2),(618,p 0x193149264a0e2c318818c2)] ?_
  decide +kernel

theorem step176596 : Forces 13 101 12 [1,8,0,0,2,10,6,11,5,0,4,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step176597 : Forces 13 101 12 [1,8,0,0,2,10,6,0,5,11,4,3] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step109735 : Forces 13 101 11 [1,8,0,0,2,10,6,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step176593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176594⟩, step176595⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176596⟩, True.intro⟩, step176597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109736 : Forces 13 101 11 [1,8,0,0,2,0,6,10,5,0,4,3] [] Required := by
  refine priced 164 [(2,p 0x19314918a40c51c992629134518828c2),(10,p 0x19314918a40b51c992629134518828c2),(2,p 0x19314918a40b51c890628d2c518828c2),(1,p 0xc98a48b520890628b1c318818c2)] ?_
  decide +kernel

theorem step109737 : Forces 13 101 11 [1,8,0,0,2,0,6,0,5,10,4,3] [] Required := by
  refine priced 40 [(2,p 0x64a41c992628f34518828c2),(1,p 0x4c941c78e628f2c318818c2),(3,p 0x4c941c78e628b2c318818c2)] ?_
  decide +kernel

theorem step57534 : Forces 13 101 10 [1,8,0,0,2,0,6,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step109732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109733⟩, step109734⟩, True.intro⟩, step109735⟩, True.intro⟩, step109736⟩, True.intro⟩, step109737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26215 : Forces 13 101 9 [1,8,0,0,2,0,6,0,5,0,4,3] [] Required := by
  refine advance 0 2 ?_ step57534
  decide +kernel

theorem step57535 : Forces 13 101 10 [1,0,8,0,2,0,6,0,5,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step176598 : Forces 13 101 12 [1,9,8,0,2,0,6,0,5,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step176599 : Forces 13 101 12 [1,9,8,11,2,0,6,0,5,0,4,3] [] Required := by
  refine priced 10002 [(247,p 0xc98a499310726498a1cc40c61863083182),(123,p 0xc98a499250726498a1cc40c61863083182),(247,p 0x32629264941c99262873103186),(618,p 0xc98a49325071e398a)] ?_
  decide +kernel

theorem step176600 : Forces 13 101 12 [1,9,8,0,2,11,6,0,5,0,4,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step176601 : Forces 13 101 12 [1,9,8,0,2,0,6,11,5,0,4,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step176602 : Forces 13 101 12 [1,9,8,0,2,0,6,0,5,11,4,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step109738 : Forces 13 101 11 [1,9,8,0,2,0,6,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step176598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176599⟩, True.intro⟩, step176600⟩, True.intro⟩, step176601⟩, True.intro⟩, step176602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57536 : Forces 13 101 10 [1,9,8,0,2,0,6,0,5,0,4,3] [] Required := by
  refine advance 0 2 ?_ step109738
  decide +kernel

theorem step57537 : Forces 13 101 10 [1,0,8,9,2,0,6,0,5,0,4,3] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step57538 : Forces 13 101 10 [1,0,8,0,2,9,6,0,5,0,4,3] [] Required := by
  refine priced 10001 [(385,p 0x1931492e520e250612828f1c83162882),(769,p 0x193149264a0e210610828d14830e1882),(384,p 0x64b524990838b14830e1882),(1154,p 0xa1082)] ?_
  decide +kernel

theorem step57539 : Forces 13 101 10 [1,0,8,0,2,0,6,9,5,0,4,3] [] Required := by
  refine priced 68 [(1,p 0x19314918a40c51ca9462911c831a3082),(3,p 0x19314918a40c51c992628f1883162882),(2,p 0xc98a48c520990628f1483162882)] ?_
  decide +kernel

theorem step57540 : Forces 13 101 10 [1,0,8,0,2,0,6,0,5,9,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step26216 : Forces 13 101 9 [1,0,8,0,2,0,6,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step57535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step57536⟩, True.intro⟩, step57537⟩, True.intro⟩, step57538⟩, True.intro⟩, step57539⟩, True.intro⟩, step57540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26217 : Forces 13 101 9 [1,0,0,8,2,0,6,0,5,0,4,3] [] Required := by
  refine priced 10000 [(427,p 0x32629264c41c99262883107962882),(47,p 0x32629264b41c99062873106962882),(379,p 0x32629254941c78e62873105962882),(284,p 0x3262924c941c78e628731058e1882),(1019,p 0xa1082)] ?_
  decide +kernel

theorem step26218 : Forces 13 101 9 [1,0,0,0,2,8,6,0,5,0,4,3] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c420c21051e58e1882),(1666,p 0x38a1082)] ?_
  decide +kernel

theorem step26219 : Forces 13 101 9 [1,0,0,0,2,0,6,8,5,0,4,3] [] Required := by
  refine priced 9998 [(833,p 0x326292314818a39324c5226962882),(1667,p 0x38a1082)] ?_
  decide +kernel

theorem step26220 : Forces 13 101 9 [1,0,0,0,2,0,6,0,5,8,4,3] [] Required := by
  refine priced 5 [(1,p 0xa92838f1cc51a58e1882)] ?_
  decide +kernel

theorem step11922 : Forces 13 101 8 [1,0,0,0,2,0,6,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step26214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step26215⟩, step26216⟩, step26217⟩, True.intro⟩, step26218⟩, True.intro⟩, step26219⟩, True.intro⟩, step26220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5095 : Forces 13 101 7 [1,0,0,0,2,0,6,0,5,0,4,3] [] Required := by
  refine advance 10 12 ?_ step11922
  decide +kernel

theorem step5096 : Forces 13 101 7 [1,0,0,0,2,0,0,6,5,0,4,3] [] Required := by
  refine priced 20 [(1,p 0x64c52462905d324c51e6962882),(1,p 0x64c52462904d320c51a5962882)] ?_
  decide +kernel

theorem step5097 : Forces 13 101 7 [1,0,0,0,2,0,0,0,5,6,4,3] [] Required := by
  refine priced 10002 [(75,p 0x1955320c51e6962882),(298,p 0x1955320c51e5962882),(75,p 0x194d320c51e5962882),(74,p 0x194d120c51e5962882),(299,p 0x194d120c51a5962882),(75,p 0x1545120c51a5961882),(149,p 0x1344f1cc51a38e1882),(373,p 0x1144f1cc51638e1882),(149,p 0x113cf18c51638e1882),(75,p 0x1ce70a1082),(149,p 0x1084)] ?_
  decide +kernel

theorem step1866 : Forces 13 101 6 [1,0,0,0,2,0,0,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step5090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5091⟩, step5092⟩, step5093⟩, True.intro⟩, step5094⟩, step5095⟩, step5096⟩, True.intro⟩, step5097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5098 : Forces 13 101 7 [1,0,0,0,2,0,0,0,0,5,4,3] [6] Required := by
  refine priced 18 [(1,p 0x6594d320c51e5962882),(1,p 0x6534d11cc51a4922082),(1,p 0x4d344f18c51638e1882)] ?_
  decide +kernel

theorem step5099 : Forces 13 101 7 [1,6,0,0,2,0,0,0,0,5,4,3] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step5100 : Forces 13 101 7 [1,0,6,0,2,0,0,0,0,5,4,3] [] Required := by
  refine priced 4 [(1,p 0x2e9a278e628b14830e1882),(1,p 0x4210)] ?_
  decide +kernel

theorem step5101 : Forces 13 101 7 [1,0,0,6,2,0,0,0,0,5,4,3] [] Required := by
  refine priced 10000 [(769,p 0x32ca699062873105962882),(385,p 0x329a278e628631058e1882),(384,p 0x2689e68c628631038a1082),(770,p 0x44739c38a1082)] ?_
  decide +kernel

theorem step5102 : Forces 13 101 7 [1,0,0,0,2,6,0,0,0,5,4,3] [] Required := by
  refine priced 9999 [(163,p 0x32ca241cc20e51e6962882),(131,p 0x32ba241cc20e51e58e1882),(588,p 0x32ba241cc20e51a58e1882),(131,p 0x329a241cc20e51a58e1882),(360,p 0x329a239cc1ce51a58e1882),(130,p 0x328a239cc1ce51a58e1882),(687,p 0x4d11ce71638a1082),(980,p 0x44739c38a1082)] ?_
  decide +kernel

theorem step26221 : Forces 13 101 9 [1,0,0,0,2,0,6,0,0,5,4,3] [8] Required := by
  refine priced 18 [(1,p 0x32c92839320c51e5962882),(1,p 0x3299283911cc51a4922082),(1,p 0x26990838f18c51638e1882)] ?_
  decide +kernel

theorem step26222 : Forces 13 101 9 [1,8,0,0,2,0,6,0,0,5,4,3] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step26223 : Forces 13 101 9 [1,0,8,0,2,0,6,0,0,5,4,3] [] Required := by
  refine priced 10001 [(1667,p 0x194c841c78e628b14830e1882),(833,p 0x1544841c78e628b14830e1882),(3333,p 0x4210)] ?_
  decide +kernel

theorem step26224 : Forces 13 101 9 [1,0,0,8,2,0,6,0,0,5,4,3] [] Required := by
  refine priced 9998 [(208,p 0x1964c41c89062873106962882),(625,p 0x195c941c89062873106962882),(1250,p 0x2a421034631438a1082),(417,p 0x842038a1082)] ?_
  decide +kernel

theorem step26225 : Forces 13 101 9 [1,0,0,0,2,8,6,0,0,5,4,3] [] Required := by
  refine priced 9996 [(247,p 0x1964c41c620c31052279e3882),(302,p 0x194c841c420c21051e68e1882),(385,p 0x65321071a38e1882),(82,p 0x65121071a38e1882),(303,p 0x55121071a38e1882),(686,p 0x4d121071638e1882)] ?_
  decide +kernel

theorem step26226 : Forces 13 101 9 [1,0,0,0,2,0,6,8,0,5,4,3] [] Required := by
  refine priced 10000 [(714,p 0x19312818939120c51e6962882),(715,p 0x14948f1cc51638e1882),(714,p 0x18c61238a1082)] ?_
  decide +kernel

theorem step26227 : Forces 13 101 9 [1,0,0,0,2,0,6,0,8,5,4,3] [] Required := by
  refine priced 5 [(1,p 0xa92838f1cc51a58e1882)] ?_
  decide +kernel

theorem step11923 : Forces 13 101 8 [1,0,0,0,2,0,6,0,0,5,4,3] [] Required := by
  refine splitGap ?_ step26221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step26222⟩, step26223⟩, step26224⟩, True.intro⟩, step26225⟩, True.intro⟩, step26226⟩, step26227⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5103 : Forces 13 101 7 [1,0,0,0,2,0,6,0,0,5,4,3] [] Required := by
  refine advance 10 12 ?_ step11923
  decide +kernel

theorem step26228 : Forces 13 101 9 [1,0,0,0,2,0,0,6,0,5,4,3] [8] Required := by
  refine priced 18 [(1,p 0x3262504d320c51e5962882),(1,p 0x324a504d11cc51a4922082),(1,p 0x264a5044f18c51638e1882)] ?_
  decide +kernel

theorem step26229 : Forces 13 101 9 [1,8,0,0,2,0,0,6,0,5,4,3] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step26230 : Forces 13 101 9 [1,0,8,0,2,0,0,6,0,5,4,3] [] Required := by
  refine priced 10005 [(625,p 0x1931282e890628f1883162882),(313,p 0x1931282a890628d1883162882),(937,p 0x3cd18c50a1082),(313,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step26231 : Forces 13 101 9 [1,0,0,8,2,0,0,6,0,5,4,3] [] Required := by
  refine priced 9997 [(345,p 0x1931282699062883106962882),(345,p 0x1931282699062873105962882),(344,p 0x1931282689062873105962882),(345,p 0x44631838a1082)] ?_
  decide +kernel

theorem step26232 : Forces 13 101 9 [1,0,0,0,2,8,0,6,0,5,4,3] [] Required := by
  refine priced 10003 [(625,p 0x1931282a41cc20e5226962882),(417,p 0x1931282641cc20e51a58e1882),(208,p 0x2239cc1ce51638a1082),(1458,p 0x38a1082)] ?_
  decide +kernel

theorem step26233 : Forces 13 101 9 [1,0,0,0,2,0,8,6,0,5,4,3] [] Required := by
  refine priced 9998 [(735,p 0x19312818939120c51e6962882),(147,p 0x192d2812939120c51a58e1882),(589,p 0xd18c51638a1082),(1176,p 0x631838a1082)] ?_
  decide +kernel

theorem step26234 : Forces 13 101 9 [1,0,0,0,2,0,0,6,8,5,4,3] [] Required := by
  refine priced 18 [(1,p 0x4d320c51e5962882),(1,p 0x4d11cc51a4922082),(1,p 0x44f18c51638e1882)] ?_
  decide +kernel

theorem step11924 : Forces 13 101 8 [1,0,0,0,2,0,0,6,0,5,4,3] [] Required := by
  refine splitGap ?_ step26228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step26229⟩, step26230⟩, step26231⟩, True.intro⟩, step26232⟩, step26233⟩, True.intro⟩, step26234⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5104 : Forces 13 101 7 [1,0,0,0,2,0,0,6,0,5,4,3] [] Required := by
  refine advance 10 12 ?_ step11924
  decide +kernel

theorem step5105 : Forces 13 101 7 [1,0,0,0,2,0,0,0,6,5,4,3] [] Required := by
  refine priced 10002 [(75,p 0x1955320c51e6962882),(298,p 0x1955320c51e5962882),(75,p 0x194d320c51e5962882),(74,p 0x194d120c51e5962882),(299,p 0x194d120c51a5962882),(75,p 0x1545120c51a5961882),(149,p 0x1344f1cc51a38e1882),(373,p 0x1144f1cc51638e1882),(149,p 0x113cf18c51638e1882),(75,p 0x1ce70a1082),(149,p 0x1084)] ?_
  decide +kernel

theorem step1867 : Forces 13 101 6 [1,0,0,0,2,0,0,0,0,5,4,3] [] Required := by
  refine splitGap ?_ step5098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5099⟩, step5100⟩, step5101⟩, True.intro⟩, step5102⟩, step5103⟩, step5104⟩, step5105⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114 : Forces 13 101 4 [1,0,0,0,0,2,0,0,0,0,0,0] [3] Required := by
  refine priced 18 [(1,p 0x196596594c939889e5962882),(1,p 0x196596534c839879a4922082),(1,p 0x196594d344739869638e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step1868 : Forces 13 101 6 [1,3,0,0,0,2,0,0,0,0,0,0] [5] Required := by
  refine priced 18 [(1,p 0xcb2cb2ca649cc44f2c518828c2),(1,p 0xcb2cb29a641cc3cd24418820c2),(1,p 0xcb2ca69a239cc34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step1869 : Forces 13 101 6 [1,3,5,0,0,2,0,0,0,0,0,0] [] Required := by
  refine priced 10002 [(10,p 0x65965965528e62678e41862083102),(147,p 0x6596595d324e62678e41862083102),(10,p 0x6596595d324e62268c41862083102),(629,p 0x6596595d324e62268c41842082102),(216,p 0x65965955320e61e68841842082102),(216,p 0x6596554d120e61a48841842082102),(245,p 0x196594d13c73986922106),(246,p 0x196574d13c7398314a),(540,p 0x325ad6),(2741,p 0x6318)] ?_
  decide +kernel

theorem step1870 : Forces 13 101 6 [1,3,0,5,0,2,0,0,0,0,0,0] [] Required := by
  refine priced 10004 [(455,p 0x65965965524e62241482c518828c2),(227,p 0x65965955320e61e39482c518820c2),(227,p 0x65965955320e61e394824418820c2),(455,p 0x6596574d120e61a314824418820c2),(1363,p 0x325ad6),(1364,p 0x6318)] ?_
  decide +kernel

theorem step1871 : Forces 13 101 6 [1,3,0,0,5,2,0,0,0,0,0,0] [] Required := by
  refine priced 10000 [(294,p 0x65965965524e612728f34518828c2),(294,p 0x6596595d320e610728f2c518828c2),(294,p 0x6596595d320e610728d2c518828c2),(589,p 0x6596554d11ce60e728b1c318818c2),(1176,p 0x325ad6),(2647,p 0x6318)] ?_
  decide +kernel

theorem step1872 : Forces 13 101 6 [1,3,0,0,0,2,5,0,0,0,0,0] [] Required := by
  refine priced 10005 [(148,p 0x65965964b41c520c4d13c718838c2),(350,p 0x65965954941c4a0c44f24418820c2),(732,p 0x6596594c941c420c3cd24418820c2),(31,p 0x6596554c841c420c3cb1c318818c2),(215,p 0x65965544841c420c3cb1c318818c2),(31,p 0x6595d544841c420c3c91c318818c2),(123,p 0x6595d344841c420c2c91c318818c2),(31,p 0xcb2ba68908388418294a1c318818c2)] ?_
  decide +kernel

theorem step1873 : Forces 13 101 6 [1,3,0,0,0,2,0,5,0,0,0,0] [] Required := by
  refine priced 10000 [(167,p 0x65965931282e51cc4d134618830c2),(333,p 0x65965931282a51cc44f34618830c2),(167,p 0x65965729282641cc3cd24418820c2),(333,p 0x65965729282241cc3cd24418820c2),(333,p 0x65965525282241cc3491c318818c2),(2000,p 0x325ad6)] ?_
  decide +kernel

theorem step1874 : Forces 13 101 6 [1,3,0,0,0,2,0,0,5,0,0,0] [] Required := by
  refine priced 10002 [(26,p 0x65964c524cb259cc5513c718838c2),(394,p 0x65964c524caa51cc4cf34618830c2),(394,p 0x65964c524aa641cc3cd24418820c2),(315,p 0x65964c5249a641cc3cd24418820c2),(26,p 0x6595ca5249a241cc3c91c318818c2),(157,p 0x6595ca52499e39cc3491c318818c2),(27,p 0xcb2b94a4933c7398314a1c318818c2)] ?_
  decide +kernel

theorem step1875 : Forces 13 101 6 [1,3,0,0,0,2,0,0,0,5,0,0] [] Required := by
  refine priced 10 [(1,p 0x659316a2eaa241cc3cd24418820c2),(1,p 0x659316a2eaa241cc3cd24318818c2)] ?_
  decide +kernel

end Pure13L101
