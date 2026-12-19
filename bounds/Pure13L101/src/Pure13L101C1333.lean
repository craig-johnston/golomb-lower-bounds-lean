import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38624 : Forces 13 101 9 [1,0,7,0,5,0,3,0,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step141530 : Forces 13 101 11 [1,8,7,0,5,0,3,0,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step141531 : Forces 13 101 11 [1,8,7,10,5,0,3,0,0,0,4,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step141532 : Forces 13 101 11 [1,8,7,0,5,10,3,0,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step219307 : Forces 13 101 12 [1,8,7,0,5,0,3,10,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step219308 : Forces 13 101 12 [1,8,7,11,5,0,3,10,0,0,4,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step219309 : Forces 13 101 12 [1,8,7,0,5,11,3,10,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step312371 : Forces 13 101 13 [1,8,7,0,5,0,3,10,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step312372 : Forces 13 101 13 [1,8,7,12,5,0,3,10,11,0,4,2] [] Required := by
  refine collision 2 5 6 9 24 ?_
  decide +kernel

theorem step312373 : Forces 13 101 13 [1,8,7,0,5,12,3,10,11,0,4,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step312374 : Forces 13 101 13 [1,8,7,0,5,0,3,10,11,12,4,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step219310 : Forces 13 101 12 [1,8,7,0,5,0,3,10,11,0,4,2] [] Required := by
  refine splitGap ?_ step312371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312372⟩, True.intro⟩, step312373⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219311 : Forces 13 101 12 [1,8,7,0,5,0,3,10,0,11,4,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step141533 : Forces 13 101 11 [1,8,7,0,5,0,3,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step219307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step219308⟩, True.intro⟩, step219309⟩, True.intro⟩, True.intro⟩, step219310⟩, step219311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219312 : Forces 13 101 12 [1,8,7,0,5,0,3,0,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step219313 : Forces 13 101 12 [1,8,7,11,5,0,3,0,10,0,4,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step219314 : Forces 13 101 12 [1,8,7,0,5,11,3,0,10,0,4,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step312375 : Forces 13 101 13 [1,8,7,0,5,0,3,11,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step312376 : Forces 13 101 13 [1,8,7,12,5,0,3,11,10,0,4,2] [] Required := by
  refine collision 2 5 6 9 24 ?_
  decide +kernel

theorem step312377 : Forces 13 101 13 [1,8,7,0,5,12,3,11,10,0,4,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step312378 : Forces 13 101 13 [1,8,7,0,5,0,3,11,10,12,4,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step219315 : Forces 13 101 12 [1,8,7,0,5,0,3,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step312375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312376⟩, True.intro⟩, step312377⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219316 : Forces 13 101 12 [1,8,7,0,5,0,3,0,10,11,4,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step141534 : Forces 13 101 11 [1,8,7,0,5,0,3,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step219312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step219313⟩, True.intro⟩, step219314⟩, True.intro⟩, step219315⟩, True.intro⟩, step219316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141535 : Forces 13 101 11 [1,8,7,0,5,0,3,0,0,10,4,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step80933 : Forces 13 101 10 [1,8,7,0,5,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step141530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141531⟩, True.intro⟩, step141532⟩, True.intro⟩, step141533⟩, step141534⟩, step141535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38625 : Forces 13 101 9 [1,8,7,0,5,0,3,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step80933
  decide +kernel

theorem step38626 : Forces 13 101 9 [1,0,7,8,5,0,3,0,0,0,4,2] [] Required := by
  refine priced 40 [(2,p 0x32cb2620e44831441881cc3162882),(2,p 0x19653250722398a1cc4162882),(1,p 0xcaa992838f1cc5162882)] ?_
  decide +kernel

theorem step80934 : Forces 13 101 10 [1,0,7,0,5,8,3,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step80935 : Forces 13 101 10 [1,9,7,0,5,8,3,0,0,0,4,2] [] Required := by
  refine collision 1 3 4 7 16 ?_
  decide +kernel

theorem step80936 : Forces 13 101 10 [1,0,7,9,5,8,3,0,0,0,4,2] [] Required := by
  refine collision 2 4 4 7 16 ?_
  decide +kernel

theorem step80937 : Forces 13 101 10 [1,0,7,0,5,8,3,9,0,0,4,2] [] Required := by
  refine priced 10002 [(152,p 0x1964c4a0624e312614929320831e3882),(252,p 0x1964c4a0624e312612929120831a3082),(1263,p 0x32992940910830e1882),(303,p 0x4a5210840a1082)] ?_
  decide +kernel

theorem step141536 : Forces 13 101 11 [1,0,7,0,5,8,3,0,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step141537 : Forces 13 101 11 [1,10,7,0,5,8,3,0,9,0,4,2] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step141538 : Forces 13 101 11 [1,0,7,10,5,8,3,0,9,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step141539 : Forces 13 101 11 [1,0,7,0,5,8,3,10,9,0,4,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step141540 : Forces 13 101 11 [1,0,7,0,5,8,3,0,9,10,4,2] [] Required := by
  refine collision 4 7 9 12 16 ?_
  decide +kernel

theorem step80938 : Forces 13 101 10 [1,0,7,0,5,8,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step141536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141537⟩, True.intro⟩, step141538⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141539⟩, True.intro⟩, step141540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80939 : Forces 13 101 10 [1,0,7,0,5,8,3,0,0,9,4,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step38627 : Forces 13 101 9 [1,0,7,0,5,8,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step80934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80935⟩, True.intro⟩, step80936⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80937⟩, step80938⟩, step80939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80940 : Forces 13 101 10 [1,0,7,0,5,0,3,8,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step312379 : Forces 13 101 13 [1,9,7,0,5,0,3,8,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step312380 : Forces 13 101 13 [1,9,7,12,5,0,3,8,0,0,4,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step312381 : Forces 13 101 13 [1,9,7,0,5,12,3,8,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step383317 : Forces 13 101 14 [1,9,7,0,5,0,3,8,12,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step383318 : Forces 13 101 14 [1,9,7,13,5,0,3,8,12,0,4,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step383319 : Forces 13 101 14 [1,9,7,0,5,13,3,8,12,0,4,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step383320 : Forces 13 101 14 [1,9,7,0,5,0,3,8,12,13,4,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step312382 : Forces 13 101 13 [1,9,7,0,5,0,3,8,12,0,4,2] [] Required := by
  refine splitGap ?_ step383317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383318⟩, True.intro⟩, step383319⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312383 : Forces 13 101 13 [1,9,7,0,5,0,3,8,0,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step219317 : Forces 13 101 12 [1,9,7,0,5,0,3,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step312379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312380⟩, True.intro⟩, step312381⟩, True.intro⟩, True.intro⟩, step312382⟩, step312383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141541 : Forces 13 101 11 [1,9,7,0,5,0,3,8,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step219317
  decide +kernel

theorem step80941 : Forces 13 101 10 [1,9,7,0,5,0,3,8,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step141541
  decide +kernel

theorem step80942 : Forces 13 101 10 [1,0,7,9,5,0,3,8,0,0,4,2] [] Required := by
  refine priced 10004 [(417,p 0x1964c4a0624e4c831441881cc3162882),(625,p 0xcb25250252722418a1cc4162882),(208,p 0x1925290e1882),(417,p 0xa1082)] ?_
  decide +kernel

theorem step80943 : Forces 13 101 10 [1,0,7,0,5,9,3,8,0,0,4,2] [] Required := by
  refine priced 10002 [(152,p 0x1964c4a0624e312614929320831e3882),(252,p 0x1964c4a0624e312612929120831a3082),(1263,p 0x32992940910830e1882),(303,p 0x4a5210840a1082)] ?_
  decide +kernel

theorem step80944 : Forces 13 101 10 [1,0,7,0,5,0,3,8,9,0,4,2] [] Required := by
  refine priced 9998 [(625,p 0x19314918a40c51c99262911c83162882),(208,p 0x19314918a40c51c992628d1483162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step141542 : Forces 13 101 11 [1,0,7,0,5,0,3,8,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step141543 : Forces 13 101 11 [1,10,7,0,5,0,3,8,0,9,4,2] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step141544 : Forces 13 101 11 [1,0,7,10,5,0,3,8,0,9,4,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step141545 : Forces 13 101 11 [1,0,7,0,5,10,3,8,0,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step141546 : Forces 13 101 11 [1,0,7,0,5,0,3,8,10,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step80945 : Forces 13 101 10 [1,0,7,0,5,0,3,8,0,9,4,2] [] Required := by
  refine splitGap ?_ step141542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141543⟩, True.intro⟩, step141544⟩, True.intro⟩, step141545⟩, True.intro⟩, True.intro⟩, step141546⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38628 : Forces 13 101 9 [1,0,7,0,5,0,3,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step80940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80941⟩, True.intro⟩, step80942⟩, True.intro⟩, step80943⟩, True.intro⟩, True.intro⟩, step80944⟩, step80945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80946 : Forces 13 101 10 [1,0,7,0,5,0,3,0,8,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step219318 : Forces 13 101 12 [1,9,7,0,5,0,3,0,8,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step219319 : Forces 13 101 12 [1,9,7,11,5,0,3,0,8,0,4,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step219320 : Forces 13 101 12 [1,9,7,0,5,11,3,0,8,0,4,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step312384 : Forces 13 101 13 [1,9,7,0,5,0,3,11,8,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step312385 : Forces 13 101 13 [1,9,7,12,5,0,3,11,8,0,4,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step312386 : Forces 13 101 13 [1,9,7,0,5,12,3,11,8,0,4,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step312387 : Forces 13 101 13 [1,9,7,0,5,0,3,11,8,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step219321 : Forces 13 101 12 [1,9,7,0,5,0,3,11,8,0,4,2] [] Required := by
  refine splitGap ?_ step312384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312385⟩, True.intro⟩, step312386⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219322 : Forces 13 101 12 [1,9,7,0,5,0,3,0,8,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step141547 : Forces 13 101 11 [1,9,7,0,5,0,3,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step219318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step219319⟩, True.intro⟩, step219320⟩, True.intro⟩, step219321⟩, True.intro⟩, step219322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80947 : Forces 13 101 10 [1,9,7,0,5,0,3,0,8,0,4,2] [] Required := by
  refine advance 0 2 ?_ step141547
  decide +kernel

theorem step80948 : Forces 13 101 10 [1,0,7,9,5,0,3,0,8,0,4,2] [] Required := by
  refine priced 10000 [(517,p 0x193149325a0e4c831439881cc3162882),(604,p 0xc98a493250722398a18c4162882),(86,p 0x64a52499283911cc5122082),(86,p 0x64a524992838f18c5122082)] ?_
  decide +kernel

theorem step141548 : Forces 13 101 11 [1,0,7,0,5,9,3,0,8,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step141549 : Forces 13 101 11 [1,10,7,0,5,9,3,0,8,0,4,2] [] Required := by
  refine collision 1 3 4 7 17 ?_
  decide +kernel

theorem step141550 : Forces 13 101 11 [1,0,7,10,5,9,3,0,8,0,4,2] [] Required := by
  refine collision 2 4 4 7 17 ?_
  decide +kernel

theorem step141551 : Forces 13 101 11 [1,0,7,0,5,9,3,10,8,0,4,2] [] Required := by
  refine priced 80 [(2,p 0xc98a48c520628e314614a2911c831e3882),(4,p 0x19314914a40f1883122082),(5,p 0xc94a48910830e1882)] ?_
  decide +kernel

theorem step141552 : Forces 13 101 11 [1,0,7,0,5,9,3,0,8,10,4,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step80949 : Forces 13 101 10 [1,0,7,0,5,9,3,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step141548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141549⟩, True.intro⟩, step141550⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141551⟩, True.intro⟩, step141552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80950 : Forces 13 101 10 [1,0,7,0,5,0,3,9,8,0,4,2] [] Required := by
  refine priced 9998 [(625,p 0x19314918a40c51c99262911c83162882),(208,p 0x19314918a40c51c992628d1483162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step80951 : Forces 13 101 10 [1,0,7,0,5,0,3,0,8,9,4,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step38629 : Forces 13 101 9 [1,0,7,0,5,0,3,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step80946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80947⟩, True.intro⟩, step80948⟩, True.intro⟩, step80949⟩, True.intro⟩, step80950⟩, True.intro⟩, step80951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80952 : Forces 13 101 10 [1,0,7,0,5,0,3,0,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step219323 : Forces 13 101 12 [1,9,7,0,5,0,3,0,0,8,4,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step219324 : Forces 13 101 12 [1,9,7,11,5,0,3,0,0,8,4,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step219325 : Forces 13 101 12 [1,9,7,0,5,11,3,0,0,8,4,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step219326 : Forces 13 101 12 [1,9,7,0,5,0,3,11,0,8,4,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step219327 : Forces 13 101 12 [1,9,7,0,5,0,3,0,11,8,4,2] [] Required := by
  refine priced 4 [(1,p 0x992838f1cc5162906)] ?_
  decide +kernel

theorem step141553 : Forces 13 101 11 [1,9,7,0,5,0,3,0,0,8,4,2] [] Required := by
  refine splitGap ?_ step219323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step219324⟩, True.intro⟩, step219325⟩, True.intro⟩, step219326⟩, step219327⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80953 : Forces 13 101 10 [1,9,7,0,5,0,3,0,0,8,4,2] [] Required := by
  refine advance 0 2 ?_ step141553
  decide +kernel

theorem step80954 : Forces 13 101 10 [1,0,7,9,5,0,3,0,0,8,4,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step80955 : Forces 13 101 10 [1,0,7,0,5,9,3,0,0,8,4,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step80956 : Forces 13 101 10 [1,0,7,0,5,0,3,9,0,8,4,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step80957 : Forces 13 101 10 [1,0,7,0,5,0,3,0,9,8,4,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step38630 : Forces 13 101 9 [1,0,7,0,5,0,3,0,0,8,4,2] [] Required := by
  refine splitGap ?_ step80952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80953⟩, True.intro⟩, step80954⟩, True.intro⟩, step80955⟩, True.intro⟩, step80956⟩, step80957⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17364 : Forces 13 101 8 [1,0,7,0,5,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step38624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38625⟩, True.intro⟩, step38626⟩, True.intro⟩, step38627⟩, True.intro⟩, step38628⟩, step38629⟩, step38630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38631 : Forces 13 101 9 [1,0,0,7,5,0,3,0,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c99062873105962882),(1,p 0x6594c941c88e62863104922082),(1,p 0x329a6420e3c631438e1882)] ?_
  decide +kernel

theorem step141554 : Forces 13 101 11 [1,8,0,7,5,0,3,0,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step141555 : Forces 13 101 11 [1,8,10,7,5,0,3,0,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x19653250722398a),(1,p 0x19553250722398a)] ?_
  decide +kernel

theorem step141556 : Forces 13 101 11 [1,8,0,7,5,10,3,0,0,0,4,2] [] Required := by
  refine priced 16 [(2,p 0xcb29928388418420a2c418820c2),(1,p 0x65344841c18c6),(1,p 0x55344841c18c6)] ?_
  decide +kernel

theorem step219328 : Forces 13 101 12 [1,8,0,7,5,0,3,10,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step219329 : Forces 13 101 12 [1,8,11,7,5,0,3,10,0,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x196494a04a4e4473143188)] ?_
  decide +kernel

theorem step219330 : Forces 13 101 12 [1,8,0,7,5,11,3,10,0,0,4,2] [] Required := by
  refine priced 9996 [(526,p 0xcb2625031271493094944a4844718838c2),(1579,p 0x5c94a418c6)] ?_
  decide +kernel

theorem step219331 : Forces 13 101 12 [1,8,0,7,5,0,3,10,11,0,4,2] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520628e4c931441883c518828c2),(416,p 0xc98a48c520628e4c8314418834518828c2),(1250,p 0x18c6)] ?_
  decide +kernel

theorem step421675 : Forces 13 101 15 [1,8,0,7,5,0,3,10,0,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step447548 : Forces 13 101 17 [1,8,14,7,5,0,3,10,0,11,4,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step447549 : Forces 13 101 17 [1,8,14,7,5,16,3,10,0,11,4,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step447550 : Forces 13 101 17 [1,8,14,7,5,0,3,10,16,11,4,2] [] Required := by
  refine collision 2 5 7 9 26 ?_
  decide +kernel

theorem step440033 : Forces 13 101 16 [1,8,14,7,5,0,3,10,0,11,4,2] [] Required := by
  refine splitGap ?_ step447548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447549⟩, True.intro⟩, True.intro⟩, step447550⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421676 : Forces 13 101 15 [1,8,14,7,5,0,3,10,0,11,4,2] [] Required := by
  refine advance 9 11 ?_ step440033
  decide +kernel

theorem step421677 : Forces 13 101 15 [1,8,0,7,5,14,3,10,0,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step421678 : Forces 13 101 15 [1,8,0,7,5,0,3,10,14,11,4,2] [] Required := by
  refine priced 9 [(1,p 0x44831441882c518828c2)] ?_
  decide +kernel

theorem step383321 : Forces 13 101 14 [1,8,0,7,5,0,3,10,0,11,4,2] [] Required := by
  refine splitGap ?_ step421675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421676⟩, True.intro⟩, True.intro⟩, step421677⟩, True.intro⟩, True.intro⟩, step421678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312388 : Forces 13 101 13 [1,8,0,7,5,0,3,10,0,11,4,2] [] Required := by
  refine advance 6 8 ?_ step383321
  decide +kernel

theorem step219332 : Forces 13 101 12 [1,8,0,7,5,0,3,10,0,11,4,2] [] Required := by
  refine advance 3 5 ?_ step312388
  decide +kernel

theorem step141557 : Forces 13 101 11 [1,8,0,7,5,0,3,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step219328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219329⟩, True.intro⟩, True.intro⟩, step219330⟩, True.intro⟩, True.intro⟩, step219331⟩, step219332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219333 : Forces 13 101 12 [1,8,0,7,5,0,3,0,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step219334 : Forces 13 101 12 [1,8,11,7,5,0,3,0,10,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step219335 : Forces 13 101 12 [1,8,0,7,5,11,3,0,10,0,4,2] [] Required := by
  refine priced 9997 [(185,p 0xc98a499310712830941442083c518828c2),(741,p 0x64c5249928388418420a2c418820c2),(555,p 0x3262924c941c420c2c318818c2)] ?_
  decide +kernel

theorem step383322 : Forces 13 101 14 [1,8,0,7,5,0,3,11,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step383323 : Forces 13 101 14 [1,8,13,7,5,0,3,11,10,0,4,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step383324 : Forces 13 101 14 [1,8,0,7,5,13,3,11,10,0,4,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step383325 : Forces 13 101 14 [1,8,0,7,5,0,3,11,10,13,4,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step312389 : Forces 13 101 13 [1,8,0,7,5,0,3,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step383322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383323⟩, True.intro⟩, True.intro⟩, step383324⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219336 : Forces 13 101 12 [1,8,0,7,5,0,3,11,10,0,4,2] [] Required := by
  refine advance 3 5 ?_ step312389
  decide +kernel

theorem step383326 : Forces 13 101 14 [1,8,0,7,5,0,3,0,10,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step383327 : Forces 13 101 14 [1,8,13,7,5,0,3,0,10,11,4,2] [] Required := by
  refine collision 2 5 8 11 25 ?_
  decide +kernel

theorem step383328 : Forces 13 101 14 [1,8,0,7,5,13,3,0,10,11,4,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step383329 : Forces 13 101 14 [1,8,0,7,5,0,3,13,10,11,4,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step312390 : Forces 13 101 13 [1,8,0,7,5,0,3,0,10,11,4,2] [] Required := by
  refine splitGap ?_ step383326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383327⟩, True.intro⟩, True.intro⟩, step383328⟩, True.intro⟩, step383329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219337 : Forces 13 101 12 [1,8,0,7,5,0,3,0,10,11,4,2] [] Required := by
  refine advance 3 5 ?_ step312390
  decide +kernel

theorem step141558 : Forces 13 101 11 [1,8,0,7,5,0,3,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step219333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219334⟩, True.intro⟩, True.intro⟩, step219335⟩, True.intro⟩, step219336⟩, True.intro⟩, step219337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219338 : Forces 13 101 12 [1,8,0,7,5,0,3,0,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step219339 : Forces 13 101 12 [1,8,11,7,5,0,3,0,0,10,4,2] [] Required := by
  refine priced 6 [(1,p 0xca64a0e4473143188)] ?_
  decide +kernel

theorem step219340 : Forces 13 101 12 [1,8,0,7,5,11,3,0,0,10,4,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step219341 : Forces 13 101 12 [1,8,0,7,5,0,3,11,0,10,4,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step383330 : Forces 13 101 14 [1,8,0,7,5,0,3,0,11,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step383331 : Forces 13 101 14 [1,8,13,7,5,0,3,0,11,10,4,2] [] Required := by
  refine collision 2 5 8 11 25 ?_
  decide +kernel

theorem step383332 : Forces 13 101 14 [1,8,0,7,5,13,3,0,11,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step383333 : Forces 13 101 14 [1,8,0,7,5,0,3,13,11,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step312391 : Forces 13 101 13 [1,8,0,7,5,0,3,0,11,10,4,2] [] Required := by
  refine splitGap ?_ step383330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383331⟩, True.intro⟩, True.intro⟩, step383332⟩, True.intro⟩, step383333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219342 : Forces 13 101 12 [1,8,0,7,5,0,3,0,11,10,4,2] [] Required := by
  refine advance 3 5 ?_ step312391
  decide +kernel

theorem step141559 : Forces 13 101 11 [1,8,0,7,5,0,3,0,0,10,4,2] [] Required := by
  refine splitGap ?_ step219338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219339⟩, True.intro⟩, True.intro⟩, step219340⟩, True.intro⟩, step219341⟩, step219342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80958 : Forces 13 101 10 [1,8,0,7,5,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step141554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141555⟩, True.intro⟩, True.intro⟩, step141556⟩, True.intro⟩, step141557⟩, step141558⟩, step141559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38632 : Forces 13 101 9 [1,8,0,7,5,0,3,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step80958
  decide +kernel

theorem step38633 : Forces 13 101 9 [1,0,8,7,5,0,3,0,0,0,4,2] [] Required := by
  refine priced 40 [(2,p 0x32cb2620e44831441881cc3162882),(2,p 0x19653250722398a1cc4162882),(1,p 0xcaa992838f1cc5162882)] ?_
  decide +kernel

theorem step38634 : Forces 13 101 9 [1,0,0,7,5,8,3,0,0,0,4,2] [] Required := by
  refine priced 9999 [(294,p 0x32cb2620e290612828841089e3882),(882,p 0xcb299283884184922082),(295,p 0x194d121070a1082)] ?_
  decide +kernel

theorem step38635 : Forces 13 101 9 [1,0,0,7,5,0,3,8,0,0,4,2] [] Required := by
  refine priced 33 [(2,p 0x32c98940c49c99062883107962882),(1,p 0x32c94940949c89062883105962882),(2,p 0xa52838a1082)] ?_
  decide +kernel

theorem step80959 : Forces 13 101 10 [1,0,0,7,5,0,3,0,8,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step219343 : Forces 13 101 12 [1,9,0,7,5,0,3,0,8,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step219344 : Forces 13 101 12 [1,9,11,7,5,0,3,0,8,0,4,2] [] Required := by
  refine priced 10004 [(313,p 0x32629264c41c99262883103986),(312,p 0x1931492a520e4473143988),(625,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step219345 : Forces 13 101 12 [1,9,0,7,5,11,3,0,8,0,4,2] [] Required := by
  refine priced 9997 [(185,p 0xc98a499310712830941442083c518828c2),(741,p 0x64c5249928388418420a2c418820c2),(555,p 0x3262924c941c420c2c318818c2)] ?_
  decide +kernel

theorem step219346 : Forces 13 101 12 [1,9,0,7,5,0,3,11,8,0,4,2] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520628e4c931441883c518828c2),(416,p 0xc98a48c520628e4c8314418834518828c2),(1250,p 0x18c6)] ?_
  decide +kernel

theorem step383334 : Forces 13 101 14 [1,9,0,7,5,0,3,0,8,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step383335 : Forces 13 101 14 [1,9,13,7,5,0,3,0,8,11,4,2] [] Required := by
  refine collision 2 5 8 12 25 ?_
  decide +kernel

theorem step383336 : Forces 13 101 14 [1,9,0,7,5,13,3,0,8,11,4,2] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step383337 : Forces 13 101 14 [1,9,0,7,5,0,3,13,8,11,4,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step312392 : Forces 13 101 13 [1,9,0,7,5,0,3,0,8,11,4,2] [] Required := by
  refine splitGap ?_ step383334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383335⟩, True.intro⟩, True.intro⟩, step383336⟩, True.intro⟩, step383337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219347 : Forces 13 101 12 [1,9,0,7,5,0,3,0,8,11,4,2] [] Required := by
  refine advance 3 5 ?_ step312392
  decide +kernel

theorem step141560 : Forces 13 101 11 [1,9,0,7,5,0,3,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step219343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219344⟩, True.intro⟩, True.intro⟩, step219345⟩, True.intro⟩, step219346⟩, True.intro⟩, step219347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80960 : Forces 13 101 10 [1,9,0,7,5,0,3,0,8,0,4,2] [] Required := by
  refine advance 0 2 ?_ step141560
  decide +kernel

theorem step80961 : Forces 13 101 10 [1,0,9,7,5,0,3,0,8,0,4,2] [] Required := by
  refine priced 10000 [(517,p 0x193149325a0e4c831439881cc3162882),(604,p 0xc98a493250722398a18c4162882),(86,p 0x64a52499283911cc5122082),(86,p 0x64a524992838f18c5122082)] ?_
  decide +kernel

theorem step80962 : Forces 13 101 10 [1,0,0,7,5,9,3,0,8,0,4,2] [] Required := by
  refine collision 3 5 5 7 12 ?_
  decide +kernel

theorem step80963 : Forces 13 101 10 [1,0,0,7,5,0,3,9,8,0,4,2] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step80964 : Forces 13 101 10 [1,0,0,7,5,0,3,0,8,9,4,2] [] Required := by
  refine priced 10004 [(417,p 0x64c41c89062873105962882),(416,p 0x4c941c78e628731058e1882),(834,p 0x4c941c78e628631058e1882)] ?_
  decide +kernel

theorem step38636 : Forces 13 101 9 [1,0,0,7,5,0,3,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step80959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80960⟩, step80961⟩, True.intro⟩, True.intro⟩, step80962⟩, True.intro⟩, step80963⟩, True.intro⟩, step80964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38637 : Forces 13 101 9 [1,0,0,7,5,0,3,0,0,8,4,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step17365 : Forces 13 101 8 [1,0,0,7,5,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step38631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38632⟩, step38633⟩, True.intro⟩, True.intro⟩, step38634⟩, True.intro⟩, step38635⟩, step38636⟩, step38637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17366 : Forces 13 101 8 [1,0,0,0,5,7,3,0,0,0,4,2] [] Required := by
  refine priced 10000 [(147,p 0x65964c41c520c25052279e3882),(1029,p 0x6594c941c420c21051e58e1882),(148,p 0x194d321071638e1882),(441,p 0x194d121071638e1882),(147,p 0x55321081238a1082),(735,p 0x94a438a1082)] ?_
  decide +kernel

end Pure13L101
