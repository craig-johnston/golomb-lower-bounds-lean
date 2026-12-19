import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5707 : Forces 13 101 7 [1,0,0,0,5,0,2,0,0,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xcb2c92839320c51e5962882),(1,p 0xcb299283911cc51a4922082),(1,p 0xca6990838f18c51638e1882)] ?_
  decide +kernel

theorem step5708 : Forces 13 101 7 [1,6,0,0,5,0,2,0,0,0,4,3] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step27596 : Forces 13 101 9 [1,0,6,0,5,0,2,0,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step111944 : Forces 13 101 11 [1,8,6,0,5,0,2,0,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step111945 : Forces 13 101 11 [1,8,6,10,5,0,2,0,0,0,4,3] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step111946 : Forces 13 101 11 [1,8,6,0,5,10,2,0,0,0,4,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step179637 : Forces 13 101 12 [1,8,6,0,5,0,2,10,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step179638 : Forces 13 101 12 [1,8,6,11,5,0,2,10,0,0,4,3] [] Required := by
  refine priced 4 [(1,p 0xcaa4a50252722318a)] ?_
  decide +kernel

theorem step179639 : Forces 13 101 12 [1,8,6,0,5,11,2,10,0,0,4,3] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a02908),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step357231 : Forces 13 101 14 [1,8,6,0,5,0,2,10,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step357232 : Forces 13 101 14 [1,8,6,13,5,0,2,10,11,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x19314922398a),(1,p 0x19294922398a)] ?_
  decide +kernel

theorem step357233 : Forces 13 101 14 [1,8,6,0,5,13,2,10,11,0,4,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step445078 : Forces 13 101 17 [1,8,6,0,5,0,2,10,11,13,4,3] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step445079 : Forces 13 101 17 [1,8,6,16,5,0,2,10,11,13,4,3] [] Required := by
  refine collision 0 4 8 12 31 ?_
  decide +kernel

theorem step445080 : Forces 13 101 17 [1,8,6,0,5,16,2,10,11,13,4,3] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step433796 : Forces 13 101 16 [1,8,6,0,5,0,2,10,11,13,4,3] [] Required := by
  refine splitGap ?_ step445078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445079⟩, True.intro⟩, step445080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408001 : Forces 13 101 15 [1,8,6,0,5,0,2,10,11,13,4,3] [] Required := by
  refine advance 0 3 ?_ step433796
  decide +kernel

theorem step357234 : Forces 13 101 14 [1,8,6,0,5,0,2,10,11,13,4,3] [] Required := by
  refine advance 1 3 ?_ step408001
  decide +kernel

theorem step267596 : Forces 13 101 13 [1,8,6,0,5,0,2,10,11,0,4,3] [] Required := by
  refine splitGap ?_ step357231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357232⟩, True.intro⟩, step357233⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179640 : Forces 13 101 12 [1,8,6,0,5,0,2,10,11,0,4,3] [] Required := by
  refine advance 6 8 ?_ step267596
  decide +kernel

theorem step179641 : Forces 13 101 12 [1,8,6,0,5,0,2,10,0,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step111947 : Forces 13 101 11 [1,8,6,0,5,0,2,10,0,0,4,3] [] Required := by
  refine splitGap ?_ step179637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179638⟩, True.intro⟩, step179639⟩, True.intro⟩, True.intro⟩, step179640⟩, step179641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179642 : Forces 13 101 12 [1,8,6,0,5,0,2,0,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step179643 : Forces 13 101 12 [1,8,6,11,5,0,2,0,10,0,4,3] [] Required := by
  refine priced 10003 [(417,p 0x32629264c41c99262873103986),(833,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step179644 : Forces 13 101 12 [1,8,6,0,5,11,2,0,10,0,4,3] [] Required := by
  refine priced 5000 [(238,p 0xc98a493250712830841478e41852082902),(238,p 0x18a5112107162106),(1429,p 0x5a9444841c2108)] ?_
  decide +kernel

theorem step267597 : Forces 13 101 13 [1,8,6,0,5,0,2,11,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step267598 : Forces 13 101 13 [1,8,6,12,5,0,2,11,10,0,4,3] [] Required := by
  refine collision 2 5 6 9 23 ?_
  decide +kernel

theorem step267599 : Forces 13 101 13 [1,8,6,0,5,12,2,11,10,0,4,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step267600 : Forces 13 101 13 [1,8,6,0,5,0,2,11,10,12,4,3] [] Required := by
  refine priced 4 [(1,p 0xf1cc5162906)] ?_
  decide +kernel

theorem step179645 : Forces 13 101 12 [1,8,6,0,5,0,2,11,10,0,4,3] [] Required := by
  refine splitGap ?_ step267597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267598⟩, True.intro⟩, step267599⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179646 : Forces 13 101 12 [1,8,6,0,5,0,2,0,10,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step111948 : Forces 13 101 11 [1,8,6,0,5,0,2,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step179642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179643⟩, True.intro⟩, step179644⟩, True.intro⟩, step179645⟩, True.intro⟩, step179646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111949 : Forces 13 101 11 [1,8,6,0,5,0,2,0,0,10,4,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step59491 : Forces 13 101 10 [1,8,6,0,5,0,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step111944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111945⟩, True.intro⟩, step111946⟩, True.intro⟩, step111947⟩, step111948⟩, step111949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27597 : Forces 13 101 9 [1,8,6,0,5,0,2,0,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step59491
  decide +kernel

theorem step27598 : Forces 13 101 9 [1,0,6,8,5,0,2,0,0,0,4,3] [] Required := by
  refine priced 10002 [(156,p 0x32cb2620e4c8314418820c3162882),(157,p 0x32cae520e4c8314418820c3162882),(156,p 0x32cae520e44831441881cc3162882),(156,p 0x19653250722398a18c4122082),(781,p 0xcae992838f1cc5122082),(157,p 0x329a2420e18c60e1882)] ?_
  decide +kernel

theorem step27599 : Forces 13 101 9 [1,0,6,0,5,8,2,0,0,0,4,3] [] Required := by
  refine priced 10001 [(625,p 0x32caa520e250612828f1c83162882),(417,p 0x19653250710830b14830e1882),(833,p 0x329a2420e10840e1882)] ?_
  decide +kernel

theorem step59492 : Forces 13 101 10 [1,0,6,0,5,0,2,8,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step59493 : Forces 13 101 10 [1,9,6,0,5,0,2,8,0,0,4,3] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step59494 : Forces 13 101 10 [1,0,6,9,5,0,2,8,0,0,4,3] [] Required := by
  refine priced 10004 [(417,p 0x1964c4a0624e4c831441881cc3162882),(833,p 0x65525281293911cc5122082),(417,p 0x194c94a04a4e1cc60e1882)] ?_
  decide +kernel

theorem step59495 : Forces 13 101 10 [1,0,6,0,5,9,2,8,0,0,4,3] [] Required := by
  refine priced 10000 [(313,p 0x1964c4a0624e312612929120831e3882),(138,p 0xcb2625031271693111c83162882),(487,p 0x653252812938910830e1882),(312,p 0xc92948910830e1882),(486,p 0xb92948910830e1882)] ?_
  decide +kernel

theorem step59496 : Forces 13 101 10 [1,0,6,0,5,0,2,8,9,0,4,3] [] Required := by
  refine priced 10000 [(385,p 0x19314918a40c51c99262911c83162882),(384,p 0x19314918a40c51c990628f1883162882),(385,p 0x2d4a10630910830e1882)] ?_
  decide +kernel

theorem step179647 : Forces 13 101 12 [1,0,6,0,5,0,2,8,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step408002 : Forces 13 101 15 [1,11,6,0,5,0,2,8,0,9,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step408003 : Forces 13 101 15 [1,11,6,14,5,0,2,8,0,9,4,3] [] Required := by
  refine priced 9998 [(714,p 0xc98940c49c89062873103986),(1429,p 0x94a4398c)] ?_
  decide +kernel

theorem step408004 : Forces 13 101 15 [1,11,6,0,5,14,2,8,0,9,4,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step408005 : Forces 13 101 15 [1,11,6,0,5,0,2,8,14,9,4,3] [] Required := by
  refine priced 10000 [(714,p 0x44831458a41852082902),(1429,p 0xf1cc5162106)] ?_
  decide +kernel

theorem step357235 : Forces 13 101 14 [1,11,6,0,5,0,2,8,0,9,4,3] [] Required := by
  refine splitGap ?_ step408002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408003⟩, True.intro⟩, step408004⟩, True.intro⟩, True.intro⟩, step408005⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267601 : Forces 13 101 13 [1,11,6,0,5,0,2,8,0,9,4,3] [] Required := by
  refine advance 9 11 ?_ step357235
  decide +kernel

theorem step179648 : Forces 13 101 12 [1,11,6,0,5,0,2,8,0,9,4,3] [] Required := by
  refine advance 0 2 ?_ step267601
  decide +kernel

theorem step179649 : Forces 13 101 12 [1,0,6,11,5,0,2,8,0,9,4,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step179650 : Forces 13 101 12 [1,0,6,0,5,11,2,8,0,9,4,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step179651 : Forces 13 101 12 [1,0,6,0,5,0,2,8,11,9,4,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step111950 : Forces 13 101 11 [1,0,6,0,5,0,2,8,0,9,4,3] [] Required := by
  refine splitGap ?_ step179647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step179648⟩, True.intro⟩, step179649⟩, True.intro⟩, step179650⟩, True.intro⟩, True.intro⟩, step179651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59497 : Forces 13 101 10 [1,0,6,0,5,0,2,8,0,9,4,3] [] Required := by
  refine advance 6 8 ?_ step111950
  decide +kernel

theorem step27600 : Forces 13 101 9 [1,0,6,0,5,0,2,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step59492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step59493⟩, True.intro⟩, step59494⟩, True.intro⟩, step59495⟩, True.intro⟩, True.intro⟩, step59496⟩, step59497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59498 : Forces 13 101 10 [1,0,6,0,5,0,2,0,8,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step179652 : Forces 13 101 12 [1,9,6,0,5,0,2,0,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step179653 : Forces 13 101 12 [1,9,6,11,5,0,2,0,8,0,4,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step179654 : Forces 13 101 12 [1,9,6,0,5,11,2,0,8,0,4,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step179655 : Forces 13 101 12 [1,9,6,0,5,0,2,11,8,0,4,3] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c931478e41852082902)] ?_
  decide +kernel

theorem step179656 : Forces 13 101 12 [1,9,6,0,5,0,2,0,8,11,4,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step111951 : Forces 13 101 11 [1,9,6,0,5,0,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step179652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179653⟩, True.intro⟩, step179654⟩, True.intro⟩, step179655⟩, True.intro⟩, step179656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59499 : Forces 13 101 10 [1,9,6,0,5,0,2,0,8,0,4,3] [] Required := by
  refine advance 0 2 ?_ step111951
  decide +kernel

theorem step59500 : Forces 13 101 10 [1,0,6,9,5,0,2,0,8,0,4,3] [] Required := by
  refine priced 10002 [(124,p 0x19314932620e4c9314498824c3224082),(299,p 0x19314932620e4c831439881cc3162882),(348,p 0xc98a493250722398a18c4162882),(125,p 0x64c524992838f1cc5162882),(348,p 0x64c524992838f1cc5122082)] ?_
  decide +kernel

theorem step59501 : Forces 13 101 10 [1,0,6,0,5,9,2,0,8,0,4,3] [] Required := by
  refine priced 20 [(1,p 0x1931492a520e250612828f1c83162882),(2,p 0xc98a493250710830b14830e1882),(2,p 0xa1082)] ?_
  decide +kernel

theorem step59502 : Forces 13 101 10 [1,0,6,0,5,0,2,9,8,0,4,3] [] Required := by
  refine priced 10000 [(385,p 0x19314918a40c51c99262911c83162882),(384,p 0x19314918a40c51c990628f1883162882),(385,p 0x2d4a10630910830e1882)] ?_
  decide +kernel

theorem step59503 : Forces 13 101 10 [1,0,6,0,5,0,2,0,8,9,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step27601 : Forces 13 101 9 [1,0,6,0,5,0,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step59498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step59499⟩, True.intro⟩, step59500⟩, True.intro⟩, step59501⟩, True.intro⟩, step59502⟩, True.intro⟩, step59503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59504 : Forces 13 101 10 [1,0,6,0,5,0,2,0,0,8,4,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step59505 : Forces 13 101 10 [1,9,6,0,5,0,2,0,0,8,4,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step59506 : Forces 13 101 10 [1,0,6,9,5,0,2,0,0,8,4,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step59507 : Forces 13 101 10 [1,0,6,0,5,9,2,0,0,8,4,3] [] Required := by
  refine priced 10000 [(53,p 0xcb2620e310618829120831e3882),(319,p 0xca64a0e210610828f14830e1882),(745,p 0x653250710830b14830e1882),(319,p 0x653210710830b14830e1882),(958,p 0x26890838b10830e1882)] ?_
  decide +kernel

theorem step111952 : Forces 13 101 11 [1,0,6,0,5,0,2,9,0,8,4,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step111953 : Forces 13 101 11 [1,10,6,0,5,0,2,9,0,8,4,3] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step111954 : Forces 13 101 11 [1,0,6,10,5,0,2,9,0,8,4,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step111955 : Forces 13 101 11 [1,0,6,0,5,10,2,9,0,8,4,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step111956 : Forces 13 101 11 [1,0,6,0,5,0,2,9,10,8,4,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step59508 : Forces 13 101 10 [1,0,6,0,5,0,2,9,0,8,4,3] [] Required := by
  refine splitGap ?_ step111952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step111953⟩, True.intro⟩, step111954⟩, True.intro⟩, step111955⟩, True.intro⟩, True.intro⟩, step111956⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59509 : Forces 13 101 10 [1,0,6,0,5,0,2,0,9,8,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step27602 : Forces 13 101 9 [1,0,6,0,5,0,2,0,0,8,4,3] [] Required := by
  refine splitGap ?_ step59504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step59505⟩, True.intro⟩, step59506⟩, True.intro⟩, step59507⟩, True.intro⟩, step59508⟩, step59509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12631 : Forces 13 101 8 [1,0,6,0,5,0,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step27596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step27597⟩, True.intro⟩, step27598⟩, True.intro⟩, step27599⟩, True.intro⟩, step27600⟩, step27601⟩, step27602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5709 : Forces 13 101 7 [1,0,6,0,5,0,2,0,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step12631
  decide +kernel

theorem step5710 : Forces 13 101 7 [1,0,0,6,5,0,2,0,0,0,4,3] [] Required := by
  refine priced 10000 [(370,p 0x65964c41c99062883107962882),(371,p 0x65954a41c89062873105962882),(370,p 0x6594c941c88e62873105922082),(370,p 0x294a0a1082),(556,p 0xa1082)] ?_
  decide +kernel

theorem step5711 : Forces 13 101 7 [1,0,0,0,5,6,2,0,0,0,4,3] [] Required := by
  refine priced 9998 [(194,p 0x65964c41c620c2d052689e3882),(194,p 0x65964c41c620c29052279e3882),(292,p 0x1965121071e48e1882),(97,p 0x1955121071638e1882),(631,p 0x174d121071638e1882),(97,p 0x1725291238a1082),(534,p 0x94a438a1082)] ?_
  decide +kernel

theorem step5712 : Forces 13 101 7 [1,0,0,0,5,0,2,6,0,0,4,3] [] Required := by
  refine priced 10003 [(625,p 0x659312818939324c5227962882),(313,p 0x655252812939120c51648e1882),(937,p 0x294a1238a1082),(938,p 0x38a1082)] ?_
  decide +kernel

theorem step27603 : Forces 13 101 9 [1,0,0,0,5,0,2,0,6,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step111957 : Forces 13 101 11 [1,8,0,0,5,0,2,0,6,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step179657 : Forces 13 101 12 [1,8,10,0,5,0,2,0,6,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step267602 : Forces 13 101 13 [1,8,10,11,5,0,2,0,6,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step267603 : Forces 13 101 13 [1,8,10,11,5,12,2,0,6,0,4,3] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step267604 : Forces 13 101 13 [1,8,10,11,5,0,2,12,6,0,4,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step267605 : Forces 13 101 13 [1,8,10,11,5,0,2,0,6,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step179658 : Forces 13 101 12 [1,8,10,11,5,0,2,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step267602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267603⟩, True.intro⟩, step267604⟩, True.intro⟩, step267605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179659 : Forces 13 101 12 [1,8,10,0,5,11,2,0,6,0,4,3] [] Required := by
  refine collision 1 3 4 7 18 ?_
  decide +kernel

theorem step179660 : Forces 13 101 12 [1,8,10,0,5,0,2,11,6,0,4,3] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step179661 : Forces 13 101 12 [1,8,10,0,5,0,2,0,6,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step111958 : Forces 13 101 11 [1,8,10,0,5,0,2,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step179657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179658⟩, True.intro⟩, step179659⟩, True.intro⟩, step179660⟩, True.intro⟩, step179661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179662 : Forces 13 101 12 [1,8,0,10,5,0,2,0,6,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step179663 : Forces 13 101 12 [1,8,11,10,5,0,2,0,6,0,4,3] [] Required := by
  refine priced 10004 [(385,p 0x32629264c41c99262873103986),(769,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step179664 : Forces 13 101 12 [1,8,0,10,5,11,2,0,6,0,4,3] [] Required := by
  refine priced 9997 [(270,p 0xc98a49931071483094144a083c718838c2),(541,p 0x3262924c941c420c2c418820c2),(540,p 0x3262924c941c420c24318818c2)] ?_
  decide +kernel

theorem step179665 : Forces 13 101 12 [1,8,0,10,5,0,2,11,6,0,4,3] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520628e4c931441883c518828c2),(208,p 0xc98a48c520628e4c831439882c518828c2)] ?_
  decide +kernel

theorem step179666 : Forces 13 101 12 [1,8,0,10,5,0,2,0,6,11,4,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step111959 : Forces 13 101 11 [1,8,0,10,5,0,2,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step179662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179663⟩, True.intro⟩, True.intro⟩, step179664⟩, True.intro⟩, step179665⟩, True.intro⟩, step179666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179667 : Forces 13 101 12 [1,8,0,0,5,10,2,0,6,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step357236 : Forces 13 101 14 [1,8,11,0,5,10,2,0,6,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step357237 : Forces 13 101 14 [1,8,11,13,5,10,2,0,6,0,4,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step357238 : Forces 13 101 14 [1,8,11,0,5,10,2,13,6,0,4,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step357239 : Forces 13 101 14 [1,8,11,0,5,10,2,0,6,13,4,3] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step267606 : Forces 13 101 13 [1,8,11,0,5,10,2,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step357236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357237⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357238⟩, True.intro⟩, step357239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179668 : Forces 13 101 12 [1,8,11,0,5,10,2,0,6,0,4,3] [] Required := by
  refine advance 5 7 ?_ step267606
  decide +kernel

theorem step179669 : Forces 13 101 12 [1,8,0,11,5,10,2,0,6,0,4,3] [] Required := by
  refine priced 9997 [(270,p 0xc98a49931071483094144a083c718838c2),(541,p 0x3262924c941c420c2c418820c2),(540,p 0x3262924c941c420c24318818c2)] ?_
  decide +kernel

theorem step179670 : Forces 13 101 12 [1,8,0,0,5,10,2,11,6,0,4,3] [] Required := by
  refine collision 4 7 7 9 17 ?_
  decide +kernel

theorem step179671 : Forces 13 101 12 [1,8,0,0,5,10,2,0,6,11,4,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step111960 : Forces 13 101 11 [1,8,0,0,5,10,2,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step179667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179668⟩, step179669⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179670⟩, True.intro⟩, step179671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111961 : Forces 13 101 11 [1,8,0,0,5,0,2,10,6,0,4,3] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992629134518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step111962 : Forces 13 101 11 [1,8,0,0,5,0,2,0,6,10,4,3] [] Required := by
  refine priced 10000 [(588,p 0x5ca41c890628f2c518828c2),(588,p 0x4c941c78e628d24318818c2),(589,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step59510 : Forces 13 101 10 [1,8,0,0,5,0,2,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step111957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111958⟩, step111959⟩, True.intro⟩, step111960⟩, True.intro⟩, step111961⟩, True.intro⟩, step111962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27604 : Forces 13 101 9 [1,8,0,0,5,0,2,0,6,0,4,3] [] Required := by
  refine advance 0 2 ?_ step59510
  decide +kernel

theorem step59511 : Forces 13 101 10 [1,0,8,0,5,0,2,0,6,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step179672 : Forces 13 101 12 [1,9,8,0,5,0,2,0,6,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step179673 : Forces 13 101 12 [1,9,8,11,5,0,2,0,6,0,4,3] [] Required := by
  refine priced 10004 [(385,p 0x32629264c41c99262873103986),(769,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step179674 : Forces 13 101 12 [1,9,8,0,5,11,2,0,6,0,4,3] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step179675 : Forces 13 101 12 [1,9,8,0,5,0,2,11,6,0,4,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step179676 : Forces 13 101 12 [1,9,8,0,5,0,2,0,6,11,4,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step111963 : Forces 13 101 11 [1,9,8,0,5,0,2,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step179672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179673⟩, True.intro⟩, step179674⟩, True.intro⟩, step179675⟩, True.intro⟩, step179676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59512 : Forces 13 101 10 [1,9,8,0,5,0,2,0,6,0,4,3] [] Required := by
  refine advance 0 2 ?_ step111963
  decide +kernel

theorem step59513 : Forces 13 101 10 [1,0,8,9,5,0,2,0,6,0,4,3] [] Required := by
  refine priced 10002 [(124,p 0x19314932620e4c9314498824c3224082),(299,p 0x19314932620e4c831439881cc3162882),(348,p 0xc98a493250722398a18c4162882),(125,p 0x64c524992838f1cc5162882),(348,p 0x64c524992838f1cc5122082)] ?_
  decide +kernel

theorem step59514 : Forces 13 101 10 [1,0,8,0,5,9,2,0,6,0,4,3] [] Required := by
  refine priced 20 [(1,p 0x1931492a520e250612828f1c83162882),(2,p 0xc98a493250710830b14830e1882),(2,p 0xa1082)] ?_
  decide +kernel

theorem step59515 : Forces 13 101 10 [1,0,8,0,5,0,2,9,6,0,4,3] [] Required := by
  refine priced 10000 [(385,p 0x19314918a40c51c99262911c83162882),(384,p 0x19314918a40c51c990628f1883162882),(385,p 0x2d4a10630910830e1882)] ?_
  decide +kernel

theorem step59516 : Forces 13 101 10 [1,0,8,0,5,0,2,0,6,9,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step27605 : Forces 13 101 9 [1,0,8,0,5,0,2,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step59511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step59512⟩, True.intro⟩, step59513⟩, True.intro⟩, step59514⟩, True.intro⟩, step59515⟩, True.intro⟩, step59516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27606 : Forces 13 101 9 [1,0,0,8,5,0,2,0,6,0,4,3] [] Required := by
  refine priced 10003 [(556,p 0x32629264c41c99062873107962882),(555,p 0x3262924c941c88e62873105922082)] ?_
  decide +kernel

theorem step27607 : Forces 13 101 9 [1,0,0,0,5,8,2,0,6,0,4,3] [] Required := by
  refine priced 9998 [(238,p 0x32629264c41c620c31052679e3882),(952,p 0x193149264a0e21061e58e1882),(1667,p 0x38a1082)] ?_
  decide +kernel

theorem step27608 : Forces 13 101 9 [1,0,0,0,5,0,2,8,6,0,4,3] [] Required := by
  refine priced 10001 [(169,p 0x326292314818a3992cc52689e3882),(594,p 0x326292314818a39324c51e5962882),(1610,p 0x38a1082)] ?_
  decide +kernel

theorem step27609 : Forces 13 101 9 [1,0,0,0,5,0,2,0,6,8,4,3] [] Required := by
  refine priced 10000 [(270,p 0xc9883911cc51e6962882),(135,p 0xb9683911cc51e5962882),(406,p 0x99283911cc51e58e1882),(135,p 0x992838f1cc51e58e1882),(1081,p 0x990838f18c51638e1882),(135,p 0x1638a1082)] ?_
  decide +kernel

theorem step12632 : Forces 13 101 8 [1,0,0,0,5,0,2,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step27603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step27604⟩, step27605⟩, step27606⟩, True.intro⟩, step27607⟩, True.intro⟩, step27608⟩, True.intro⟩, step27609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5713 : Forces 13 101 7 [1,0,0,0,5,0,2,0,6,0,4,3] [] Required := by
  refine advance 10 12 ?_ step12632
  decide +kernel

theorem step27610 : Forces 13 101 9 [1,0,0,0,5,0,2,0,0,6,4,3] [8] Required := by
  refine priced 18 [(1,p 0x32c92839320c51e5962882),(1,p 0x3299283911cc51a4922082),(1,p 0x26990838f18c51638e1882)] ?_
  decide +kernel

theorem step179677 : Forces 13 101 12 [1,8,0,0,5,0,2,0,0,6,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step267607 : Forces 13 101 13 [1,8,11,0,5,0,2,0,0,6,4,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step408006 : Forces 13 101 15 [1,8,11,12,5,0,2,0,0,6,4,3] [14] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c83143988),(1,p 0xca64a0e4473143188),(1,p 0x4d321071e318a)] ?_
  decide +kernel

theorem step408007 : Forces 13 101 15 [1,8,11,12,5,14,2,0,0,6,4,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step433797 : Forces 13 101 16 [1,8,11,12,5,0,2,14,0,6,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step433798 : Forces 13 101 16 [1,8,11,12,5,15,2,14,0,6,4,3] [] Required := by
  refine collision 1 4 5 8 31 ?_
  decide +kernel

theorem step433799 : Forces 13 101 16 [1,8,11,12,5,0,2,14,15,6,4,3] [] Required := by
  refine collision 2 5 8 12 28 ?_
  decide +kernel

theorem step408008 : Forces 13 101 15 [1,8,11,12,5,0,2,14,0,6,4,3] [] Required := by
  refine splitGap ?_ step433797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433798⟩, True.intro⟩, True.intro⟩, step433799⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408009 : Forces 13 101 15 [1,8,11,12,5,0,2,0,14,6,4,3] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step357240 : Forces 13 101 14 [1,8,11,12,5,0,2,0,0,6,4,3] [] Required := by
  refine splitGap ?_ step408006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408007⟩, True.intro⟩, step408008⟩, step408009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267608 : Forces 13 101 13 [1,8,11,12,5,0,2,0,0,6,4,3] [] Required := by
  refine advance 9 12 ?_ step357240
  decide +kernel

theorem step267609 : Forces 13 101 13 [1,8,11,0,5,12,2,0,0,6,4,3] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step267610 : Forces 13 101 13 [1,8,11,0,5,0,2,12,0,6,4,3] [] Required := by
  refine priced 10000 [(3333,p 0x52523c63142908),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step267611 : Forces 13 101 13 [1,8,11,0,5,0,2,0,12,6,4,3] [] Required := by
  refine priced 4 [(1,p 0x992838f1cc5162906)] ?_
  decide +kernel

theorem step179678 : Forces 13 101 12 [1,8,11,0,5,0,2,0,0,6,4,3] [] Required := by
  refine splitGap ?_ step267607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267608⟩, True.intro⟩, step267609⟩, True.intro⟩, step267610⟩, step267611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267612 : Forces 13 101 13 [1,8,0,11,5,0,2,0,0,6,4,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step408010 : Forces 13 101 15 [1,8,12,11,5,0,2,0,0,6,4,3] [14] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c83143988),(1,p 0xca64a0e4473143188),(1,p 0x4d321071e318a)] ?_
  decide +kernel

theorem step408011 : Forces 13 101 15 [1,8,12,11,5,14,2,0,0,6,4,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step408012 : Forces 13 101 15 [1,8,12,11,5,0,2,14,0,6,4,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step408013 : Forces 13 101 15 [1,8,12,11,5,0,2,0,14,6,4,3] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step357241 : Forces 13 101 14 [1,8,12,11,5,0,2,0,0,6,4,3] [] Required := by
  refine splitGap ?_ step408010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408011⟩, True.intro⟩, step408012⟩, step408013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267613 : Forces 13 101 13 [1,8,12,11,5,0,2,0,0,6,4,3] [] Required := by
  refine advance 9 12 ?_ step357241
  decide +kernel

theorem step267614 : Forces 13 101 13 [1,8,0,11,5,12,2,0,0,6,4,3] [] Required := by
  refine priced 4 [(1,p 0xba2420e1c318818c2),(1,p 0x1344841c18c6)] ?_
  decide +kernel

theorem step267615 : Forces 13 101 13 [1,8,0,11,5,0,2,12,0,6,4,3] [] Required := by
  refine priced 9998 [(714,p 0x64c4a05a4e44831439882c518828c2),(2143,p 0x12948731818c6)] ?_
  decide +kernel

theorem step267616 : Forces 13 101 13 [1,8,0,11,5,0,2,0,12,6,4,3] [] Required := by
  refine priced 10004 [(385,p 0x32620e44831439882c518828c2),(1538,p 0x1321071e398a24318818c2),(385,p 0x890838731818c6)] ?_
  decide +kernel

theorem step179679 : Forces 13 101 12 [1,8,0,11,5,0,2,0,0,6,4,3] [] Required := by
  refine splitGap ?_ step267612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267613⟩, True.intro⟩, True.intro⟩, step267614⟩, True.intro⟩, step267615⟩, step267616⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179680 : Forces 13 101 12 [1,8,0,0,5,11,2,0,0,6,4,3] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step179681 : Forces 13 101 12 [1,8,0,0,5,0,2,11,0,6,4,3] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step179682 : Forces 13 101 12 [1,8,0,0,5,0,2,0,11,6,4,3] [] Required := by
  refine priced 10002 [(417,p 0x64c41c890628f2c518828c2),(1666,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step111964 : Forces 13 101 11 [1,8,0,0,5,0,2,0,0,6,4,3] [] Required := by
  refine splitGap ?_ step179677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179678⟩, step179679⟩, True.intro⟩, step179680⟩, True.intro⟩, step179681⟩, step179682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59517 : Forces 13 101 10 [1,8,0,0,5,0,2,0,0,6,4,3] [] Required := by
  refine advance 9 11 ?_ step111964
  decide +kernel

theorem step27611 : Forces 13 101 9 [1,8,0,0,5,0,2,0,0,6,4,3] [] Required := by
  refine advance 0 2 ?_ step59517
  decide +kernel

theorem step27612 : Forces 13 101 9 [1,0,8,0,5,0,2,0,0,6,4,3] [] Required := by
  refine priced 16 [(1,p 0x1964c41c890628f1483162882),(2,p 0x1544841c78e628b10830e1882)] ?_
  decide +kernel

theorem step27613 : Forces 13 101 9 [1,0,0,8,5,0,2,0,0,6,4,3] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step27614 : Forces 13 101 9 [1,0,0,0,5,8,2,0,0,6,4,3] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step27615 : Forces 13 101 9 [1,0,0,0,5,0,2,8,0,6,4,3] [] Required := by
  refine collision 6 8 9 11 10 ?_
  decide +kernel

theorem step27616 : Forces 13 101 9 [1,0,0,0,5,0,2,0,8,6,4,3] [] Required := by
  refine priced 10000 [(270,p 0xc9883911cc51e6962882),(135,p 0xb9683911cc51e5962882),(406,p 0x99283911cc51e58e1882),(135,p 0x992838f1cc51e58e1882),(1081,p 0x990838f18c51638e1882),(135,p 0x1638a1082)] ?_
  decide +kernel

theorem step12633 : Forces 13 101 8 [1,0,0,0,5,0,2,0,0,6,4,3] [] Required := by
  refine splitGap ?_ step27610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step27611⟩, step27612⟩, step27613⟩, True.intro⟩, step27614⟩, True.intro⟩, step27615⟩, step27616⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5714 : Forces 13 101 7 [1,0,0,0,5,0,2,0,0,6,4,3] [] Required := by
  refine advance 10 12 ?_ step12633
  decide +kernel

theorem step2157 : Forces 13 101 6 [1,0,0,0,5,0,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step5707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5708⟩, step5709⟩, step5710⟩, True.intro⟩, step5711⟩, True.intro⟩, step5712⟩, step5713⟩, step5714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2158 : Forces 13 101 6 [1,0,0,0,0,5,2,0,0,0,4,3] [] Required := by
  refine collision 5 7 10 12 7 ?_
  decide +kernel

theorem step2159 : Forces 13 101 6 [1,0,0,0,0,0,2,5,0,0,4,3] [] Required := by
  refine collision 6 8 10 12 7 ?_
  decide +kernel

end Pure13L101
