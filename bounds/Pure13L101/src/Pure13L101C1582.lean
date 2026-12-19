import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step87522 : Forces 13 101 10 [1,6,0,0,4,0,0,0,0,8,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step87523 : Forces 13 101 10 [1,6,9,0,4,0,0,0,0,8,3,2] [] Required := by
  refine priced 4 [(1,p 0x174513463142908),(1,p 0x1344f3463142908),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step87524 : Forces 13 101 10 [1,6,0,9,4,0,0,0,0,8,3,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step87525 : Forces 13 101 10 [1,6,0,0,4,9,0,0,0,8,3,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step149535 : Forces 13 101 11 [1,6,0,0,4,0,9,0,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step149536 : Forces 13 101 11 [1,6,10,0,4,0,9,0,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x99084063182108)] ?_
  decide +kernel

theorem step149537 : Forces 13 101 11 [1,6,0,10,4,0,9,0,0,8,3,2] [] Required := by
  refine priced 2 [(1,p 0x26421034631418c6),(1,p 0x4c842018c6)] ?_
  decide +kernel

theorem step149538 : Forces 13 101 11 [1,6,0,0,4,10,9,0,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x1321081218c6)] ?_
  decide +kernel

theorem step321660 : Forces 13 101 13 [1,6,0,0,4,0,9,10,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step321661 : Forces 13 101 13 [1,6,12,0,4,0,9,10,0,8,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step321662 : Forces 13 101 13 [1,6,0,12,4,0,9,10,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step321663 : Forces 13 101 13 [1,6,0,0,4,12,9,10,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step425547 : Forces 13 101 15 [1,6,0,0,4,0,9,10,12,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step425548 : Forces 13 101 15 [1,6,14,0,4,0,9,10,12,8,3,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step441972 : Forces 13 101 16 [1,6,0,14,4,0,9,10,12,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step441973 : Forces 13 101 16 [1,6,15,14,4,0,9,10,12,8,3,2] [] Required := by
  refine collision 1 4 7 12 35 ?_
  decide +kernel

theorem step441974 : Forces 13 101 16 [1,6,0,14,4,15,9,10,12,8,3,2] [] Required := by
  refine collision 3 6 7 11 33 ?_
  decide +kernel

theorem step425549 : Forces 13 101 15 [1,6,0,14,4,0,9,10,12,8,3,2] [] Required := by
  refine splitGap ?_ step441972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441973⟩, True.intro⟩, True.intro⟩, step441974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425550 : Forces 13 101 15 [1,6,0,0,4,14,9,10,12,8,3,2] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step389288 : Forces 13 101 14 [1,6,0,0,4,0,9,10,12,8,3,2] [] Required := by
  refine splitGap ?_ step425547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425548⟩, step425549⟩, True.intro⟩, step425550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321664 : Forces 13 101 13 [1,6,0,0,4,0,9,10,12,8,3,2] [] Required := by
  refine advance 9 12 ?_ step389288
  decide +kernel

theorem step228205 : Forces 13 101 12 [1,6,0,0,4,0,9,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step321660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321661⟩, step321662⟩, True.intro⟩, step321663⟩, True.intro⟩, True.intro⟩, step321664⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149539 : Forces 13 101 11 [1,6,0,0,4,0,9,10,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step228205
  decide +kernel

theorem step149540 : Forces 13 101 11 [1,6,0,0,4,0,9,0,10,8,3,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step87526 : Forces 13 101 10 [1,6,0,0,4,0,9,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step149535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149536⟩, step149537⟩, True.intro⟩, step149538⟩, True.intro⟩, step149539⟩, step149540⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149541 : Forces 13 101 11 [1,6,0,0,4,0,0,9,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step149542 : Forces 13 101 11 [1,6,10,0,4,0,0,9,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x4a523c63182108)] ?_
  decide +kernel

theorem step149543 : Forces 13 101 11 [1,6,0,10,4,0,0,9,0,8,3,2] [] Required := by
  refine priced 2 [(1,p 0x12948f34631418c6),(1,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step149544 : Forces 13 101 11 [1,6,0,0,4,10,0,9,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x4a521ce71218c6)] ?_
  decide +kernel

theorem step321665 : Forces 13 101 13 [1,6,0,0,4,0,10,9,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step321666 : Forces 13 101 13 [1,6,12,0,4,0,10,9,0,8,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step321667 : Forces 13 101 13 [1,6,0,12,4,0,10,9,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step321668 : Forces 13 101 13 [1,6,0,0,4,12,10,9,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step425551 : Forces 13 101 15 [1,6,0,0,4,0,10,9,12,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step425552 : Forces 13 101 15 [1,6,14,0,4,0,10,9,12,8,3,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step441975 : Forces 13 101 16 [1,6,0,14,4,0,10,9,12,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step441976 : Forces 13 101 16 [1,6,15,14,4,0,10,9,12,8,3,2] [] Required := by
  refine collision 2 4 7 10 29 ?_
  decide +kernel

theorem step441977 : Forces 13 101 16 [1,6,0,14,4,15,10,9,12,8,3,2] [] Required := by
  refine collision 5 7 8 12 25 ?_
  decide +kernel

theorem step425553 : Forces 13 101 15 [1,6,0,14,4,0,10,9,12,8,3,2] [] Required := by
  refine splitGap ?_ step441975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441976⟩, True.intro⟩, True.intro⟩, step441977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425554 : Forces 13 101 15 [1,6,0,0,4,14,10,9,12,8,3,2] [] Required := by
  refine priced 3 [(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step389289 : Forces 13 101 14 [1,6,0,0,4,0,10,9,12,8,3,2] [] Required := by
  refine splitGap ?_ step425551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425552⟩, step425553⟩, True.intro⟩, step425554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321669 : Forces 13 101 13 [1,6,0,0,4,0,10,9,12,8,3,2] [] Required := by
  refine advance 9 12 ?_ step389289
  decide +kernel

theorem step228206 : Forces 13 101 12 [1,6,0,0,4,0,10,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step321665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321666⟩, step321667⟩, True.intro⟩, step321668⟩, True.intro⟩, True.intro⟩, step321669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149545 : Forces 13 101 11 [1,6,0,0,4,0,10,9,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step228206
  decide +kernel

theorem step149546 : Forces 13 101 11 [1,6,0,0,4,0,0,9,10,8,3,2] [] Required := by
  refine priced 2 [(1,p 0x1134631458e18c4)] ?_
  decide +kernel

theorem step87527 : Forces 13 101 10 [1,6,0,0,4,0,0,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step149541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149542⟩, step149543⟩, True.intro⟩, step149544⟩, step149545⟩, True.intro⟩, step149546⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87528 : Forces 13 101 10 [1,6,0,0,4,0,0,0,9,8,3,2] [] Required := by
  refine priced 3 [(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step42302 : Forces 13 101 9 [1,6,0,0,4,0,0,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step87522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87523⟩, step87524⟩, True.intro⟩, step87525⟩, step87526⟩, step87527⟩, step87528⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19131 : Forces 13 101 8 [1,0,6,0,4,0,0,0,0,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f1483162882),(1,p 0xcb29a688e628d1083122082),(1,p 0x329a689e318a14840e1882)] ?_
  decide +kernel

theorem step87529 : Forces 13 101 10 [1,7,6,0,4,0,0,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x6596534c831478a41852082902),(1,p 0x6594d344731468841842082102),(1,p 0x6534d13c63142908)] ?_
  decide +kernel

theorem step87530 : Forces 13 101 10 [1,7,6,9,4,0,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step87531 : Forces 13 101 10 [1,7,6,0,4,9,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step149547 : Forces 13 101 11 [1,7,6,0,4,0,9,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step149548 : Forces 13 101 11 [1,7,6,10,4,0,9,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step149549 : Forces 13 101 11 [1,7,6,0,4,10,9,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step228207 : Forces 13 101 12 [1,7,6,0,4,0,9,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step228208 : Forces 13 101 12 [1,7,6,11,4,0,9,10,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step321670 : Forces 13 101 13 [1,7,6,0,4,11,9,10,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step321671 : Forces 13 101 13 [1,7,6,12,4,11,9,10,0,0,3,2] [] Required := by
  refine collision 0 5 5 8 30 ?_
  decide +kernel

theorem step448527 : Forces 13 101 17 [1,7,6,0,4,11,9,10,12,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448528 : Forces 13 101 17 [1,7,6,16,4,11,9,10,12,0,3,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step448529 : Forces 13 101 17 [1,7,6,0,4,11,9,10,12,16,3,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step441978 : Forces 13 101 16 [1,7,6,0,4,11,9,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step448527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425555 : Forces 13 101 15 [1,7,6,0,4,11,9,10,12,0,3,2] [] Required := by
  refine advance 4 6 ?_ step441978
  decide +kernel

theorem step389290 : Forces 13 101 14 [1,7,6,0,4,11,9,10,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step425555
  decide +kernel

theorem step321672 : Forces 13 101 13 [1,7,6,0,4,11,9,10,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step389290
  decide +kernel

theorem step321673 : Forces 13 101 13 [1,7,6,0,4,11,9,10,0,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step228209 : Forces 13 101 12 [1,7,6,0,4,11,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step321670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321671⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321672⟩, step321673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321674 : Forces 13 101 13 [1,7,6,0,4,0,9,10,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step321675 : Forces 13 101 13 [1,7,6,12,4,0,9,10,11,0,3,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step321676 : Forces 13 101 13 [1,7,6,0,4,12,9,10,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step448530 : Forces 13 101 17 [1,7,6,0,4,0,9,10,11,12,3,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step448531 : Forces 13 101 17 [1,7,6,16,4,0,9,10,11,12,3,2] [] Required := by
  refine collision 2 5 8 11 26 ?_
  decide +kernel

theorem step450833 : Forces 13 101 19 [1,7,6,0,4,16,9,10,11,12,3,2] [18] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step450834 : Forces 13 101 19 [1,7,6,18,4,16,9,10,11,12,3,2] [] Required := by
  refine collision 2 5 8 12 28 ?_
  decide +kernel

theorem step450349 : Forces 13 101 18 [1,7,6,0,4,16,9,10,11,12,3,2] [] Required := by
  refine splitGap ?_ step450833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450834⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448532 : Forces 13 101 17 [1,7,6,0,4,16,9,10,11,12,3,2] [] Required := by
  refine advance 9 12 ?_ step450349
  decide +kernel

theorem step441979 : Forces 13 101 16 [1,7,6,0,4,0,9,10,11,12,3,2] [] Required := by
  refine splitGap ?_ step448530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448531⟩, True.intro⟩, step448532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425556 : Forces 13 101 15 [1,7,6,0,4,0,9,10,11,12,3,2] [] Required := by
  refine advance 9 11 ?_ step441979
  decide +kernel

theorem step389291 : Forces 13 101 14 [1,7,6,0,4,0,9,10,11,12,3,2] [] Required := by
  refine advance 0 3 ?_ step425556
  decide +kernel

theorem step321677 : Forces 13 101 13 [1,7,6,0,4,0,9,10,11,12,3,2] [] Required := by
  refine advance 1 3 ?_ step389291
  decide +kernel

theorem step228210 : Forces 13 101 12 [1,7,6,0,4,0,9,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step321674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321675⟩, True.intro⟩, step321676⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228211 : Forces 13 101 12 [1,7,6,0,4,0,9,10,0,11,3,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step149550 : Forces 13 101 11 [1,7,6,0,4,0,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step228207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228208⟩, True.intro⟩, step228209⟩, True.intro⟩, True.intro⟩, step228210⟩, step228211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228212 : Forces 13 101 12 [1,7,6,0,4,0,9,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step228213 : Forces 13 101 12 [1,7,6,11,4,0,9,0,10,0,3,2] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e4c73143988),(715,p 0x1931492a4a0e4473143188)] ?_
  decide +kernel

theorem step321678 : Forces 13 101 13 [1,7,6,0,4,11,9,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step321679 : Forces 13 101 13 [1,7,6,12,4,11,9,0,10,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step448533 : Forces 13 101 17 [1,7,6,0,4,11,9,12,10,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448534 : Forces 13 101 17 [1,7,6,16,4,11,9,12,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step448535 : Forces 13 101 17 [1,7,6,0,4,11,9,12,10,16,3,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step441980 : Forces 13 101 16 [1,7,6,0,4,11,9,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step448533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425557 : Forces 13 101 15 [1,7,6,0,4,11,9,12,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step441980
  decide +kernel

theorem step389292 : Forces 13 101 14 [1,7,6,0,4,11,9,12,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step425557
  decide +kernel

theorem step321680 : Forces 13 101 13 [1,7,6,0,4,11,9,12,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step389292
  decide +kernel

theorem step321681 : Forces 13 101 13 [1,7,6,0,4,11,9,0,10,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step228214 : Forces 13 101 12 [1,7,6,0,4,11,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step321678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321679⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321680⟩, True.intro⟩, step321681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321682 : Forces 13 101 13 [1,7,6,0,4,0,9,11,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step321683 : Forces 13 101 13 [1,7,6,12,4,0,9,11,10,0,3,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step321684 : Forces 13 101 13 [1,7,6,0,4,12,9,11,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step448536 : Forces 13 101 17 [1,7,6,0,4,0,9,11,10,12,3,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step448537 : Forces 13 101 17 [1,7,6,16,4,0,9,11,10,12,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step448538 : Forces 13 101 17 [1,7,6,0,4,16,9,11,10,12,3,2] [] Required := by
  refine collision 5 7 8 11 25 ?_
  decide +kernel

theorem step441981 : Forces 13 101 16 [1,7,6,0,4,0,9,11,10,12,3,2] [] Required := by
  refine splitGap ?_ step448536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448537⟩, True.intro⟩, step448538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425558 : Forces 13 101 15 [1,7,6,0,4,0,9,11,10,12,3,2] [] Required := by
  refine advance 9 11 ?_ step441981
  decide +kernel

theorem step389293 : Forces 13 101 14 [1,7,6,0,4,0,9,11,10,12,3,2] [] Required := by
  refine advance 0 3 ?_ step425558
  decide +kernel

theorem step321685 : Forces 13 101 13 [1,7,6,0,4,0,9,11,10,12,3,2] [] Required := by
  refine advance 1 3 ?_ step389293
  decide +kernel

theorem step228215 : Forces 13 101 12 [1,7,6,0,4,0,9,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step321682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321683⟩, True.intro⟩, step321684⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228216 : Forces 13 101 12 [1,7,6,0,4,0,9,0,10,11,3,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step149551 : Forces 13 101 11 [1,7,6,0,4,0,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step228212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228213⟩, True.intro⟩, step228214⟩, True.intro⟩, step228215⟩, True.intro⟩, step228216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149552 : Forces 13 101 11 [1,7,6,0,4,0,9,0,0,10,3,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step87532 : Forces 13 101 10 [1,7,6,0,4,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step149547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149548⟩, True.intro⟩, step149549⟩, True.intro⟩, step149550⟩, step149551⟩, step149552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149553 : Forces 13 101 11 [1,7,6,0,4,0,0,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step149554 : Forces 13 101 11 [1,7,6,10,4,0,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step149555 : Forces 13 101 11 [1,7,6,0,4,10,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step228217 : Forces 13 101 12 [1,7,6,0,4,0,10,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step228218 : Forces 13 101 12 [1,7,6,11,4,0,10,9,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step321686 : Forces 13 101 13 [1,7,6,0,4,11,10,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step321687 : Forces 13 101 13 [1,7,6,12,4,11,10,9,0,0,3,2] [] Required := by
  refine collision 0 5 5 8 30 ?_
  decide +kernel

theorem step321688 : Forces 13 101 13 [1,7,6,0,4,11,10,9,12,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step321689 : Forces 13 101 13 [1,7,6,0,4,11,10,9,0,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step228219 : Forces 13 101 12 [1,7,6,0,4,11,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step321686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321687⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321688⟩, step321689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321690 : Forces 13 101 13 [1,7,6,0,4,0,10,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step321691 : Forces 13 101 13 [1,7,6,12,4,0,10,9,11,0,3,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step441982 : Forces 13 101 16 [1,7,6,0,4,12,10,9,11,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step441983 : Forces 13 101 16 [1,7,6,15,4,12,10,9,11,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step441984 : Forces 13 101 16 [1,7,6,0,4,12,10,9,11,15,3,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step425559 : Forces 13 101 15 [1,7,6,0,4,12,10,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step441982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389294 : Forces 13 101 14 [1,7,6,0,4,12,10,9,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step425559
  decide +kernel

theorem step321692 : Forces 13 101 13 [1,7,6,0,4,12,10,9,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step389294
  decide +kernel

theorem step448539 : Forces 13 101 17 [1,7,6,0,4,0,10,9,11,12,3,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step448540 : Forces 13 101 17 [1,7,6,16,4,0,10,9,11,12,3,2] [] Required := by
  refine collision 2 5 8 11 26 ?_
  decide +kernel

theorem step448541 : Forces 13 101 17 [1,7,6,0,4,16,10,9,11,12,3,2] [] Required := by
  refine collision 5 7 8 11 26 ?_
  decide +kernel

theorem step441985 : Forces 13 101 16 [1,7,6,0,4,0,10,9,11,12,3,2] [] Required := by
  refine splitGap ?_ step448539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448540⟩, True.intro⟩, step448541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425560 : Forces 13 101 15 [1,7,6,0,4,0,10,9,11,12,3,2] [] Required := by
  refine advance 9 11 ?_ step441985
  decide +kernel

theorem step389295 : Forces 13 101 14 [1,7,6,0,4,0,10,9,11,12,3,2] [] Required := by
  refine advance 0 3 ?_ step425560
  decide +kernel

theorem step321693 : Forces 13 101 13 [1,7,6,0,4,0,10,9,11,12,3,2] [] Required := by
  refine advance 1 3 ?_ step389295
  decide +kernel

theorem step228220 : Forces 13 101 12 [1,7,6,0,4,0,10,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step321690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321691⟩, True.intro⟩, step321692⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228221 : Forces 13 101 12 [1,7,6,0,4,0,10,9,0,11,3,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step149556 : Forces 13 101 11 [1,7,6,0,4,0,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step228217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228218⟩, True.intro⟩, step228219⟩, True.intro⟩, True.intro⟩, step228220⟩, step228221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228222 : Forces 13 101 12 [1,7,6,0,4,0,0,9,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step228223 : Forces 13 101 12 [1,7,6,11,4,0,0,9,10,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x32629231482699062873103186),(1,p 0x19314914a4134473143188)] ?_
  decide +kernel

theorem step321694 : Forces 13 101 13 [1,7,6,0,4,11,0,9,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step321695 : Forces 13 101 13 [1,7,6,12,4,11,0,9,10,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step448542 : Forces 13 101 17 [1,7,6,0,4,11,12,9,10,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448543 : Forces 13 101 17 [1,7,6,16,4,11,12,9,10,0,3,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step448544 : Forces 13 101 17 [1,7,6,0,4,11,12,9,10,16,3,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step441986 : Forces 13 101 16 [1,7,6,0,4,11,12,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step448542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425561 : Forces 13 101 15 [1,7,6,0,4,11,12,9,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step441986
  decide +kernel

theorem step389296 : Forces 13 101 14 [1,7,6,0,4,11,12,9,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step425561
  decide +kernel

theorem step321696 : Forces 13 101 13 [1,7,6,0,4,11,12,9,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step389296
  decide +kernel

theorem step321697 : Forces 13 101 13 [1,7,6,0,4,11,0,9,10,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step228224 : Forces 13 101 12 [1,7,6,0,4,11,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step321694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321695⟩, True.intro⟩, True.intro⟩, step321696⟩, True.intro⟩, True.intro⟩, step321697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321698 : Forces 13 101 13 [1,7,6,0,4,0,11,9,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step321699 : Forces 13 101 13 [1,7,6,12,4,0,11,9,10,0,3,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step441987 : Forces 13 101 16 [1,7,6,0,4,12,11,9,10,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step441988 : Forces 13 101 16 [1,7,6,15,4,12,11,9,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step441989 : Forces 13 101 16 [1,7,6,0,4,12,11,9,10,15,3,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step425562 : Forces 13 101 15 [1,7,6,0,4,12,11,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step441987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441988⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389297 : Forces 13 101 14 [1,7,6,0,4,12,11,9,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step425562
  decide +kernel

theorem step321700 : Forces 13 101 13 [1,7,6,0,4,12,11,9,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step389297
  decide +kernel

theorem step448545 : Forces 13 101 17 [1,7,6,0,4,0,11,9,10,12,3,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step448546 : Forces 13 101 17 [1,7,6,16,4,0,11,9,10,12,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step448547 : Forces 13 101 17 [1,7,6,0,4,16,11,9,10,12,3,2] [] Required := by
  refine collision 5 7 8 12 27 ?_
  decide +kernel

theorem step441990 : Forces 13 101 16 [1,7,6,0,4,0,11,9,10,12,3,2] [] Required := by
  refine splitGap ?_ step448545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448546⟩, True.intro⟩, step448547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425563 : Forces 13 101 15 [1,7,6,0,4,0,11,9,10,12,3,2] [] Required := by
  refine advance 9 11 ?_ step441990
  decide +kernel

theorem step389298 : Forces 13 101 14 [1,7,6,0,4,0,11,9,10,12,3,2] [] Required := by
  refine advance 0 3 ?_ step425563
  decide +kernel

theorem step321701 : Forces 13 101 13 [1,7,6,0,4,0,11,9,10,12,3,2] [] Required := by
  refine advance 1 3 ?_ step389298
  decide +kernel

theorem step228225 : Forces 13 101 12 [1,7,6,0,4,0,11,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step321698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321699⟩, True.intro⟩, step321700⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228226 : Forces 13 101 12 [1,7,6,0,4,0,0,9,10,11,3,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step149557 : Forces 13 101 11 [1,7,6,0,4,0,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step228222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228223⟩, True.intro⟩, step228224⟩, step228225⟩, True.intro⟩, True.intro⟩, step228226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149558 : Forces 13 101 11 [1,7,6,0,4,0,0,9,0,10,3,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step87533 : Forces 13 101 10 [1,7,6,0,4,0,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step149553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149554⟩, True.intro⟩, step149555⟩, step149556⟩, True.intro⟩, step149557⟩, step149558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149559 : Forces 13 101 11 [1,7,6,0,4,0,0,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step149560 : Forces 13 101 11 [1,7,6,10,4,0,0,0,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step149561 : Forces 13 101 11 [1,7,6,0,4,10,0,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step228227 : Forces 13 101 12 [1,7,6,0,4,0,10,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step228228 : Forces 13 101 12 [1,7,6,11,4,0,10,0,9,0,3,2] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e4c73143988),(715,p 0x1931492a4a0e4473143188)] ?_
  decide +kernel

theorem step321702 : Forces 13 101 13 [1,7,6,0,4,11,10,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step321703 : Forces 13 101 13 [1,7,6,12,4,11,10,0,9,0,3,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step321704 : Forces 13 101 13 [1,7,6,0,4,11,10,12,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step321705 : Forces 13 101 13 [1,7,6,0,4,11,10,0,9,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step228229 : Forces 13 101 12 [1,7,6,0,4,11,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step321702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321703⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321704⟩, True.intro⟩, step321705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321706 : Forces 13 101 13 [1,7,6,0,4,0,10,11,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step321707 : Forces 13 101 13 [1,7,6,12,4,0,10,11,9,0,3,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step441991 : Forces 13 101 16 [1,7,6,0,4,12,10,11,9,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step441992 : Forces 13 101 16 [1,7,6,15,4,12,10,11,9,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step441993 : Forces 13 101 16 [1,7,6,0,4,12,10,11,9,15,3,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step425564 : Forces 13 101 15 [1,7,6,0,4,12,10,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step441991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441992⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389299 : Forces 13 101 14 [1,7,6,0,4,12,10,11,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step425564
  decide +kernel

theorem step321708 : Forces 13 101 13 [1,7,6,0,4,12,10,11,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step389299
  decide +kernel

theorem step321709 : Forces 13 101 13 [1,7,6,0,4,0,10,11,9,12,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step228230 : Forces 13 101 12 [1,7,6,0,4,0,10,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step321706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321707⟩, True.intro⟩, step321708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228231 : Forces 13 101 12 [1,7,6,0,4,0,10,0,9,11,3,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step149562 : Forces 13 101 11 [1,7,6,0,4,0,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step228227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228228⟩, True.intro⟩, step228229⟩, True.intro⟩, step228230⟩, True.intro⟩, step228231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228232 : Forces 13 101 12 [1,7,6,0,4,0,0,10,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step228233 : Forces 13 101 12 [1,7,6,11,4,0,0,10,9,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x32629231482699062873103186),(1,p 0x19314914a4134473143188)] ?_
  decide +kernel

theorem step321710 : Forces 13 101 13 [1,7,6,0,4,11,0,10,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step321711 : Forces 13 101 13 [1,7,6,12,4,11,0,10,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step448548 : Forces 13 101 17 [1,7,6,0,4,11,12,10,9,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448549 : Forces 13 101 17 [1,7,6,16,4,11,12,10,9,0,3,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step448550 : Forces 13 101 17 [1,7,6,0,4,11,12,10,9,16,3,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step441994 : Forces 13 101 16 [1,7,6,0,4,11,12,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step448548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425565 : Forces 13 101 15 [1,7,6,0,4,11,12,10,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step441994
  decide +kernel

theorem step389300 : Forces 13 101 14 [1,7,6,0,4,11,12,10,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step425565
  decide +kernel

theorem step321712 : Forces 13 101 13 [1,7,6,0,4,11,12,10,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step389300
  decide +kernel

theorem step321713 : Forces 13 101 13 [1,7,6,0,4,11,0,10,9,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step228234 : Forces 13 101 12 [1,7,6,0,4,11,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step321710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321711⟩, True.intro⟩, True.intro⟩, step321712⟩, True.intro⟩, True.intro⟩, step321713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321714 : Forces 13 101 13 [1,7,6,0,4,0,11,10,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step321715 : Forces 13 101 13 [1,7,6,12,4,0,11,10,9,0,3,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step441995 : Forces 13 101 16 [1,7,6,0,4,12,11,10,9,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step441996 : Forces 13 101 16 [1,7,6,15,4,12,11,10,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step441997 : Forces 13 101 16 [1,7,6,0,4,12,11,10,9,15,3,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step425566 : Forces 13 101 15 [1,7,6,0,4,12,11,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step441995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389301 : Forces 13 101 14 [1,7,6,0,4,12,11,10,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step425566
  decide +kernel

theorem step321716 : Forces 13 101 13 [1,7,6,0,4,12,11,10,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step389301
  decide +kernel

theorem step321717 : Forces 13 101 13 [1,7,6,0,4,0,11,10,9,12,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step228235 : Forces 13 101 12 [1,7,6,0,4,0,11,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step321714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321715⟩, True.intro⟩, step321716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228236 : Forces 13 101 12 [1,7,6,0,4,0,0,10,9,11,3,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step149563 : Forces 13 101 11 [1,7,6,0,4,0,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step228232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228233⟩, True.intro⟩, step228234⟩, step228235⟩, True.intro⟩, True.intro⟩, step228236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149564 : Forces 13 101 11 [1,7,6,0,4,0,0,0,9,10,3,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step87534 : Forces 13 101 10 [1,7,6,0,4,0,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step149559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149560⟩, True.intro⟩, step149561⟩, step149562⟩, step149563⟩, True.intro⟩, step149564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87535 : Forces 13 101 10 [1,7,6,0,4,0,0,0,0,9,3,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step42303 : Forces 13 101 9 [1,7,6,0,4,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step87529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step87530⟩, True.intro⟩, step87531⟩, step87532⟩, step87533⟩, step87534⟩, step87535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19132 : Forces 13 101 8 [1,7,6,0,4,0,0,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step42303
  decide +kernel

theorem step19133 : Forces 13 101 8 [1,0,6,7,4,0,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(161,p 0x6596594c8314418820c3162882),(162,p 0x65965544831439881cc3162882),(887,p 0x659553447314318818c3162882),(80,p 0x65345118c60e1882)] ?_
  decide +kernel

end Pure13L101
