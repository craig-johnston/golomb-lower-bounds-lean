import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1749 : Forces 13 101 6 [1,0,0,0,2,0,3,0,0,0,0,4] [5] Required := by
  refine priced 18 [(1,p 0x32cb2c92839320c51e5962882),(1,p 0x32cb299283911cc51a4922082),(1,p 0x32ca6990838f18c51638e1882)] ?_
  decide +kernel

theorem step11591 : Forces 13 101 8 [1,5,0,0,2,0,3,0,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c990628f2c518828c2),(1,p 0x196594c941c88e628d24418820c2),(1,p 0x196534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step11592 : Forces 13 101 8 [1,5,7,0,2,0,3,0,0,0,0,4] [] Required := by
  refine priced 10000 [(227,p 0xcb2caa520e4c931478c41852082902),(682,p 0xcb2caa520e44831468a41852082902),(227,p 0xcb2aa64a0e3c73142908),(455,p 0xcb2aa6420e3c73142908)] ?_
  decide +kernel

theorem step11593 : Forces 13 101 8 [1,5,0,7,2,0,3,0,0,0,0,4] [] Required := by
  refine priced 9 [(1,p 0xcb2caa520e4c831439882c518828c2),(1,p 0x2e5294)] ?_
  decide +kernel

theorem step11594 : Forces 13 101 8 [1,5,0,0,2,7,3,0,0,0,0,4] [] Required := by
  refine priced 10005 [(417,p 0xcb2cb25a0e29061282913c718838c2),(416,p 0x32caa990838d1c318818c2),(834,p 0x32caa990838b1c318818c2),(416,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step11595 : Forces 13 101 8 [1,5,0,0,2,0,3,7,0,0,0,4] [] Required := by
  refine priced 10001 [(909,p 0xcb2c96940a49c990628f2c518828c2),(455,p 0x6594c94a078e628b1c318818c2),(454,p 0x5ca52818c6)] ?_
  decide +kernel

theorem step11596 : Forces 13 101 8 [1,5,0,0,2,0,3,0,7,0,0,4] [] Required := by
  refine priced 10000 [(74,p 0xcb2629264c41ca9462913c718838c2),(148,p 0xcb2629264b41c992628f3c518828c2),(593,p 0xcb2629254a41c890628f2c518828c2),(518,p 0xcb25a924c941c78e628b1c318818c2),(371,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step11597 : Forces 13 101 8 [1,5,0,0,2,0,3,0,0,7,0,4] [] Required := by
  refine priced 10000 [(833,p 0xc98b51954a41c890628f2c518828c2),(834,p 0xc98b5154c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step25594 : Forces 13 101 9 [1,5,0,0,2,0,3,0,0,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step56505 : Forces 13 101 10 [1,5,8,0,2,0,3,0,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step56506 : Forces 13 101 10 [1,5,8,9,2,0,3,0,0,0,7,4] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step56507 : Forces 13 101 10 [1,5,8,0,2,9,3,0,0,0,7,4] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step108487 : Forces 13 101 11 [1,5,8,0,2,0,3,9,0,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step108488 : Forces 13 101 11 [1,5,8,10,2,0,3,9,0,0,7,4] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step108489 : Forces 13 101 11 [1,5,8,0,2,10,3,9,0,0,7,4] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step108490 : Forces 13 101 11 [1,5,8,0,2,0,3,9,10,0,7,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step108491 : Forces 13 101 11 [1,5,8,0,2,0,3,9,0,10,7,4] [] Required := by
  refine priced 11 [(1,p 0x64a4a0524e44831468a41852082902),(1,p 0x4a523c73142908),(2,p 0x4a52)] ?_
  decide +kernel

theorem step56508 : Forces 13 101 10 [1,5,8,0,2,0,3,9,0,0,7,4] [] Required := by
  refine splitGap ?_ step108487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108488⟩, True.intro⟩, step108489⟩, True.intro⟩, True.intro⟩, step108490⟩, step108491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108492 : Forces 13 101 11 [1,5,8,0,2,0,3,0,9,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step108493 : Forces 13 101 11 [1,5,8,10,2,0,3,0,9,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step108494 : Forces 13 101 11 [1,5,8,0,2,10,3,0,9,0,7,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step108495 : Forces 13 101 11 [1,5,8,0,2,0,3,10,9,0,7,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step108496 : Forces 13 101 11 [1,5,8,0,2,0,3,0,9,10,7,4] [] Required := by
  refine priced 4 [(1,p 0x992838f1cc5162906)] ?_
  decide +kernel

theorem step56509 : Forces 13 101 10 [1,5,8,0,2,0,3,0,9,0,7,4] [] Required := by
  refine splitGap ?_ step108492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108493⟩, True.intro⟩, step108494⟩, True.intro⟩, step108495⟩, True.intro⟩, step108496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56510 : Forces 13 101 10 [1,5,8,0,2,0,3,0,0,9,7,4] [] Required := by
  refine priced 10 [(1,p 0xcaa520e44831458a41852082902),(1,p 0xaa2420e3c73142908)] ?_
  decide +kernel

theorem step25595 : Forces 13 101 9 [1,5,8,0,2,0,3,0,0,0,7,4] [] Required := by
  refine splitGap ?_ step56505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56506⟩, True.intro⟩, step56507⟩, True.intro⟩, step56508⟩, step56509⟩, step56510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25596 : Forces 13 101 9 [1,5,0,8,2,0,3,0,0,0,7,4] [] Required := by
  refine priced 10000 [(926,p 0x32cae520e44831441882c518828c2),(185,p 0x32ca6420e44731439882c518828c2),(370,p 0xa528318c)] ?_
  decide +kernel

theorem step25597 : Forces 13 101 9 [1,5,0,0,2,8,3,0,0,0,7,4] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step25598 : Forces 13 101 9 [1,5,0,0,2,0,3,8,0,0,7,4] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step56511 : Forces 13 101 10 [1,5,0,0,2,0,3,0,8,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step108497 : Forces 13 101 11 [1,5,9,0,2,0,3,0,8,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step108498 : Forces 13 101 11 [1,5,9,10,2,0,3,0,8,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step108499 : Forces 13 101 11 [1,5,9,0,2,10,3,0,8,0,7,4] [] Required := by
  refine collision 0 3 4 7 15 ?_
  decide +kernel

theorem step108500 : Forces 13 101 11 [1,5,9,0,2,0,3,10,8,0,7,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step108501 : Forces 13 101 11 [1,5,9,0,2,0,3,0,8,10,7,4] [] Required := by
  refine priced 4 [(1,p 0x992838f1cc5162906)] ?_
  decide +kernel

theorem step56512 : Forces 13 101 10 [1,5,9,0,2,0,3,0,8,0,7,4] [] Required := by
  refine splitGap ?_ step108497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108498⟩, True.intro⟩, step108499⟩, True.intro⟩, step108500⟩, True.intro⟩, step108501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56513 : Forces 13 101 10 [1,5,0,9,2,0,3,0,8,0,7,4] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step56514 : Forces 13 101 10 [1,5,0,0,2,9,3,0,8,0,7,4] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step56515 : Forces 13 101 10 [1,5,0,0,2,0,3,9,8,0,7,4] [] Required := by
  refine priced 41 [(1,p 0x19314918a40b51c992628f2c518828c2),(2,p 0x19314916a40a51c992628f2c518828c2),(1,p 0x19314916a40a51c890628d2c518828c2),(1,p 0x5ca52478e628b1c318818c2)] ?_
  decide +kernel

theorem step56516 : Forces 13 101 10 [1,5,0,0,2,0,3,0,8,9,7,4] [] Required := by
  refine priced 9999 [(161,p 0x64c41c992628f2c518828c2),(645,p 0x5ca41c890628f2c518828c2),(162,p 0x4c941c78e628b2c318818c2),(645,p 0x44841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step25599 : Forces 13 101 9 [1,5,0,0,2,0,3,0,8,0,7,4] [] Required := by
  refine splitGap ?_ step56511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56512⟩, step56513⟩, True.intro⟩, step56514⟩, True.intro⟩, step56515⟩, True.intro⟩, step56516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25600 : Forces 13 101 9 [1,5,0,0,2,0,3,0,0,8,7,4] [] Required := by
  refine priced 10000 [(833,p 0x195ca41c890628f2c518828c2),(834,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step11598 : Forces 13 101 8 [1,5,0,0,2,0,3,0,0,0,7,4] [] Required := by
  refine splitGap ?_ step25594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25595⟩, step25596⟩, True.intro⟩, step25597⟩, True.intro⟩, step25598⟩, step25599⟩, step25600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4840 : Forces 13 101 7 [1,5,0,0,2,0,3,0,0,0,0,4] [] Required := by
  refine splitGap ?_ step11591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11592⟩, step11593⟩, True.intro⟩, step11594⟩, True.intro⟩, step11595⟩, step11596⟩, step11597⟩, step11598⟩, True.intro⟩
  decide +kernel

theorem step1750 : Forces 13 101 6 [1,5,0,0,2,0,3,0,0,0,0,4] [] Required := by
  refine advance 0 2 ?_ step4840
  decide +kernel

theorem step1751 : Forces 13 101 6 [1,0,5,0,2,0,3,0,0,0,0,4] [] Required := by
  refine priced 4 [(1,p 0x196554c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step1752 : Forces 13 101 6 [1,0,0,5,2,0,3,0,0,0,0,4] [] Required := by
  refine priced 9999 [(329,p 0x1965964a41c89062883106962882),(66,p 0x1965964941c89062883105962882),(263,p 0x1965964941c89062873105962882),(66,p 0x1965954941c89062873105962882),(197,p 0x1965954941c88e62873105962882),(197,p 0x196594c941c88e62873105922082),(724,p 0x32aa6421018c60a1082)] ?_
  decide +kernel

theorem step1753 : Forces 13 101 6 [1,0,0,0,2,5,3,0,0,0,0,4] [] Required := by
  refine priced 20 [(1,p 0x1965964941c4a0c25051e69a3082),(1,p 0xcb2ca6420e21061a48e1882),(1,p 0xcb2aa6420e21061a38e1882),(1,p 0x6554c842038a1082)] ?_
  decide +kernel

theorem step1754 : Forces 13 101 6 [1,0,0,0,2,0,3,5,0,0,0,4] [] Required := by
  refine priced 10001 [(667,p 0x19659312816939120c5225962882),(133,p 0x19655252812939120c5165962882),(533,p 0x19655252812939120c51648e1882),(667,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step1755 : Forces 13 101 6 [1,0,0,0,2,0,3,0,5,0,0,4] [] Required := by
  refine priced 9996 [(169,p 0x1964c524c98839528c52279e3882),(113,p 0x1964c524c98839324c51e6962882),(339,p 0x1964c524b94839320c51e6962882),(537,p 0x1964c524992838f1cc51658e1882),(254,p 0xb5ac38a1082),(848,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step1756 : Forces 13 101 6 [1,0,0,0,2,0,3,0,0,5,0,4] [] Required := by
  refine priced 9999 [(161,p 0x19316a32c96839120c51e7962882),(484,p 0x19316a32c96839120c51e5962882),(161,p 0x19316a32a94839120c51e5962882),(807,p 0x19316a2a890838f1cc51638e1882)] ?_
  decide +kernel

theorem step4841 : Forces 13 101 7 [1,0,0,0,2,0,3,0,0,0,5,4] [6] Required := by
  refine priced 18 [(1,p 0xcb2c92839320c51e5962882),(1,p 0xcb299283911cc51a4922082),(1,p 0xca6990838f18c51638e1882)] ?_
  decide +kernel

theorem step25601 : Forces 13 101 9 [1,6,0,0,2,0,3,0,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step108502 : Forces 13 101 11 [1,6,8,0,2,0,3,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step108503 : Forces 13 101 11 [1,6,8,10,2,0,3,0,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step108504 : Forces 13 101 11 [1,6,8,0,2,10,3,0,0,0,5,4] [] Required := by
  refine collision 0 3 4 7 15 ?_
  decide +kernel

theorem step175082 : Forces 13 101 12 [1,6,8,0,2,0,3,10,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step175083 : Forces 13 101 12 [1,6,8,11,2,0,3,10,0,0,5,4] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step175084 : Forces 13 101 12 [1,6,8,0,2,11,3,10,0,0,5,4] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step263167 : Forces 13 101 13 [1,6,8,0,2,0,3,10,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step263168 : Forces 13 101 13 [1,6,8,12,2,0,3,10,11,0,5,4] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step263169 : Forces 13 101 13 [1,6,8,0,2,12,3,10,11,0,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step263170 : Forces 13 101 13 [1,6,8,0,2,0,3,10,11,12,5,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step175085 : Forces 13 101 12 [1,6,8,0,2,0,3,10,11,0,5,4] [] Required := by
  refine splitGap ?_ step263167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263168⟩, True.intro⟩, step263169⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263171 : Forces 13 101 13 [1,6,8,0,2,0,3,10,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step263172 : Forces 13 101 13 [1,6,8,12,2,0,3,10,0,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step263173 : Forces 13 101 13 [1,6,8,0,2,12,3,10,0,11,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step263174 : Forces 13 101 13 [1,6,8,0,2,0,3,10,12,11,5,4] [] Required := by
  refine priced 10 [(1,p 0x4c931478a41852082902)] ?_
  decide +kernel

theorem step175086 : Forces 13 101 12 [1,6,8,0,2,0,3,10,0,11,5,4] [] Required := by
  refine splitGap ?_ step263171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263172⟩, True.intro⟩, step263173⟩, True.intro⟩, True.intro⟩, step263174⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108505 : Forces 13 101 11 [1,6,8,0,2,0,3,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step175082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175083⟩, True.intro⟩, step175084⟩, True.intro⟩, True.intro⟩, step175085⟩, step175086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175087 : Forces 13 101 12 [1,6,8,0,2,0,3,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step175088 : Forces 13 101 12 [1,6,8,11,2,0,3,0,10,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step175089 : Forces 13 101 12 [1,6,8,0,2,11,3,0,10,0,5,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step175090 : Forces 13 101 12 [1,6,8,0,2,0,3,11,10,0,5,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step175091 : Forces 13 101 12 [1,6,8,0,2,0,3,0,10,11,5,4] [] Required := by
  refine priced 4 [(1,p 0x992838f1cc5162906)] ?_
  decide +kernel

theorem step108506 : Forces 13 101 11 [1,6,8,0,2,0,3,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step175087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175088⟩, True.intro⟩, step175089⟩, True.intro⟩, step175090⟩, True.intro⟩, step175091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108507 : Forces 13 101 11 [1,6,8,0,2,0,3,0,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step56517 : Forces 13 101 10 [1,6,8,0,2,0,3,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step108502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108503⟩, True.intro⟩, step108504⟩, True.intro⟩, step108505⟩, step108506⟩, step108507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25602 : Forces 13 101 9 [1,6,8,0,2,0,3,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step56517
  decide +kernel

theorem step25603 : Forces 13 101 9 [1,6,0,8,2,0,3,0,0,0,5,4] [] Required := by
  refine priced 10000 [(926,p 0x32cae520e44831441882c518828c2),(185,p 0x32ca6420e44731439882c518828c2),(370,p 0xa528318c)] ?_
  decide +kernel

theorem step25604 : Forces 13 101 9 [1,6,0,0,2,8,3,0,0,0,5,4] [] Required := by
  refine priced 9999 [(476,p 0x32cb25a0e29061282913c718838c2),(953,p 0xca6990838b1c318818c2),(1428,p 0x2a4a52)] ?_
  decide +kernel

theorem step108508 : Forces 13 101 11 [1,6,0,0,2,0,3,8,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step263175 : Forces 13 101 13 [1,6,10,0,2,0,3,8,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step263176 : Forces 13 101 13 [1,6,10,12,2,0,3,8,0,0,5,4] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step263177 : Forces 13 101 13 [1,6,10,0,2,12,3,8,0,0,5,4] [] Required := by
  refine collision 0 3 4 7 17 ?_
  decide +kernel

theorem step263178 : Forces 13 101 13 [1,6,10,0,2,0,3,8,12,0,5,4] [] Required := by
  refine priced 10003 [(323,p 0xc98a48c5205a8e4c931478c41852082902),(322,p 0xc98a48c520528e4c931478c41852082902),(323,p 0xc98a48c520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step263179 : Forces 13 101 13 [1,6,10,0,2,0,3,8,0,12,5,4] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step175092 : Forces 13 101 12 [1,6,10,0,2,0,3,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step263175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263176⟩, True.intro⟩, step263177⟩, True.intro⟩, True.intro⟩, step263178⟩, step263179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108509 : Forces 13 101 11 [1,6,10,0,2,0,3,8,0,0,5,4] [] Required := by
  refine advance 6 8 ?_ step175092
  decide +kernel

theorem step108510 : Forces 13 101 11 [1,6,0,10,2,0,3,8,0,0,5,4] [] Required := by
  refine priced 10 [(1,p 0x1964c4a0524e448314418834518828c2)] ?_
  decide +kernel

theorem step108511 : Forces 13 101 11 [1,6,0,0,2,10,3,8,0,0,5,4] [] Required := by
  refine priced 9999 [(86,p 0x1964c4a0624e312618929344818840c2),(29,p 0x1964c4a0624e312612929344818840c2),(86,p 0x1964c4a0624e312612928f3c718838c2),(891,p 0x659252812938d24418820c2),(431,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step108512 : Forces 13 101 11 [1,6,0,0,2,0,3,8,10,0,5,4] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c99262913c518828c2)] ?_
  decide +kernel

theorem step263180 : Forces 13 101 13 [1,6,0,0,2,0,3,8,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step263181 : Forces 13 101 13 [1,6,12,0,2,0,3,8,0,10,5,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step263182 : Forces 13 101 13 [1,6,0,12,2,0,3,8,0,10,5,4] [] Required := by
  refine priced 9998 [(241,p 0x64c4a0624e4c8314418834518828c2),(241,p 0x64c4a05a4e44831441882c518828c2),(361,p 0x64a4a04a4e44831441882c518828c2),(241,p 0x64a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step263183 : Forces 13 101 13 [1,6,0,0,2,12,3,8,0,10,5,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step263184 : Forces 13 101 13 [1,6,0,0,2,0,3,8,12,10,5,4] [] Required := by
  refine priced 10002 [(75,p 0x990628f34518828c2),(373,p 0x990628f2c518828c2),(74,p 0x890628f2c518828c2),(299,p 0x890628d2c518828c2),(75,p 0x890628d2c518818c2),(149,p 0x78e628d1c318818c2),(373,p 0x78e628b1c318818c2),(149,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step175093 : Forces 13 101 12 [1,6,0,0,2,0,3,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step263180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263181⟩, step263182⟩, True.intro⟩, step263183⟩, True.intro⟩, True.intro⟩, step263184⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108513 : Forces 13 101 11 [1,6,0,0,2,0,3,8,0,10,5,4] [] Required := by
  refine advance 6 8 ?_ step175093
  decide +kernel

theorem step56518 : Forces 13 101 10 [1,6,0,0,2,0,3,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step108508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108509⟩, step108510⟩, True.intro⟩, step108511⟩, True.intro⟩, True.intro⟩, step108512⟩, step108513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25605 : Forces 13 101 9 [1,6,0,0,2,0,3,8,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step56518
  decide +kernel

theorem step108514 : Forces 13 101 11 [1,6,0,0,2,0,3,0,8,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step175094 : Forces 13 101 12 [1,6,10,0,2,0,3,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step175095 : Forces 13 101 12 [1,6,10,11,2,0,3,0,8,0,5,4] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step175096 : Forces 13 101 12 [1,6,10,0,2,11,3,0,8,0,5,4] [] Required := by
  refine collision 1 3 4 7 16 ?_
  decide +kernel

theorem step175097 : Forces 13 101 12 [1,6,10,0,2,0,3,11,8,0,5,4] [] Required := by
  refine priced 21 [(1,p 0xc98a48c520628e4c931478c41852082902),(1,p 0xc98a48b520528e4c931478a41852082902)] ?_
  decide +kernel

theorem step175098 : Forces 13 101 12 [1,6,10,0,2,0,3,0,8,11,5,4] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step108515 : Forces 13 101 11 [1,6,10,0,2,0,3,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step175094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175095⟩, True.intro⟩, step175096⟩, True.intro⟩, step175097⟩, True.intro⟩, step175098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108516 : Forces 13 101 11 [1,6,0,10,2,0,3,0,8,0,5,4] [] Required := by
  refine priced 10000 [(200,p 0x19314932620e4c931441883c518828c2),(533,p 0x1931492e520e44831439882c518828c2),(167,p 0x193149264a0e44831439882c518828c2),(300,p 0x193149264a0e3c731439882c318818c2)] ?_
  decide +kernel

theorem step108517 : Forces 13 101 11 [1,6,0,0,2,10,3,0,8,0,5,4] [] Required := by
  refine priced 9999 [(526,p 0x19314932620e29061482913c718838c2),(527,p 0x64b524890838b1c318818c2)] ?_
  decide +kernel

theorem step108518 : Forces 13 101 11 [1,6,0,0,2,0,3,10,8,0,5,4] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c99262913c518828c2)] ?_
  decide +kernel

theorem step108519 : Forces 13 101 11 [1,6,0,0,2,0,3,0,8,10,5,4] [] Required := by
  refine priced 10000 [(833,p 0x5ca41c890628f2c518828c2),(417,p 0x4c941c78e628b1c318818c2),(417,p 0x44841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step56519 : Forces 13 101 10 [1,6,0,0,2,0,3,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step108514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108515⟩, step108516⟩, True.intro⟩, step108517⟩, True.intro⟩, step108518⟩, True.intro⟩, step108519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25606 : Forces 13 101 9 [1,6,0,0,2,0,3,0,8,0,5,4] [] Required := by
  refine advance 10 12 ?_ step56519
  decide +kernel

theorem step25607 : Forces 13 101 9 [1,6,0,0,2,0,3,0,0,8,5,4] [] Required := by
  refine priced 10000 [(417,p 0x1964b41c890628f2c518828c2),(416,p 0x195ca41c890628f2c518828c2),(834,p 0x1544841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step11599 : Forces 13 101 8 [1,6,0,0,2,0,3,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step25601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25602⟩, step25603⟩, True.intro⟩, step25604⟩, True.intro⟩, step25605⟩, step25606⟩, step25607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4842 : Forces 13 101 7 [1,6,0,0,2,0,3,0,0,0,5,4] [] Required := by
  refine advance 0 2 ?_ step11599
  decide +kernel

theorem step11600 : Forces 13 101 8 [1,0,6,0,2,0,3,0,0,0,5,4] [7] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step108520 : Forces 13 101 11 [1,7,6,0,2,0,3,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step108521 : Forces 13 101 11 [1,7,6,10,2,0,3,0,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step108522 : Forces 13 101 11 [1,7,6,0,2,10,3,0,0,0,5,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step108523 : Forces 13 101 11 [1,7,6,0,2,0,3,10,0,0,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step175099 : Forces 13 101 12 [1,7,6,0,2,0,3,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step175100 : Forces 13 101 12 [1,7,6,11,2,0,3,0,10,0,5,4] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step175101 : Forces 13 101 12 [1,7,6,0,2,11,3,0,10,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step175102 : Forces 13 101 12 [1,7,6,0,2,0,3,11,10,0,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step175103 : Forces 13 101 12 [1,7,6,0,2,0,3,0,10,11,5,4] [] Required := by
  refine priced 4 [(1,p 0x992838f1cc5162906)] ?_
  decide +kernel

theorem step108524 : Forces 13 101 11 [1,7,6,0,2,0,3,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step175099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175100⟩, True.intro⟩, step175101⟩, True.intro⟩, step175102⟩, True.intro⟩, step175103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175104 : Forces 13 101 12 [1,7,6,0,2,0,3,0,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step175105 : Forces 13 101 12 [1,7,6,11,2,0,3,0,0,10,5,4] [] Required := by
  refine collision 2 5 9 12 19 ?_
  decide +kernel

theorem step175106 : Forces 13 101 12 [1,7,6,0,2,11,3,0,0,10,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step175107 : Forces 13 101 12 [1,7,6,0,2,0,3,11,0,10,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step175108 : Forces 13 101 12 [1,7,6,0,2,0,3,0,11,10,5,4] [] Required := by
  refine priced 4 [(1,p 0x992838f1cc5162906)] ?_
  decide +kernel

theorem step108525 : Forces 13 101 11 [1,7,6,0,2,0,3,0,0,10,5,4] [] Required := by
  refine splitGap ?_ step175104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175105⟩, True.intro⟩, step175106⟩, True.intro⟩, step175107⟩, step175108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56520 : Forces 13 101 10 [1,7,6,0,2,0,3,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step108520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108521⟩, True.intro⟩, step108522⟩, True.intro⟩, step108523⟩, step108524⟩, step108525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25608 : Forces 13 101 9 [1,7,6,0,2,0,3,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step56520
  decide +kernel

theorem step11601 : Forces 13 101 8 [1,7,6,0,2,0,3,0,0,0,5,4] [] Required := by
  refine advance 0 2 ?_ step25608
  decide +kernel

theorem step11602 : Forces 13 101 8 [1,0,6,7,2,0,3,0,0,0,5,4] [] Required := by
  refine collision 3 5 10 12 9 ?_
  decide +kernel

theorem step11603 : Forces 13 101 8 [1,0,6,0,2,7,3,0,0,0,5,4] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step11604 : Forces 13 101 8 [1,0,6,0,2,0,3,7,0,0,5,4] [] Required := by
  refine priced 80 [(4,p 0x32c96940a49c890628d1483162882),(1,p 0x32c94940949c890628b1483162882),(9,p 0x32a92940949c88e628b14830e1882),(1,p 0x2a4a5218c60e1882)] ?_
  decide +kernel

theorem step11605 : Forces 13 101 8 [1,0,6,0,2,0,3,0,7,0,5,4] [] Required := by
  refine priced 100 [(3,p 0x32629264c41c992628f1c83162882),(2,p 0x32629254941c992628f1c83162882),(10,p 0x325a924c941c78e628b14830e1882),(10,p 0xa1082)] ?_
  decide +kernel

theorem step11606 : Forces 13 101 8 [1,0,6,0,2,0,3,0,0,7,5,4] [] Required := by
  refine priced 80 [(2,p 0x1964b41c890628d1883162882),(3,p 0x1954941c88e628b14830e1882),(12,p 0x154c841c78e628b14830e1882),(1,p 0x9a2420e18c60e1882)] ?_
  decide +kernel

theorem step4843 : Forces 13 101 7 [1,0,6,0,2,0,3,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step11600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11601⟩, True.intro⟩, step11602⟩, True.intro⟩, step11603⟩, True.intro⟩, step11604⟩, step11605⟩, step11606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4844 : Forces 13 101 7 [1,0,0,6,2,0,3,0,0,0,5,4] [] Required := by
  refine priced 9998 [(238,p 0x65964c41ca92628931079e3882),(476,p 0x6595ca41c89062873105962882),(238,p 0x65954a41c88e62873105962882),(715,p 0x294a0a1082)] ?_
  decide +kernel

theorem step4845 : Forces 13 101 7 [1,0,0,0,2,6,3,0,0,0,5,4] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step4846 : Forces 13 101 7 [1,0,0,0,2,0,3,6,0,0,5,4] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step4847 : Forces 13 101 7 [1,0,0,0,2,0,3,0,6,0,5,4] [] Required := by
  refine priced 10000 [(208,p 0x64c524c98839324c51e7962882),(417,p 0x64c524b94839324c51e7962882),(625,p 0x64c524992838f1cc51658e1882)] ?_
  decide +kernel

theorem step4848 : Forces 13 101 7 [1,0,0,0,2,0,3,0,0,6,5,4] [] Required := by
  refine priced 10000 [(417,p 0x32c96839120c51e5962882),(416,p 0x32b94839120c51e5962882),(417,p 0x2e890838f1cc51638e1882),(417,p 0x26890838f1cc51638e1882)] ?_
  decide +kernel

theorem step1757 : Forces 13 101 6 [1,0,0,0,2,0,3,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step4841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4842⟩, step4843⟩, step4844⟩, True.intro⟩, step4845⟩, True.intro⟩, step4846⟩, step4847⟩, step4848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step511 : Forces 13 101 5 [1,0,0,0,2,0,3,0,0,0,0,4] [] Required := by
  refine splitGap ?_ step1749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1750⟩, step1751⟩, step1752⟩, True.intro⟩, step1753⟩, True.intro⟩, step1754⟩, step1755⟩, step1756⟩, step1757⟩, True.intro⟩
  decide +kernel

end Pure13L101
