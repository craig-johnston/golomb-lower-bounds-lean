import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step56595 : Forces 13 101 10 [1,5,0,0,2,0,0,0,0,8,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step56596 : Forces 13 101 10 [1,5,9,0,2,0,0,0,0,8,3,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step56597 : Forces 13 101 10 [1,5,0,9,2,0,0,0,0,8,3,4] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step56598 : Forces 13 101 10 [1,5,0,0,2,9,0,0,0,8,3,4] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step108724 : Forces 13 101 11 [1,5,0,0,2,0,9,0,0,8,3,4] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step108725 : Forces 13 101 11 [1,5,10,0,2,0,9,0,0,8,3,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step108726 : Forces 13 101 11 [1,5,0,10,2,0,9,0,0,8,3,4] [] Required := by
  refine priced 9 [(1,p 0xcaa4a0e44731439882c518828c2),(2,p 0x4c8420318c),(1,p 0x4210)] ?_
  decide +kernel

theorem step108727 : Forces 13 101 11 [1,5,0,0,2,10,9,0,0,8,3,4] [] Required := by
  refine priced 10000 [(1111,p 0x32990838b1c318818c2),(2222,p 0x2a890838b1c318818c2),(2223,p 0x84202108)] ?_
  decide +kernel

theorem step263466 : Forces 13 101 13 [1,5,0,0,2,0,9,10,0,8,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step263467 : Forces 13 101 13 [1,5,12,0,2,0,9,10,0,8,3,4] [] Required := by
  refine priced 2 [(1,p 0x52523463142908)] ?_
  decide +kernel

theorem step353731 : Forces 13 101 14 [1,5,0,12,2,0,9,10,0,8,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step353732 : Forces 13 101 14 [1,5,13,12,2,0,9,10,0,8,3,4] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step353733 : Forces 13 101 14 [1,5,0,12,2,13,9,10,0,8,3,4] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step353734 : Forces 13 101 14 [1,5,0,12,2,0,9,10,13,8,3,4] [] Required := by
  refine priced 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] ?_
  decide +kernel

theorem step263468 : Forces 13 101 13 [1,5,0,12,2,0,9,10,0,8,3,4] [] Required := by
  refine splitGap ?_ step353731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353732⟩, True.intro⟩, True.intro⟩, step353733⟩, True.intro⟩, True.intro⟩, step353734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263469 : Forces 13 101 13 [1,5,0,0,2,12,9,10,0,8,3,4] [] Required := by
  refine priced 8 [(1,p 0xb92940b1c318818c2),(1,p 0x992940b1c318818c2),(2,p 0x25291618c6)] ?_
  decide +kernel

theorem step263470 : Forces 13 101 13 [1,5,0,0,2,0,9,10,12,8,3,4] [] Required := by
  refine priced 10000 [(833,p 0x890628f2c518828c2),(834,p 0x78e628b1c318818c2)] ?_
  decide +kernel

theorem step175395 : Forces 13 101 12 [1,5,0,0,2,0,9,10,0,8,3,4] [] Required := by
  refine splitGap ?_ step263466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263467⟩, step263468⟩, True.intro⟩, step263469⟩, True.intro⟩, True.intro⟩, step263470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108728 : Forces 13 101 11 [1,5,0,0,2,0,9,10,0,8,3,4] [] Required := by
  refine advance 9 11 ?_ step175395
  decide +kernel

theorem step108729 : Forces 13 101 11 [1,5,0,0,2,0,9,0,10,8,3,4] [] Required := by
  refine priced 10000 [(3333,p 0x4c841c78c628b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step56599 : Forces 13 101 10 [1,5,0,0,2,0,9,0,0,8,3,4] [] Required := by
  refine splitGap ?_ step108724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108725⟩, step108726⟩, True.intro⟩, step108727⟩, True.intro⟩, step108728⟩, step108729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108730 : Forces 13 101 11 [1,5,0,0,2,0,0,9,0,8,3,4] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step108731 : Forces 13 101 11 [1,5,10,0,2,0,0,9,0,8,3,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step108732 : Forces 13 101 11 [1,5,0,10,2,0,0,9,0,8,3,4] [] Required := by
  refine priced 9 [(1,p 0xc98941344731439882c518828c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step108733 : Forces 13 101 11 [1,5,0,0,2,10,0,9,0,8,3,4] [] Required := by
  refine priced 10 [(1,p 0xb9294111ce60e728b1c318818c2),(1,p 0x4c94a088e730b1c318818c2),(3,p 0x4a521ce71618c6),(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step263471 : Forces 13 101 13 [1,5,0,0,2,0,10,9,0,8,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step263472 : Forces 13 101 13 [1,5,12,0,2,0,10,9,0,8,3,4] [] Required := by
  refine priced 2 [(1,p 0x52523463142908)] ?_
  decide +kernel

theorem step263473 : Forces 13 101 13 [1,5,0,12,2,0,10,9,0,8,3,4] [] Required := by
  refine priced 10 [(1,p 0x64c4a04a4e44831439882c518828c2),(1,p 0x4a5234631418c6)] ?_
  decide +kernel

theorem step263474 : Forces 13 101 13 [1,5,0,0,2,12,10,9,0,8,3,4] [] Required := by
  refine priced 4 [(1,p 0xa92940b1c318818c2),(1,p 0x25291618c6)] ?_
  decide +kernel

theorem step263475 : Forces 13 101 13 [1,5,0,0,2,0,10,9,12,8,3,4] [] Required := by
  refine priced 10000 [(833,p 0x890628f2c518828c2),(834,p 0x78e628b1c318818c2)] ?_
  decide +kernel

theorem step175396 : Forces 13 101 12 [1,5,0,0,2,0,10,9,0,8,3,4] [] Required := by
  refine splitGap ?_ step263471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263472⟩, step263473⟩, True.intro⟩, step263474⟩, True.intro⟩, True.intro⟩, step263475⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108734 : Forces 13 101 11 [1,5,0,0,2,0,10,9,0,8,3,4] [] Required := by
  refine advance 9 11 ?_ step175396
  decide +kernel

theorem step108735 : Forces 13 101 11 [1,5,0,0,2,0,0,9,10,8,3,4] [] Required := by
  refine priced 4 [(1,p 0x2268c628b1c318818c2),(1,p 0x44d18c51618c6)] ?_
  decide +kernel

theorem step56600 : Forces 13 101 10 [1,5,0,0,2,0,0,9,0,8,3,4] [] Required := by
  refine splitGap ?_ step108730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108731⟩, step108732⟩, True.intro⟩, step108733⟩, step108734⟩, True.intro⟩, step108735⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56601 : Forces 13 101 10 [1,5,0,0,2,0,0,0,9,8,3,4] [] Required := by
  refine priced 33 [(1,p 0xca678e628d2c518828c2),(8,p 0x9a278c628b1c318818c2),(2,p 0x44f3463142908),(2,p 0x739c2908)] ?_
  decide +kernel

theorem step25662 : Forces 13 101 9 [1,5,0,0,2,0,0,0,0,8,3,4] [] Required := by
  refine splitGap ?_ step56595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56596⟩, step56597⟩, True.intro⟩, step56598⟩, step56599⟩, step56600⟩, step56601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4900 : Forces 13 101 7 [1,0,5,0,2,0,0,0,0,0,3,4] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f1483162882),(1,p 0xcb29a688e628d1083122082),(1,p 0x329a689e318a14840e1882)] ?_
  decide +kernel

theorem step4901 : Forces 13 101 7 [1,6,5,0,2,0,0,0,0,0,3,4] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step4902 : Forces 13 101 7 [1,0,5,6,2,0,0,0,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x32cb29a6418a1cc4162882),(1,p 0x32ca69a2398a18c4122082),(1,p 0x194d344f18c50e1882)] ?_
  decide +kernel

theorem step4903 : Forces 13 101 7 [1,0,5,0,2,6,0,0,0,0,3,4] [] Required := by
  refine priced 10001 [(618,p 0x65965524e612728f18831a3082),(28,p 0x6595d120e610728d18830e1882),(169,p 0x6574d120e60e728d14830e1882),(477,p 0x1955344739839ca14840e1882),(281,p 0x194d11ce70e1882)] ?_
  decide +kernel

theorem step25663 : Forces 13 101 9 [1,0,5,0,2,0,6,0,0,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step108736 : Forces 13 101 11 [1,8,5,0,2,0,6,0,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step108737 : Forces 13 101 11 [1,8,5,10,2,0,6,0,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step108738 : Forces 13 101 11 [1,8,5,0,2,10,6,0,0,0,3,4] [] Required := by
  refine priced 9999 [(476,p 0x19653250710830841478c41852082902),(2381,p 0x6534c841c2908)] ?_
  decide +kernel

theorem step175397 : Forces 13 101 12 [1,8,5,0,2,0,6,10,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step175398 : Forces 13 101 12 [1,8,5,11,2,0,6,10,0,0,3,4] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step175399 : Forces 13 101 12 [1,8,5,0,2,11,6,10,0,0,3,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step263476 : Forces 13 101 13 [1,8,5,0,2,0,6,10,11,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step263477 : Forces 13 101 13 [1,8,5,12,2,0,6,10,11,0,3,4] [] Required := by
  refine collision 1 5 6 9 27 ?_
  decide +kernel

theorem step263478 : Forces 13 101 13 [1,8,5,0,2,12,6,10,11,0,3,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step263479 : Forces 13 101 13 [1,8,5,0,2,0,6,10,11,12,3,4] [] Required := by
  refine priced 4 [(1,p 0xf1cc5162906)] ?_
  decide +kernel

theorem step175400 : Forces 13 101 12 [1,8,5,0,2,0,6,10,11,0,3,4] [] Required := by
  refine splitGap ?_ step263476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263477⟩, True.intro⟩, step263478⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175401 : Forces 13 101 12 [1,8,5,0,2,0,6,10,0,11,3,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step108739 : Forces 13 101 11 [1,8,5,0,2,0,6,10,0,0,3,4] [] Required := by
  refine splitGap ?_ step175397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175398⟩, True.intro⟩, step175399⟩, True.intro⟩, True.intro⟩, step175400⟩, step175401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175402 : Forces 13 101 12 [1,8,5,0,2,0,6,0,10,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step175403 : Forces 13 101 12 [1,8,5,11,2,0,6,0,10,0,3,4] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step175404 : Forces 13 101 12 [1,8,5,0,2,11,6,0,10,0,3,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step263480 : Forces 13 101 13 [1,8,5,0,2,0,6,11,10,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step263481 : Forces 13 101 13 [1,8,5,12,2,0,6,11,10,0,3,4] [] Required := by
  refine collision 1 5 6 9 27 ?_
  decide +kernel

theorem step263482 : Forces 13 101 13 [1,8,5,0,2,12,6,11,10,0,3,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step263483 : Forces 13 101 13 [1,8,5,0,2,0,6,11,10,12,3,4] [] Required := by
  refine priced 4 [(1,p 0xf1cc5162906)] ?_
  decide +kernel

theorem step175405 : Forces 13 101 12 [1,8,5,0,2,0,6,11,10,0,3,4] [] Required := by
  refine splitGap ?_ step263480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263481⟩, True.intro⟩, step263482⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175406 : Forces 13 101 12 [1,8,5,0,2,0,6,0,10,11,3,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step108740 : Forces 13 101 11 [1,8,5,0,2,0,6,0,10,0,3,4] [] Required := by
  refine splitGap ?_ step175402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175403⟩, True.intro⟩, step175404⟩, True.intro⟩, step175405⟩, True.intro⟩, step175406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108741 : Forces 13 101 11 [1,8,5,0,2,0,6,0,0,10,3,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step56602 : Forces 13 101 10 [1,8,5,0,2,0,6,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step108736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108737⟩, True.intro⟩, step108738⟩, True.intro⟩, step108739⟩, step108740⟩, step108741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25664 : Forces 13 101 9 [1,8,5,0,2,0,6,0,0,0,3,4] [] Required := by
  refine advance 0 2 ?_ step56602
  decide +kernel

theorem step25665 : Forces 13 101 9 [1,0,5,8,2,0,6,0,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step25666 : Forces 13 101 9 [1,0,5,0,2,8,6,0,0,0,3,4] [] Required := by
  refine priced 10006 [(556,p 0x32cb2520e250612828f1c831a3082),(1111,p 0xcaa990838910830e1882)] ?_
  decide +kernel

theorem step56603 : Forces 13 101 10 [1,0,5,0,2,0,6,8,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step56604 : Forces 13 101 10 [1,9,5,0,2,0,6,8,0,0,3,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step56605 : Forces 13 101 10 [1,0,5,9,2,0,6,8,0,0,3,4] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step56606 : Forces 13 101 10 [1,0,5,0,2,9,6,8,0,0,3,4] [] Required := by
  refine priced 4 [(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step56607 : Forces 13 101 10 [1,0,5,0,2,0,6,8,9,0,3,4] [] Required := by
  refine priced 10005 [(312,p 0x19314918a40b51c992628f1c83162882),(313,p 0x19314918a40b51c992628d1883162882),(313,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step108742 : Forces 13 101 11 [1,0,5,0,2,0,6,8,0,9,3,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step108743 : Forces 13 101 11 [1,10,5,0,2,0,6,8,0,9,3,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step108744 : Forces 13 101 11 [1,0,5,10,2,0,6,8,0,9,3,4] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step108745 : Forces 13 101 11 [1,0,5,0,2,10,6,8,0,9,3,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step108746 : Forces 13 101 11 [1,0,5,0,2,0,6,8,10,9,3,4] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step56608 : Forces 13 101 10 [1,0,5,0,2,0,6,8,0,9,3,4] [] Required := by
  refine splitGap ?_ step108742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step108743⟩, True.intro⟩, step108744⟩, True.intro⟩, step108745⟩, True.intro⟩, True.intro⟩, step108746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25667 : Forces 13 101 9 [1,0,5,0,2,0,6,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step56603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step56604⟩, True.intro⟩, step56605⟩, True.intro⟩, step56606⟩, True.intro⟩, True.intro⟩, step56607⟩, step56608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56609 : Forces 13 101 10 [1,0,5,0,2,0,6,0,8,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step175407 : Forces 13 101 12 [1,9,5,0,2,0,6,0,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step175408 : Forces 13 101 12 [1,9,5,11,2,0,6,0,8,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step263484 : Forces 13 101 13 [1,9,5,0,2,11,6,0,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step263485 : Forces 13 101 13 [1,9,5,12,2,11,6,0,8,0,3,4] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step263486 : Forces 13 101 13 [1,9,5,0,2,11,6,12,8,0,3,4] [] Required := by
  refine priced 13 [(1,p 0x19314918a40b51c78e41852082902),(1,p 0xb5282108)] ?_
  decide +kernel

theorem step263487 : Forces 13 101 13 [1,9,5,0,2,11,6,0,8,12,3,4] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step175409 : Forces 13 101 12 [1,9,5,0,2,11,6,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step263484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263485⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263486⟩, True.intro⟩, step263487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175410 : Forces 13 101 12 [1,9,5,0,2,0,6,11,8,0,3,4] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520628e4c931478e41852082902),(1,p 0xc98a48c5205a8e4c931478c41852082902)] ?_
  decide +kernel

theorem step175411 : Forces 13 101 12 [1,9,5,0,2,0,6,0,8,11,3,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step108747 : Forces 13 101 11 [1,9,5,0,2,0,6,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step175407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175408⟩, True.intro⟩, step175409⟩, True.intro⟩, step175410⟩, True.intro⟩, step175411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56610 : Forces 13 101 10 [1,9,5,0,2,0,6,0,8,0,3,4] [] Required := by
  refine advance 0 2 ?_ step108747
  decide +kernel

theorem step56611 : Forces 13 101 10 [1,0,5,9,2,0,6,0,8,0,3,4] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step56612 : Forces 13 101 10 [1,0,5,0,2,9,6,0,8,0,3,4] [] Required := by
  refine priced 10000 [(217,p 0x193149325a0e250612828f1c831a3082),(218,p 0x19314932520e250612828f1c831a3082),(217,p 0x19314932520e250612828f1c83162882),(652,p 0x192d4926420e14840e1882),(653,p 0xa1082)] ?_
  decide +kernel

theorem step56613 : Forces 13 101 10 [1,0,5,0,2,0,6,9,8,0,3,4] [] Required := by
  refine priced 10005 [(312,p 0x19314918a40b51c992628f1c83162882),(313,p 0x19314918a40b51c992628d1883162882),(313,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step56614 : Forces 13 101 10 [1,0,5,0,2,0,6,0,8,9,3,4] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step25668 : Forces 13 101 9 [1,0,5,0,2,0,6,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step56609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step56610⟩, True.intro⟩, step56611⟩, True.intro⟩, step56612⟩, True.intro⟩, step56613⟩, True.intro⟩, step56614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25669 : Forces 13 101 9 [1,0,5,0,2,0,6,0,0,8,3,4] [] Required := by
  refine priced 4 [(1,p 0x174c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step11656 : Forces 13 101 8 [1,0,5,0,2,0,6,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step25663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25664⟩, True.intro⟩, step25665⟩, True.intro⟩, step25666⟩, True.intro⟩, step25667⟩, step25668⟩, step25669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4904 : Forces 13 101 7 [1,0,5,0,2,0,6,0,0,0,3,4] [] Required := by
  refine advance 10 12 ?_ step11656
  decide +kernel

theorem step25670 : Forces 13 101 9 [1,0,5,0,2,0,0,6,0,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step108748 : Forces 13 101 11 [1,8,5,0,2,0,0,6,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step108749 : Forces 13 101 11 [1,8,5,10,2,0,0,6,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step108750 : Forces 13 101 11 [1,8,5,0,2,10,0,6,0,0,3,4] [] Required := by
  refine priced 10002 [(870,p 0x1964b4a0990730839468c41852082902),(434,p 0x65325282239cc1ce5162106),(1739,p 0x5494a439ce),(435,p 0x94a439ce)] ?_
  decide +kernel

theorem step175412 : Forces 13 101 12 [1,8,5,0,2,0,10,6,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step175413 : Forces 13 101 12 [1,8,5,11,2,0,10,6,0,0,3,4] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step175414 : Forces 13 101 12 [1,8,5,0,2,11,10,6,0,0,3,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step175415 : Forces 13 101 12 [1,8,5,0,2,0,10,6,11,0,3,4] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c931468c41852082902)] ?_
  decide +kernel

theorem step175416 : Forces 13 101 12 [1,8,5,0,2,0,10,6,0,11,3,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step108751 : Forces 13 101 11 [1,8,5,0,2,0,10,6,0,0,3,4] [] Required := by
  refine splitGap ?_ step175412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175413⟩, True.intro⟩, step175414⟩, True.intro⟩, True.intro⟩, step175415⟩, step175416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108752 : Forces 13 101 11 [1,8,5,0,2,0,0,6,10,0,3,4] [] Required := by
  refine priced 10 [(1,p 0x19314918a4154c931468c41852082902)] ?_
  decide +kernel

theorem step108753 : Forces 13 101 11 [1,8,5,0,2,0,0,6,0,10,3,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step56615 : Forces 13 101 10 [1,8,5,0,2,0,0,6,0,0,3,4] [] Required := by
  refine splitGap ?_ step108748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108749⟩, True.intro⟩, step108750⟩, step108751⟩, True.intro⟩, step108752⟩, step108753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25671 : Forces 13 101 9 [1,8,5,0,2,0,0,6,0,0,3,4] [] Required := by
  refine advance 0 2 ?_ step56615
  decide +kernel

theorem step25672 : Forces 13 101 9 [1,0,5,8,2,0,0,6,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a09a6418a1cc4162882),(1,p 0x196494a09a2398a18c4122082),(1,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step56616 : Forces 13 101 10 [1,0,5,0,2,8,0,6,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step56617 : Forces 13 101 10 [1,9,5,0,2,8,0,6,0,0,3,4] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step56618 : Forces 13 101 10 [1,0,5,9,2,8,0,6,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step56619 : Forces 13 101 10 [1,0,5,0,2,8,9,6,0,0,3,4] [] Required := by
  refine priced 4 [(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step56620 : Forces 13 101 10 [1,0,5,0,2,8,0,6,9,0,3,4] [] Required := by
  refine priced 10003 [(789,p 0x19314918a41324e612728d1883162882),(264,p 0x19314918a41324e612728d1883122082),(526,p 0x52941ce70e1882)] ?_
  decide +kernel

theorem step56621 : Forces 13 101 10 [1,0,5,0,2,8,0,6,0,9,3,4] [] Required := by
  refine priced 10002 [(333,p 0xc98941320e610728d1883162882),(334,p 0xc96941320e610728d1883122082),(1000,p 0xb92941120e60e728b14830e1882),(333,p 0x4a521ce70e1882)] ?_
  decide +kernel

theorem step25673 : Forces 13 101 9 [1,0,5,0,2,8,0,6,0,0,3,4] [] Required := by
  refine splitGap ?_ step56616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step56617⟩, True.intro⟩, step56618⟩, True.intro⟩, True.intro⟩, step56619⟩, True.intro⟩, step56620⟩, step56621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56622 : Forces 13 101 10 [1,0,5,0,2,0,8,6,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step56623 : Forces 13 101 10 [1,9,5,0,2,0,8,6,0,0,3,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step56624 : Forces 13 101 10 [1,0,5,9,2,0,8,6,0,0,3,4] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step56625 : Forces 13 101 10 [1,0,5,0,2,9,8,6,0,0,3,4] [] Required := by
  refine priced 4 [(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step56626 : Forces 13 101 10 [1,0,5,0,2,0,8,6,9,0,3,4] [] Required := by
  refine priced 10005 [(312,p 0x19314918a40b51c992628f1c83162882),(313,p 0x19314918a40b51c992628d1883162882),(313,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step108754 : Forces 13 101 11 [1,0,5,0,2,0,8,6,0,9,3,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step108755 : Forces 13 101 11 [1,10,5,0,2,0,8,6,0,9,3,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step108756 : Forces 13 101 11 [1,0,5,10,2,0,8,6,0,9,3,4] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step108757 : Forces 13 101 11 [1,0,5,0,2,10,8,6,0,9,3,4] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step108758 : Forces 13 101 11 [1,0,5,0,2,0,8,6,10,9,3,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step56627 : Forces 13 101 10 [1,0,5,0,2,0,8,6,0,9,3,4] [] Required := by
  refine splitGap ?_ step108754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step108755⟩, True.intro⟩, step108756⟩, True.intro⟩, step108757⟩, True.intro⟩, True.intro⟩, step108758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25674 : Forces 13 101 9 [1,0,5,0,2,0,8,6,0,0,3,4] [] Required := by
  refine splitGap ?_ step56622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step56623⟩, True.intro⟩, step56624⟩, True.intro⟩, step56625⟩, True.intro⟩, True.intro⟩, step56626⟩, step56627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25675 : Forces 13 101 9 [1,0,5,0,2,0,0,6,8,0,3,4] [] Required := by
  refine priced 20 [(2,p 0x32629231482a990628d1883162882),(1,p 0x44d18c50e1882)] ?_
  decide +kernel

theorem step25676 : Forces 13 101 9 [1,0,5,0,2,0,0,6,0,8,3,4] [] Required := by
  refine priced 10000 [(556,p 0x1931282a890628f1883162882),(277,p 0x1931282a890628d1883162882),(278,p 0x17252822890628b14830e1882),(556,p 0x4a5244d18c50e1882)] ?_
  decide +kernel

theorem step11657 : Forces 13 101 8 [1,0,5,0,2,0,0,6,0,0,3,4] [] Required := by
  refine splitGap ?_ step25670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25671⟩, True.intro⟩, step25672⟩, True.intro⟩, step25673⟩, step25674⟩, True.intro⟩, step25675⟩, step25676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4905 : Forces 13 101 7 [1,0,5,0,2,0,0,6,0,0,3,4] [] Required := by
  refine advance 10 12 ?_ step11657
  decide +kernel

theorem step25677 : Forces 13 101 9 [1,0,5,0,2,0,0,0,6,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step108759 : Forces 13 101 11 [1,8,5,0,2,0,0,0,6,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step108760 : Forces 13 101 11 [1,8,5,10,2,0,0,0,6,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step108761 : Forces 13 101 11 [1,8,5,0,2,10,0,0,6,0,3,4] [] Required := by
  refine priced 10 [(1,p 0x1931492e990730839468c41852082902),(2,p 0x294a2239ce)] ?_
  decide +kernel

theorem step175417 : Forces 13 101 12 [1,8,5,0,2,0,10,0,6,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step175418 : Forces 13 101 12 [1,8,5,11,2,0,10,0,6,0,3,4] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step175419 : Forces 13 101 12 [1,8,5,0,2,11,10,0,6,0,3,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step175420 : Forces 13 101 12 [1,8,5,0,2,0,10,11,6,0,3,4] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c931468c41852082902)] ?_
  decide +kernel

theorem step175421 : Forces 13 101 12 [1,8,5,0,2,0,10,0,6,11,3,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step108762 : Forces 13 101 11 [1,8,5,0,2,0,10,0,6,0,3,4] [] Required := by
  refine splitGap ?_ step175417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175418⟩, True.intro⟩, step175419⟩, True.intro⟩, step175420⟩, True.intro⟩, step175421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108763 : Forces 13 101 11 [1,8,5,0,2,0,0,10,6,0,3,4] [] Required := by
  refine priced 20 [(1,p 0x19314918a4174c931468c41852082902),(1,p 0x19314918a4134c931468c41852082902)] ?_
  decide +kernel

theorem step108764 : Forces 13 101 11 [1,8,5,0,2,0,0,0,6,10,3,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step56628 : Forces 13 101 10 [1,8,5,0,2,0,0,0,6,0,3,4] [] Required := by
  refine splitGap ?_ step108759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108760⟩, True.intro⟩, step108761⟩, step108762⟩, step108763⟩, True.intro⟩, step108764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25678 : Forces 13 101 9 [1,8,5,0,2,0,0,0,6,0,3,4] [] Required := by
  refine advance 0 2 ?_ step56628
  decide +kernel

theorem step25679 : Forces 13 101 9 [1,0,5,8,2,0,0,0,6,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x193149329a6418a1cc4162882),(1,p 0x193149269a2398a18c4122082),(1,p 0x18a51344f18c50e1882)] ?_
  decide +kernel

theorem step25680 : Forces 13 101 9 [1,0,5,0,2,8,0,0,6,0,3,4] [] Required := by
  refine priced 9999 [(714,p 0x32629265324e612728f1883162882),(536,p 0x3262924d11ce60e728b14830e1882),(357,p 0x14a5111ce70e1882),(179,p 0x111ce70a1082),(178,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step25681 : Forces 13 101 9 [1,0,5,0,2,0,8,0,6,0,3,4] [] Required := by
  refine priced 33 [(1,p 0x32629264b41c992628f1c831a3082),(1,p 0x32629264a41c992628f1883162882),(2,p 0x3262924c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step25682 : Forces 13 101 9 [1,0,5,0,2,0,0,8,6,0,3,4] [] Required := by
  refine priced 20 [(2,p 0x32629231482a990628d1883162882),(1,p 0x44d18c50e1882)] ?_
  decide +kernel

theorem step25683 : Forces 13 101 9 [1,0,5,0,2,0,0,0,6,8,3,4] [] Required := by
  refine priced 10000 [(48,p 0xcaea92629120831a3082),(104,p 0xcaea92628f1c831a3082),(48,p 0xcaea90628f1c831a3082),(19,p 0xcae890628f1c83162882),(200,p 0xcae890628d1883162882),(200,p 0xcaa890628d1883162882),(19,p 0xbaa890628d1883162882),(19,p 0xba288e628d1483162882),(57,p 0xba288e628b1483122082),(38,p 0xaa288e628b1483122082),(19,p 0xaa288c628b1483122082),(915,p 0x8a278c628910830e1882)] ?_
  decide +kernel

theorem step11658 : Forces 13 101 8 [1,0,5,0,2,0,0,0,6,0,3,4] [] Required := by
  refine splitGap ?_ step25677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25678⟩, True.intro⟩, step25679⟩, True.intro⟩, step25680⟩, step25681⟩, step25682⟩, True.intro⟩, step25683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4906 : Forces 13 101 7 [1,0,5,0,2,0,0,0,6,0,3,4] [] Required := by
  refine advance 10 12 ?_ step11658
  decide +kernel

theorem step4907 : Forces 13 101 7 [1,0,5,0,2,0,0,0,0,6,3,4] [] Required := by
  refine priced 10000 [(536,p 0x32caa890628d1883162882),(89,p 0x32aa288e628b14830e1882),(446,p 0x2e9a288e628b14830e1882),(179,p 0x2e9a278e628b14830e1882),(446,p 0x2a9a278e628b14830e1882),(268,p 0x4d144d18c50e1882)] ?_
  decide +kernel

theorem step1806 : Forces 13 101 6 [1,0,5,0,2,0,0,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step4900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4901⟩, True.intro⟩, step4902⟩, True.intro⟩, step4903⟩, step4904⟩, step4905⟩, step4906⟩, step4907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1807 : Forces 13 101 6 [1,0,0,5,2,0,0,0,0,0,3,4] [] Required := by
  refine collision 3 5 10 12 7 ?_
  decide +kernel

theorem step1808 : Forces 13 101 6 [1,0,0,0,2,5,0,0,0,0,3,4] [] Required := by
  refine collision 4 6 10 12 7 ?_
  decide +kernel

end Pure13L101
