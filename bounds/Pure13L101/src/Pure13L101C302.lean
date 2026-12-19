import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step26178 : Forces 13 101 9 [1,0,0,0,2,0,5,0,0,6,4,3] [8] Required := by
  refine priced 18 [(1,p 0x32c92839320c51e5962882),(1,p 0x3299283911cc51a4922082),(1,p 0x26990838f18c51638e1882)] ?_
  decide +kernel

theorem step176532 : Forces 13 101 12 [1,8,0,0,2,0,5,0,0,6,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step264453 : Forces 13 101 13 [1,8,11,0,2,0,5,0,0,6,4,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step264454 : Forces 13 101 13 [1,8,11,12,2,0,5,0,0,6,4,3] [] Required := by
  refine priced 4 [(1,p 0x5d121071e398a),(2,p 0x4210)] ?_
  decide +kernel

theorem step264455 : Forces 13 101 13 [1,8,11,0,2,12,5,0,0,6,4,3] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step406622 : Forces 13 101 15 [1,8,11,0,2,0,5,12,0,6,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step433258 : Forces 13 101 16 [1,8,11,14,2,0,5,12,0,6,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step433259 : Forces 13 101 16 [1,8,11,14,2,15,5,12,0,6,4,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step433260 : Forces 13 101 16 [1,8,11,14,2,0,5,12,15,6,4,3] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step406623 : Forces 13 101 15 [1,8,11,14,2,0,5,12,0,6,4,3] [] Required := by
  refine splitGap ?_ step433258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433259⟩, True.intro⟩, True.intro⟩, step433260⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406624 : Forces 13 101 15 [1,8,11,0,2,14,5,12,0,6,4,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step406625 : Forces 13 101 15 [1,8,11,0,2,0,5,12,14,6,4,3] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step354472 : Forces 13 101 14 [1,8,11,0,2,0,5,12,0,6,4,3] [] Required := by
  refine splitGap ?_ step406622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406623⟩, True.intro⟩, step406624⟩, True.intro⟩, True.intro⟩, step406625⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264456 : Forces 13 101 13 [1,8,11,0,2,0,5,12,0,6,4,3] [] Required := by
  refine advance 9 12 ?_ step354472
  decide +kernel

theorem step264457 : Forces 13 101 13 [1,8,11,0,2,0,5,0,12,6,4,3] [] Required := by
  refine priced 4 [(1,p 0x990838f1cc5162906)] ?_
  decide +kernel

theorem step176533 : Forces 13 101 12 [1,8,11,0,2,0,5,0,0,6,4,3] [] Required := by
  refine splitGap ?_ step264453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264454⟩, True.intro⟩, step264455⟩, True.intro⟩, step264456⟩, step264457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176534 : Forces 13 101 12 [1,8,0,11,2,0,5,0,0,6,4,3] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step176535 : Forces 13 101 12 [1,8,0,0,2,11,5,0,0,6,4,3] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step264458 : Forces 13 101 13 [1,8,0,0,2,0,5,11,0,6,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step406626 : Forces 13 101 15 [1,8,12,0,2,0,5,11,0,6,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step406627 : Forces 13 101 15 [1,8,12,14,2,0,5,11,0,6,4,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step406628 : Forces 13 101 15 [1,8,12,0,2,14,5,11,0,6,4,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step406629 : Forces 13 101 15 [1,8,12,0,2,0,5,11,14,6,4,3] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step354473 : Forces 13 101 14 [1,8,12,0,2,0,5,11,0,6,4,3] [] Required := by
  refine splitGap ?_ step406626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406627⟩, True.intro⟩, step406628⟩, True.intro⟩, True.intro⟩, step406629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264459 : Forces 13 101 13 [1,8,12,0,2,0,5,11,0,6,4,3] [] Required := by
  refine advance 9 12 ?_ step354473
  decide +kernel

theorem step264460 : Forces 13 101 13 [1,8,0,12,2,0,5,11,0,6,4,3] [] Required := by
  refine priced 9998 [(714,p 0x64c4a05a4e44831439882c518828c2),(2143,p 0x4a5234631418c6)] ?_
  decide +kernel

theorem step264461 : Forces 13 101 13 [1,8,0,0,2,12,5,11,0,6,4,3] [] Required := by
  refine priced 8 [(1,p 0xb92940b1c318818c2),(1,p 0x992940b1c318818c2),(2,p 0x25291618c6)] ?_
  decide +kernel

theorem step264462 : Forces 13 101 13 [1,8,0,0,2,0,5,11,12,6,4,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step176536 : Forces 13 101 12 [1,8,0,0,2,0,5,11,0,6,4,3] [] Required := by
  refine splitGap ?_ step264458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264459⟩, step264460⟩, True.intro⟩, step264461⟩, True.intro⟩, True.intro⟩, step264462⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176537 : Forces 13 101 12 [1,8,0,0,2,0,5,0,11,6,4,3] [] Required := by
  refine priced 10002 [(417,p 0x64c41c890628f2c518828c2),(1666,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step109691 : Forces 13 101 11 [1,8,0,0,2,0,5,0,0,6,4,3] [] Required := by
  refine splitGap ?_ step176532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176533⟩, step176534⟩, True.intro⟩, step176535⟩, True.intro⟩, step176536⟩, step176537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57474 : Forces 13 101 10 [1,8,0,0,2,0,5,0,0,6,4,3] [] Required := by
  refine advance 9 11 ?_ step109691
  decide +kernel

theorem step26179 : Forces 13 101 9 [1,8,0,0,2,0,5,0,0,6,4,3] [] Required := by
  refine advance 0 2 ?_ step57474
  decide +kernel

theorem step57475 : Forces 13 101 10 [1,0,8,0,2,0,5,0,0,6,4,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step57476 : Forces 13 101 10 [1,9,8,0,2,0,5,0,0,6,4,3] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step57477 : Forces 13 101 10 [1,0,8,9,2,0,5,0,0,6,4,3] [] Required := by
  refine priced 10000 [(48,p 0xcb25a0e549314418820c31a3082),(104,p 0xcb25a0e54931439881cc31a3082),(48,p 0xcb25a0e54831439881cc31a3082),(19,p 0xcb25a0e44831439881cc3162882),(200,p 0xcb25a0e448314318818c3162882),(200,p 0xcb2520e448314318818c3162882),(19,p 0xcae520e448314318818c3162882),(19,p 0x657210722398a18c4162882),(57,p 0x32b9083911cc5122082),(38,p 0x32a9083911cc5122082),(19,p 0x2aa90839118c5122082),(915,p 0x2a890838f18c50e1882)] ?_
  decide +kernel

theorem step57478 : Forces 13 101 10 [1,0,8,0,2,9,5,0,0,6,4,3] [] Required := by
  refine priced 5001 [(139,p 0xcb2620e2d061482911c831e3882),(324,p 0x32990838d14830e1882),(509,p 0x9a6420e14840e1882)] ?_
  decide +kernel

theorem step176538 : Forces 13 101 12 [1,0,8,0,2,0,5,9,0,6,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step433261 : Forces 13 101 16 [1,11,8,0,2,0,5,9,0,6,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step433262 : Forces 13 101 16 [1,11,8,15,2,0,5,9,0,6,4,3] [] Required := by
  refine priced 10004 [(667,p 0xc98940c49c89062873103186),(2000,p 0x25291a318a)] ?_
  decide +kernel

theorem step433263 : Forces 13 101 16 [1,11,8,0,2,15,5,9,0,6,4,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step433264 : Forces 13 101 16 [1,11,8,0,2,0,5,9,15,6,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c831468c41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step406630 : Forces 13 101 15 [1,11,8,0,2,0,5,9,0,6,4,3] [] Required := by
  refine splitGap ?_ step433261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433262⟩, True.intro⟩, step433263⟩, True.intro⟩, True.intro⟩, step433264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354474 : Forces 13 101 14 [1,11,8,0,2,0,5,9,0,6,4,3] [] Required := by
  refine advance 6 8 ?_ step406630
  decide +kernel

theorem step264463 : Forces 13 101 13 [1,11,8,0,2,0,5,9,0,6,4,3] [] Required := by
  refine advance 9 12 ?_ step354474
  decide +kernel

theorem step176539 : Forces 13 101 12 [1,11,8,0,2,0,5,9,0,6,4,3] [] Required := by
  refine advance 0 2 ?_ step264463
  decide +kernel

theorem step176540 : Forces 13 101 12 [1,0,8,11,2,0,5,9,0,6,4,3] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step176541 : Forces 13 101 12 [1,0,8,0,2,11,5,9,0,6,4,3] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step176542 : Forces 13 101 12 [1,0,8,0,2,0,5,9,11,6,4,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step109692 : Forces 13 101 11 [1,0,8,0,2,0,5,9,0,6,4,3] [] Required := by
  refine splitGap ?_ step176538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step176539⟩, True.intro⟩, step176540⟩, True.intro⟩, step176541⟩, True.intro⟩, True.intro⟩, step176542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57479 : Forces 13 101 10 [1,0,8,0,2,0,5,9,0,6,4,3] [] Required := by
  refine advance 9 11 ?_ step109692
  decide +kernel

theorem step57480 : Forces 13 101 10 [1,0,8,0,2,0,5,0,9,6,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step26180 : Forces 13 101 9 [1,0,8,0,2,0,5,0,0,6,4,3] [] Required := by
  refine splitGap ?_ step57475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step57476⟩, True.intro⟩, step57477⟩, True.intro⟩, step57478⟩, True.intro⟩, step57479⟩, step57480⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26181 : Forces 13 101 9 [1,0,0,8,2,0,5,0,0,6,4,3] [] Required := by
  refine collision 3 5 9 11 10 ?_
  decide +kernel

theorem step26182 : Forces 13 101 9 [1,0,0,0,2,8,5,0,0,6,4,3] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step26183 : Forces 13 101 9 [1,0,0,0,2,0,5,8,0,6,4,3] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step26184 : Forces 13 101 9 [1,0,0,0,2,0,5,0,8,6,4,3] [] Required := by
  refine priced 5 [(1,p 0xa92838f1cc51a58e1882)] ?_
  decide +kernel

theorem step11916 : Forces 13 101 8 [1,0,0,0,2,0,5,0,0,6,4,3] [] Required := by
  refine splitGap ?_ step26178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step26179⟩, step26180⟩, step26181⟩, True.intro⟩, step26182⟩, True.intro⟩, step26183⟩, step26184⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5081 : Forces 13 101 7 [1,0,0,0,2,0,5,0,0,6,4,3] [] Required := by
  refine advance 10 12 ?_ step11916
  decide +kernel

end Pure13L101
