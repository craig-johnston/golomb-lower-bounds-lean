import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32735 : Forces 13 101 9 [1,3,0,0,7,0,5,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step70123 : Forces 13 101 10 [1,3,8,0,7,0,5,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step70124 : Forces 13 101 10 [1,3,8,9,7,0,5,0,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step127481 : Forces 13 101 11 [1,3,8,0,7,9,5,0,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4659250712830841478a41852082902),(1,p 0x19316a32992838841868841842082102),(1,p 0xc98b5134c841c2908)] ?_
  decide +kernel

theorem step127482 : Forces 13 101 11 [1,3,8,10,7,9,5,0,0,6,0,2] [] Required := by
  refine collision 1 4 4 7 21 ?_
  decide +kernel

theorem step127483 : Forces 13 101 11 [1,3,8,0,7,9,5,10,0,6,0,2] [] Required := by
  refine priced 10003 [(435,p 0x19316a326250312714930a49488e41872083902),(217,p 0x3262d45494a02108),(2391,p 0x18b5894a42108)] ?_
  decide +kernel

theorem step127484 : Forces 13 101 11 [1,3,8,0,7,9,5,0,10,6,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step127485 : Forces 13 101 11 [1,3,8,0,7,9,5,0,0,6,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step70125 : Forces 13 101 10 [1,3,8,0,7,9,5,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step127481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127482⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127483⟩, step127484⟩, True.intro⟩, step127485⟩, True.intro⟩
  decide +kernel

theorem step127486 : Forces 13 101 11 [1,3,8,0,7,0,5,9,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step127487 : Forces 13 101 11 [1,3,8,10,7,0,5,9,0,6,0,2] [] Required := by
  refine priced 10001 [(1429,p 0x19316a2a5250252722398a),(714,p 0xc98b51525281e318a),(714,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step370915 : Forces 13 101 14 [1,3,8,0,7,10,5,9,0,6,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step370916 : Forces 13 101 14 [1,3,8,13,7,10,5,9,0,6,0,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step370917 : Forces 13 101 14 [1,3,8,0,7,10,5,9,13,6,0,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step370918 : Forces 13 101 14 [1,3,8,0,7,10,5,9,0,6,13,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step292216 : Forces 13 101 13 [1,3,8,0,7,10,5,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step370915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step370916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370917⟩, True.intro⟩, step370918⟩, True.intro⟩
  decide +kernel

theorem step201646 : Forces 13 101 12 [1,3,8,0,7,10,5,9,0,6,0,2] [] Required := by
  refine advance 0 3 ?_ step292216
  decide +kernel

theorem step127488 : Forces 13 101 11 [1,3,8,0,7,10,5,9,0,6,0,2] [] Required := by
  refine advance 1 3 ?_ step201646
  decide +kernel

theorem step127489 : Forces 13 101 11 [1,3,8,0,7,0,5,9,10,6,0,2] [] Required := by
  refine priced 20 [(2,p 0xc98b50c5a462d04c831468a41852082902),(1,p 0x3262d43c73142908)] ?_
  decide +kernel

theorem step127490 : Forces 13 101 11 [1,3,8,0,7,0,5,9,0,6,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step70126 : Forces 13 101 10 [1,3,8,0,7,0,5,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step127486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127487⟩, True.intro⟩, step127488⟩, True.intro⟩, True.intro⟩, step127489⟩, True.intro⟩, step127490⟩, True.intro⟩
  decide +kernel

theorem step127491 : Forces 13 101 11 [1,3,8,0,7,0,5,0,9,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step127492 : Forces 13 101 11 [1,3,8,10,7,0,5,0,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step127493 : Forces 13 101 11 [1,3,8,0,7,10,5,0,9,6,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step127494 : Forces 13 101 11 [1,3,8,0,7,0,5,10,9,6,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step127495 : Forces 13 101 11 [1,3,8,0,7,0,5,0,9,6,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step70127 : Forces 13 101 10 [1,3,8,0,7,0,5,0,9,6,0,2] [] Required := by
  refine splitGap ?_ step127491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127492⟩, True.intro⟩, step127493⟩, True.intro⟩, step127494⟩, True.intro⟩, True.intro⟩, step127495⟩, True.intro⟩
  decide +kernel

theorem step70128 : Forces 13 101 10 [1,3,8,0,7,0,5,0,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step32736 : Forces 13 101 9 [1,3,8,0,7,0,5,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step70123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70124⟩, True.intro⟩, step70125⟩, True.intro⟩, step70126⟩, step70127⟩, True.intro⟩, step70128⟩, True.intro⟩
  decide +kernel

theorem step70129 : Forces 13 101 10 [1,3,0,8,7,0,5,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step70130 : Forces 13 101 10 [1,3,9,8,7,0,5,0,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step127496 : Forces 13 101 11 [1,3,0,8,7,9,5,0,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step127497 : Forces 13 101 11 [1,3,10,8,7,9,5,0,0,6,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step127498 : Forces 13 101 11 [1,3,0,8,7,9,5,10,0,6,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step127499 : Forces 13 101 11 [1,3,0,8,7,9,5,0,10,6,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step127500 : Forces 13 101 11 [1,3,0,8,7,9,5,0,0,6,10,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step70131 : Forces 13 101 10 [1,3,0,8,7,9,5,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step127496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127498⟩, step127499⟩, True.intro⟩, step127500⟩, True.intro⟩
  decide +kernel

theorem step127501 : Forces 13 101 11 [1,3,0,8,7,0,5,9,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step127502 : Forces 13 101 11 [1,3,10,8,7,0,5,9,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step127503 : Forces 13 101 11 [1,3,0,8,7,10,5,9,0,6,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step127504 : Forces 13 101 11 [1,3,0,8,7,0,5,9,10,6,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step201647 : Forces 13 101 12 [1,3,0,8,7,0,5,9,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step201648 : Forces 13 101 12 [1,3,11,8,7,0,5,9,0,6,10,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step201649 : Forces 13 101 12 [1,3,0,8,7,11,5,9,0,6,10,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step201650 : Forces 13 101 12 [1,3,0,8,7,0,5,9,11,6,10,2] [] Required := by
  refine priced 9999 [(833,p 0x4c831439882c518828c2),(278,p 0x44731431882c518828c2),(833,p 0x318c)] ?_
  decide +kernel

theorem step127505 : Forces 13 101 11 [1,3,0,8,7,0,5,9,0,6,10,2] [] Required := by
  refine splitGap ?_ step201647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201648⟩, True.intro⟩, True.intro⟩, step201649⟩, True.intro⟩, True.intro⟩, step201650⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70132 : Forces 13 101 10 [1,3,0,8,7,0,5,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step127501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127502⟩, True.intro⟩, True.intro⟩, step127503⟩, True.intro⟩, True.intro⟩, step127504⟩, True.intro⟩, step127505⟩, True.intro⟩
  decide +kernel

theorem step70133 : Forces 13 101 10 [1,3,0,8,7,0,5,0,9,6,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step70134 : Forces 13 101 10 [1,3,0,8,7,0,5,0,0,6,9,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step32737 : Forces 13 101 9 [1,3,0,8,7,0,5,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step70129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70130⟩, True.intro⟩, True.intro⟩, step70131⟩, True.intro⟩, step70132⟩, step70133⟩, True.intro⟩, step70134⟩, True.intro⟩
  decide +kernel

theorem step70135 : Forces 13 101 10 [1,3,0,0,7,8,5,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step70136 : Forces 13 101 10 [1,3,9,0,7,8,5,0,0,6,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step127506 : Forces 13 101 11 [1,3,0,9,7,8,5,0,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step127507 : Forces 13 101 11 [1,3,10,9,7,8,5,0,0,6,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step127508 : Forces 13 101 11 [1,3,0,9,7,8,5,10,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step127509 : Forces 13 101 11 [1,3,0,9,7,8,5,0,10,6,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step127510 : Forces 13 101 11 [1,3,0,9,7,8,5,0,0,6,10,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step70137 : Forces 13 101 10 [1,3,0,9,7,8,5,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step127506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127508⟩, step127509⟩, True.intro⟩, step127510⟩, True.intro⟩
  decide +kernel

theorem step70138 : Forces 13 101 10 [1,3,0,0,7,8,5,9,0,6,0,2] [] Required := by
  refine priced 9998 [(333,p 0x3262d464c4a0624e29261492913c718838c2),(1000,p 0x64c5a8a92940d1c318818c2),(500,p 0x64c5a8a92940b1c318818c2),(167,p 0x19316a12948b1c318818c2)] ?_
  decide +kernel

theorem step70139 : Forces 13 101 10 [1,3,0,0,7,8,5,0,9,6,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step70140 : Forces 13 101 10 [1,3,0,0,7,8,5,0,0,6,9,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step32738 : Forces 13 101 9 [1,3,0,0,7,8,5,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step70135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70136⟩, step70137⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70138⟩, step70139⟩, True.intro⟩, step70140⟩, True.intro⟩
  decide +kernel

theorem step70141 : Forces 13 101 10 [1,3,0,0,7,0,5,8,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step70142 : Forces 13 101 10 [1,3,9,0,7,0,5,8,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step127511 : Forces 13 101 11 [1,3,0,9,7,0,5,8,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step127512 : Forces 13 101 11 [1,3,10,9,7,0,5,8,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step201651 : Forces 13 101 12 [1,3,0,9,7,10,5,8,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step201652 : Forces 13 101 12 [1,3,11,9,7,10,5,8,0,6,0,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step201653 : Forces 13 101 12 [1,3,0,9,7,10,5,8,11,6,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step201654 : Forces 13 101 12 [1,3,0,9,7,10,5,8,0,6,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step127513 : Forces 13 101 11 [1,3,0,9,7,10,5,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step201651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201653⟩, True.intro⟩, step201654⟩, True.intro⟩
  decide +kernel

theorem step127514 : Forces 13 101 11 [1,3,0,9,7,0,5,8,10,6,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step127515 : Forces 13 101 11 [1,3,0,9,7,0,5,8,0,6,10,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step70143 : Forces 13 101 10 [1,3,0,9,7,0,5,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step127511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127512⟩, True.intro⟩, True.intro⟩, step127513⟩, True.intro⟩, True.intro⟩, step127514⟩, True.intro⟩, step127515⟩, True.intro⟩
  decide +kernel

theorem step127516 : Forces 13 101 11 [1,3,0,0,7,9,5,8,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step127517 : Forces 13 101 11 [1,3,10,0,7,9,5,8,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step201655 : Forces 13 101 12 [1,3,0,10,7,9,5,8,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step201656 : Forces 13 101 12 [1,3,11,10,7,9,5,8,0,6,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step201657 : Forces 13 101 12 [1,3,0,10,7,9,5,8,11,6,0,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step201658 : Forces 13 101 12 [1,3,0,10,7,9,5,8,0,6,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step127518 : Forces 13 101 11 [1,3,0,10,7,9,5,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step201655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201656⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201657⟩, True.intro⟩, step201658⟩, True.intro⟩
  decide +kernel

theorem step127519 : Forces 13 101 11 [1,3,0,0,7,9,5,8,10,6,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step127520 : Forces 13 101 11 [1,3,0,0,7,9,5,8,0,6,10,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step70144 : Forces 13 101 10 [1,3,0,0,7,9,5,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step127516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127517⟩, step127518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127519⟩, True.intro⟩, step127520⟩, True.intro⟩
  decide +kernel

theorem step70145 : Forces 13 101 10 [1,3,0,0,7,0,5,8,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step127521 : Forces 13 101 11 [1,3,0,0,7,0,5,8,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step127522 : Forces 13 101 11 [1,3,10,0,7,0,5,8,0,6,9,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step127523 : Forces 13 101 11 [1,3,0,10,7,0,5,8,0,6,9,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step127524 : Forces 13 101 11 [1,3,0,0,7,10,5,8,0,6,9,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step127525 : Forces 13 101 11 [1,3,0,0,7,0,5,8,10,6,9,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step70146 : Forces 13 101 10 [1,3,0,0,7,0,5,8,0,6,9,2] [] Required := by
  refine splitGap ?_ step127521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127522⟩, step127523⟩, True.intro⟩, step127524⟩, True.intro⟩, True.intro⟩, step127525⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32739 : Forces 13 101 9 [1,3,0,0,7,0,5,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step70141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70142⟩, step70143⟩, True.intro⟩, step70144⟩, True.intro⟩, True.intro⟩, step70145⟩, True.intro⟩, step70146⟩, True.intro⟩
  decide +kernel

theorem step70147 : Forces 13 101 10 [1,3,0,0,7,0,5,0,8,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step127526 : Forces 13 101 11 [1,3,9,0,7,0,5,0,8,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step127527 : Forces 13 101 11 [1,3,9,10,7,0,5,0,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step201659 : Forces 13 101 12 [1,3,9,0,7,10,5,0,8,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step201660 : Forces 13 101 12 [1,3,9,11,7,10,5,0,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a),(1,p 0x64c5a862d24c941c420c),(1,p 0x19316a26420e)] ?_
  decide +kernel

theorem step201661 : Forces 13 101 12 [1,3,9,0,7,10,5,11,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step201662 : Forces 13 101 12 [1,3,9,0,7,10,5,0,8,6,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step127528 : Forces 13 101 11 [1,3,9,0,7,10,5,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step201659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step201660⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201661⟩, True.intro⟩, True.intro⟩, step201662⟩, True.intro⟩
  decide +kernel

theorem step127529 : Forces 13 101 11 [1,3,9,0,7,0,5,10,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step127530 : Forces 13 101 11 [1,3,9,0,7,0,5,0,8,6,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step70148 : Forces 13 101 10 [1,3,9,0,7,0,5,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step127526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127527⟩, True.intro⟩, step127528⟩, True.intro⟩, step127529⟩, True.intro⟩, True.intro⟩, step127530⟩, True.intro⟩
  decide +kernel

theorem step127531 : Forces 13 101 11 [1,3,0,9,7,0,5,0,8,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step127532 : Forces 13 101 11 [1,3,10,9,7,0,5,0,8,6,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step201663 : Forces 13 101 12 [1,3,0,9,7,10,5,0,8,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step201664 : Forces 13 101 12 [1,3,11,9,7,10,5,0,8,6,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step201665 : Forces 13 101 12 [1,3,0,9,7,10,5,11,8,6,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step201666 : Forces 13 101 12 [1,3,0,9,7,10,5,0,8,6,11,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step127533 : Forces 13 101 11 [1,3,0,9,7,10,5,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step201663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201665⟩, True.intro⟩, True.intro⟩, step201666⟩, True.intro⟩
  decide +kernel

theorem step127534 : Forces 13 101 11 [1,3,0,9,7,0,5,10,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step127535 : Forces 13 101 11 [1,3,0,9,7,0,5,0,8,6,10,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step70149 : Forces 13 101 10 [1,3,0,9,7,0,5,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step127531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127532⟩, True.intro⟩, True.intro⟩, step127533⟩, True.intro⟩, step127534⟩, True.intro⟩, True.intro⟩, step127535⟩, True.intro⟩
  decide +kernel

theorem step70150 : Forces 13 101 10 [1,3,0,0,7,9,5,0,8,6,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step70151 : Forces 13 101 10 [1,3,0,0,7,0,5,9,8,6,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step127536 : Forces 13 101 11 [1,3,0,0,7,0,5,0,8,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step127537 : Forces 13 101 11 [1,3,10,0,7,0,5,0,8,6,9,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step127538 : Forces 13 101 11 [1,3,0,10,7,0,5,0,8,6,9,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step127539 : Forces 13 101 11 [1,3,0,0,7,10,5,0,8,6,9,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step127540 : Forces 13 101 11 [1,3,0,0,7,0,5,10,8,6,9,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step70152 : Forces 13 101 10 [1,3,0,0,7,0,5,0,8,6,9,2] [] Required := by
  refine splitGap ?_ step127536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127537⟩, step127538⟩, True.intro⟩, step127539⟩, True.intro⟩, step127540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32740 : Forces 13 101 9 [1,3,0,0,7,0,5,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step70147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70148⟩, step70149⟩, True.intro⟩, step70150⟩, True.intro⟩, step70151⟩, True.intro⟩, True.intro⟩, step70152⟩, True.intro⟩
  decide +kernel

theorem step70153 : Forces 13 101 10 [1,3,0,0,7,0,5,0,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step70154 : Forces 13 101 10 [1,3,9,0,7,0,5,0,0,6,8,2] [] Required := by
  refine priced 10002 [(667,p 0xcaa4a0e44731458a41852082902),(2000,p 0xaa2420e3c63142908),(666,p 0x2a89083863182108)] ?_
  decide +kernel

theorem step70155 : Forces 13 101 10 [1,3,0,9,7,0,5,0,0,6,8,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step70156 : Forces 13 101 10 [1,3,0,0,7,9,5,0,0,6,8,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step70157 : Forces 13 101 10 [1,3,0,0,7,0,5,9,0,6,8,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step201667 : Forces 13 101 12 [1,3,0,0,7,0,5,0,9,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step201668 : Forces 13 101 12 [1,3,11,0,7,0,5,0,9,6,8,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step292217 : Forces 13 101 13 [1,3,0,11,7,0,5,0,9,6,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step292218 : Forces 13 101 13 [1,3,12,11,7,0,5,0,9,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step370919 : Forces 13 101 14 [1,3,0,11,7,12,5,0,9,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step370920 : Forces 13 101 14 [1,3,13,11,7,12,5,0,9,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step370921 : Forces 13 101 14 [1,3,0,11,7,12,5,13,9,6,8,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step292219 : Forces 13 101 13 [1,3,0,11,7,12,5,0,9,6,8,2] [] Required := by
  refine splitGap ?_ step370919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292220 : Forces 13 101 13 [1,3,0,11,7,0,5,12,9,6,8,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step201669 : Forces 13 101 12 [1,3,0,11,7,0,5,0,9,6,8,2] [] Required := by
  refine splitGap ?_ step292217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292218⟩, True.intro⟩, True.intro⟩, step292219⟩, True.intro⟩, step292220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201670 : Forces 13 101 12 [1,3,0,0,7,11,5,0,9,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step201671 : Forces 13 101 12 [1,3,0,0,7,0,5,11,9,6,8,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step127541 : Forces 13 101 11 [1,3,0,0,7,0,5,0,9,6,8,2] [] Required := by
  refine splitGap ?_ step201667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201668⟩, step201669⟩, True.intro⟩, step201670⟩, True.intro⟩, step201671⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70158 : Forces 13 101 10 [1,3,0,0,7,0,5,0,9,6,8,2] [] Required := by
  refine advance 10 12 ?_ step127541
  decide +kernel

theorem step32741 : Forces 13 101 9 [1,3,0,0,7,0,5,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step70153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70154⟩, step70155⟩, True.intro⟩, step70156⟩, True.intro⟩, step70157⟩, step70158⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14558 : Forces 13 101 8 [1,3,0,0,7,0,5,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step32735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32736⟩, step32737⟩, True.intro⟩, step32738⟩, True.intro⟩, step32739⟩, step32740⟩, True.intro⟩, step32741⟩, True.intro⟩
  decide +kernel

theorem step32742 : Forces 13 101 9 [1,3,0,0,0,7,5,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step32743 : Forces 13 101 9 [1,3,8,0,0,7,5,0,0,6,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step70159 : Forces 13 101 10 [1,3,0,8,0,7,5,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step70160 : Forces 13 101 10 [1,3,9,8,0,7,5,0,0,6,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step127542 : Forces 13 101 11 [1,3,0,8,9,7,5,0,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step127543 : Forces 13 101 11 [1,3,10,8,9,7,5,0,0,6,0,2] [] Required := by
  refine collision 1 4 4 7 21 ?_
  decide +kernel

theorem step201672 : Forces 13 101 12 [1,3,0,8,9,7,5,10,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step201673 : Forces 13 101 12 [1,3,11,8,9,7,5,10,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step201674 : Forces 13 101 12 [1,3,0,8,9,7,5,10,11,6,0,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step201675 : Forces 13 101 12 [1,3,0,8,9,7,5,10,0,6,11,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step127544 : Forces 13 101 11 [1,3,0,8,9,7,5,10,0,6,0,2] [] Required := by
  refine splitGap ?_ step201672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201674⟩, True.intro⟩, step201675⟩, True.intro⟩
  decide +kernel

theorem step127545 : Forces 13 101 11 [1,3,0,8,9,7,5,0,10,6,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step127546 : Forces 13 101 11 [1,3,0,8,9,7,5,0,0,6,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step70161 : Forces 13 101 10 [1,3,0,8,9,7,5,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step127542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127544⟩, step127545⟩, True.intro⟩, step127546⟩, True.intro⟩
  decide +kernel

theorem step127547 : Forces 13 101 11 [1,3,0,8,0,7,5,9,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step127548 : Forces 13 101 11 [1,3,10,8,0,7,5,9,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step201676 : Forces 13 101 12 [1,3,0,8,10,7,5,9,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step201677 : Forces 13 101 12 [1,3,11,8,10,7,5,9,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step201678 : Forces 13 101 12 [1,3,0,8,10,7,5,9,11,6,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step201679 : Forces 13 101 12 [1,3,0,8,10,7,5,9,0,6,11,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step127549 : Forces 13 101 11 [1,3,0,8,10,7,5,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step201676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201678⟩, True.intro⟩, step201679⟩, True.intro⟩
  decide +kernel

theorem step127550 : Forces 13 101 11 [1,3,0,8,0,7,5,9,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step127551 : Forces 13 101 11 [1,3,0,8,0,7,5,9,0,6,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step70162 : Forces 13 101 10 [1,3,0,8,0,7,5,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step127547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127548⟩, True.intro⟩, step127549⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127550⟩, True.intro⟩, step127551⟩, True.intro⟩
  decide +kernel

theorem step70163 : Forces 13 101 10 [1,3,0,8,0,7,5,0,9,6,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step127552 : Forces 13 101 11 [1,3,0,8,0,7,5,0,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step127553 : Forces 13 101 11 [1,3,10,8,0,7,5,0,0,6,9,2] [] Required := by
  refine priced 5 [(1,p 0xaa6420e21061e3148),(1,p 0x264210)] ?_
  decide +kernel

theorem step127554 : Forces 13 101 11 [1,3,0,8,10,7,5,0,0,6,9,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step127555 : Forces 13 101 11 [1,3,0,8,0,7,5,10,0,6,9,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step370922 : Forces 13 101 14 [1,3,0,8,0,7,5,0,10,6,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step370923 : Forces 13 101 14 [1,3,13,8,0,7,5,0,10,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step370924 : Forces 13 101 14 [1,3,0,8,13,7,5,0,10,6,9,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step370925 : Forces 13 101 14 [1,3,0,8,0,7,5,13,10,6,9,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step292221 : Forces 13 101 13 [1,3,0,8,0,7,5,0,10,6,9,2] [] Required := by
  refine splitGap ?_ step370922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370923⟩, True.intro⟩, step370924⟩, True.intro⟩, True.intro⟩, step370925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201680 : Forces 13 101 12 [1,3,0,8,0,7,5,0,10,6,9,2] [] Required := by
  refine advance 5 7 ?_ step292221
  decide +kernel

theorem step127556 : Forces 13 101 11 [1,3,0,8,0,7,5,0,10,6,9,2] [] Required := by
  refine advance 10 12 ?_ step201680
  decide +kernel

theorem step70164 : Forces 13 101 10 [1,3,0,8,0,7,5,0,0,6,9,2] [] Required := by
  refine splitGap ?_ step127552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127553⟩, True.intro⟩, step127554⟩, True.intro⟩, True.intro⟩, step127555⟩, step127556⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32744 : Forces 13 101 9 [1,3,0,8,0,7,5,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step70159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70160⟩, True.intro⟩, step70161⟩, True.intro⟩, True.intro⟩, step70162⟩, step70163⟩, True.intro⟩, step70164⟩, True.intro⟩
  decide +kernel

theorem step70165 : Forces 13 101 10 [1,3,0,0,8,7,5,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step70166 : Forces 13 101 10 [1,3,9,0,8,7,5,0,0,6,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step127557 : Forces 13 101 11 [1,3,0,9,8,7,5,0,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step127558 : Forces 13 101 11 [1,3,10,9,8,7,5,0,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a),(1,p 0xc98b5194c941c420c),(1,p 0x64c5a89a6420e)] ?_
  decide +kernel

theorem step127559 : Forces 13 101 11 [1,3,0,9,8,7,5,10,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step201681 : Forces 13 101 12 [1,3,0,9,8,7,5,0,10,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step201682 : Forces 13 101 12 [1,3,11,9,8,7,5,0,10,6,0,2] [] Required := by
  refine collision 2 4 4 7 20 ?_
  decide +kernel

theorem step201683 : Forces 13 101 12 [1,3,0,9,8,7,5,11,10,6,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step201684 : Forces 13 101 12 [1,3,0,9,8,7,5,0,10,6,11,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step127560 : Forces 13 101 11 [1,3,0,9,8,7,5,0,10,6,0,2] [] Required := by
  refine splitGap ?_ step201681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201682⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201683⟩, True.intro⟩, True.intro⟩, step201684⟩, True.intro⟩
  decide +kernel

theorem step127561 : Forces 13 101 11 [1,3,0,9,8,7,5,0,0,6,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step70167 : Forces 13 101 10 [1,3,0,9,8,7,5,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step127557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127558⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127559⟩, step127560⟩, True.intro⟩, step127561⟩, True.intro⟩
  decide +kernel

theorem step70168 : Forces 13 101 10 [1,3,0,0,8,7,5,9,0,6,0,2] [] Required := by
  refine priced 9998 [(333,p 0x3262d464c4a0624e29261492913c718838c2),(1000,p 0x64c5a8a92940d1c318818c2),(500,p 0x64c5a8a92940b1c318818c2),(167,p 0x19316a12948b1c318818c2)] ?_
  decide +kernel

theorem step70169 : Forces 13 101 10 [1,3,0,0,8,7,5,0,9,6,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step70170 : Forces 13 101 10 [1,3,0,0,8,7,5,0,0,6,9,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step32745 : Forces 13 101 9 [1,3,0,0,8,7,5,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step70165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70166⟩, step70167⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70168⟩, step70169⟩, True.intro⟩, step70170⟩, True.intro⟩
  decide +kernel

theorem step70171 : Forces 13 101 10 [1,3,0,0,0,7,5,8,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step70172 : Forces 13 101 10 [1,3,9,0,0,7,5,8,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step127562 : Forces 13 101 11 [1,3,0,9,0,7,5,8,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step127563 : Forces 13 101 11 [1,3,10,9,0,7,5,8,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step201685 : Forces 13 101 12 [1,3,0,9,10,7,5,8,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step201686 : Forces 13 101 12 [1,3,11,9,10,7,5,8,0,6,0,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step201687 : Forces 13 101 12 [1,3,0,9,10,7,5,8,11,6,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step201688 : Forces 13 101 12 [1,3,0,9,10,7,5,8,0,6,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step127564 : Forces 13 101 11 [1,3,0,9,10,7,5,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step201685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201687⟩, True.intro⟩, step201688⟩, True.intro⟩
  decide +kernel

theorem step127565 : Forces 13 101 11 [1,3,0,9,0,7,5,8,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step127566 : Forces 13 101 11 [1,3,0,9,0,7,5,8,0,6,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step70173 : Forces 13 101 10 [1,3,0,9,0,7,5,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step127562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127563⟩, True.intro⟩, step127564⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127565⟩, True.intro⟩, step127566⟩, True.intro⟩
  decide +kernel

theorem step70174 : Forces 13 101 10 [1,3,0,0,9,7,5,8,0,6,0,2] [] Required := by
  refine priced 9998 [(333,p 0x3262d464c4a0624e29261492913c718838c2),(1000,p 0x64c5a8a92940d1c318818c2),(500,p 0x64c5a8a92940b1c318818c2),(167,p 0x19316a12948b1c318818c2)] ?_
  decide +kernel

theorem step70175 : Forces 13 101 10 [1,3,0,0,0,7,5,8,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step127567 : Forces 13 101 11 [1,3,0,0,0,7,5,8,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step127568 : Forces 13 101 11 [1,3,10,0,0,7,5,8,0,6,9,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step415084 : Forces 13 101 15 [1,3,0,10,0,7,5,8,0,6,9,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step415085 : Forces 13 101 15 [1,3,14,10,0,7,5,8,0,6,9,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step446034 : Forces 13 101 17 [1,3,0,10,14,7,5,8,0,6,9,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446035 : Forces 13 101 17 [1,3,16,10,14,7,5,8,0,6,9,2] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step446036 : Forces 13 101 17 [1,3,0,10,14,7,5,8,16,6,9,2] [] Required := by
  refine collision 3 6 8 11 31 ?_
  decide +kernel

theorem step436792 : Forces 13 101 16 [1,3,0,10,14,7,5,8,0,6,9,2] [] Required := by
  refine splitGap ?_ step446034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415086 : Forces 13 101 15 [1,3,0,10,14,7,5,8,0,6,9,2] [] Required := by
  refine advance 9 11 ?_ step436792
  decide +kernel

theorem step415087 : Forces 13 101 15 [1,3,0,10,0,7,5,8,14,6,9,2] [] Required := by
  refine collision 5 8 8 10 20 ?_
  decide +kernel

theorem step370926 : Forces 13 101 14 [1,3,0,10,0,7,5,8,0,6,9,2] [] Required := by
  refine splitGap ?_ step415084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415085⟩, True.intro⟩, step415086⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292222 : Forces 13 101 13 [1,3,0,10,0,7,5,8,0,6,9,2] [] Required := by
  refine advance 6 8 ?_ step370926
  decide +kernel

theorem step201689 : Forces 13 101 12 [1,3,0,10,0,7,5,8,0,6,9,2] [] Required := by
  refine advance 5 7 ?_ step292222
  decide +kernel

theorem step127569 : Forces 13 101 11 [1,3,0,10,0,7,5,8,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step201689
  decide +kernel

theorem step127570 : Forces 13 101 11 [1,3,0,0,10,7,5,8,0,6,9,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step127571 : Forces 13 101 11 [1,3,0,0,0,7,5,8,10,6,9,2] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step70176 : Forces 13 101 10 [1,3,0,0,0,7,5,8,0,6,9,2] [] Required := by
  refine splitGap ?_ step127567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127568⟩, step127569⟩, step127570⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127571⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32746 : Forces 13 101 9 [1,3,0,0,0,7,5,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step70171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70172⟩, step70173⟩, step70174⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70175⟩, True.intro⟩, step70176⟩, True.intro⟩
  decide +kernel

theorem step70177 : Forces 13 101 10 [1,3,0,0,0,7,5,0,8,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step70178 : Forces 13 101 10 [1,3,9,0,0,7,5,0,8,6,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step70179 : Forces 13 101 10 [1,3,0,9,0,7,5,0,8,6,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step127572 : Forces 13 101 11 [1,3,0,0,9,7,5,0,8,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step127573 : Forces 13 101 11 [1,3,10,0,9,7,5,0,8,6,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step201690 : Forces 13 101 12 [1,3,0,10,9,7,5,0,8,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step201691 : Forces 13 101 12 [1,3,11,10,9,7,5,0,8,6,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step201692 : Forces 13 101 12 [1,3,0,10,9,7,5,11,8,6,0,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step201693 : Forces 13 101 12 [1,3,0,10,9,7,5,0,8,6,11,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step127574 : Forces 13 101 11 [1,3,0,10,9,7,5,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step201690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201692⟩, True.intro⟩, True.intro⟩, step201693⟩, True.intro⟩
  decide +kernel

theorem step127575 : Forces 13 101 11 [1,3,0,0,9,7,5,10,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step127576 : Forces 13 101 11 [1,3,0,0,9,7,5,0,8,6,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step70180 : Forces 13 101 10 [1,3,0,0,9,7,5,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step127572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127573⟩, step127574⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127575⟩, True.intro⟩, True.intro⟩, step127576⟩, True.intro⟩
  decide +kernel

theorem step70181 : Forces 13 101 10 [1,3,0,0,0,7,5,9,8,6,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step127577 : Forces 13 101 11 [1,3,0,0,0,7,5,0,8,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step127578 : Forces 13 101 11 [1,3,10,0,0,7,5,0,8,6,9,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step370927 : Forces 13 101 14 [1,3,0,10,0,7,5,0,8,6,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step370928 : Forces 13 101 14 [1,3,13,10,0,7,5,0,8,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step370929 : Forces 13 101 14 [1,3,0,10,13,7,5,0,8,6,9,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step370930 : Forces 13 101 14 [1,3,0,10,0,7,5,13,8,6,9,2] [] Required := by
  refine collision 5 8 8 12 25 ?_
  decide +kernel

theorem step292223 : Forces 13 101 13 [1,3,0,10,0,7,5,0,8,6,9,2] [] Required := by
  refine splitGap ?_ step370927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370928⟩, True.intro⟩, step370929⟩, True.intro⟩, True.intro⟩, step370930⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201694 : Forces 13 101 12 [1,3,0,10,0,7,5,0,8,6,9,2] [] Required := by
  refine advance 5 7 ?_ step292223
  decide +kernel

theorem step127579 : Forces 13 101 11 [1,3,0,10,0,7,5,0,8,6,9,2] [] Required := by
  refine advance 10 12 ?_ step201694
  decide +kernel

theorem step127580 : Forces 13 101 11 [1,3,0,0,10,7,5,0,8,6,9,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step127581 : Forces 13 101 11 [1,3,0,0,0,7,5,10,8,6,9,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step70182 : Forces 13 101 10 [1,3,0,0,0,7,5,0,8,6,9,2] [] Required := by
  refine splitGap ?_ step127577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127578⟩, step127579⟩, step127580⟩, True.intro⟩, True.intro⟩, step127581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32747 : Forces 13 101 9 [1,3,0,0,0,7,5,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step70177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70178⟩, step70179⟩, step70180⟩, True.intro⟩, True.intro⟩, step70181⟩, True.intro⟩, True.intro⟩, step70182⟩, True.intro⟩
  decide +kernel

theorem step70183 : Forces 13 101 10 [1,3,0,0,0,7,5,0,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step70184 : Forces 13 101 10 [1,3,9,0,0,7,5,0,0,6,8,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step201695 : Forces 13 101 12 [1,3,0,9,0,7,5,0,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step201696 : Forces 13 101 12 [1,3,11,9,0,7,5,0,0,6,8,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step370931 : Forces 13 101 14 [1,3,0,9,11,7,5,0,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step370932 : Forces 13 101 14 [1,3,13,9,11,7,5,0,0,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step370933 : Forces 13 101 14 [1,3,0,9,11,7,5,13,0,6,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step370934 : Forces 13 101 14 [1,3,0,9,11,7,5,0,13,6,8,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step292224 : Forces 13 101 13 [1,3,0,9,11,7,5,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step370931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370933⟩, step370934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201697 : Forces 13 101 12 [1,3,0,9,11,7,5,0,0,6,8,2] [] Required := by
  refine advance 5 7 ?_ step292224
  decide +kernel

theorem step201698 : Forces 13 101 12 [1,3,0,9,0,7,5,11,0,6,8,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step370935 : Forces 13 101 14 [1,3,0,9,0,7,5,0,11,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step370936 : Forces 13 101 14 [1,3,13,9,0,7,5,0,11,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step370937 : Forces 13 101 14 [1,3,0,9,13,7,5,0,11,6,8,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step370938 : Forces 13 101 14 [1,3,0,9,0,7,5,13,11,6,8,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step292225 : Forces 13 101 13 [1,3,0,9,0,7,5,0,11,6,8,2] [] Required := by
  refine splitGap ?_ step370935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370936⟩, True.intro⟩, step370937⟩, True.intro⟩, True.intro⟩, step370938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201699 : Forces 13 101 12 [1,3,0,9,0,7,5,0,11,6,8,2] [] Required := by
  refine advance 5 7 ?_ step292225
  decide +kernel

theorem step127582 : Forces 13 101 11 [1,3,0,9,0,7,5,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step201695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201696⟩, True.intro⟩, step201697⟩, True.intro⟩, True.intro⟩, step201698⟩, step201699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70185 : Forces 13 101 10 [1,3,0,9,0,7,5,0,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step127582
  decide +kernel

theorem step70186 : Forces 13 101 10 [1,3,0,0,9,7,5,0,0,6,8,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step70187 : Forces 13 101 10 [1,3,0,0,0,7,5,9,0,6,8,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step201700 : Forces 13 101 12 [1,3,0,0,0,7,5,0,9,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step201701 : Forces 13 101 12 [1,3,11,0,0,7,5,0,9,6,8,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step370939 : Forces 13 101 14 [1,3,0,11,0,7,5,0,9,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step370940 : Forces 13 101 14 [1,3,13,11,0,7,5,0,9,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step370941 : Forces 13 101 14 [1,3,0,11,13,7,5,0,9,6,8,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step370942 : Forces 13 101 14 [1,3,0,11,0,7,5,13,9,6,8,2] [] Required := by
  refine collision 5 8 8 12 25 ?_
  decide +kernel

theorem step292226 : Forces 13 101 13 [1,3,0,11,0,7,5,0,9,6,8,2] [] Required := by
  refine splitGap ?_ step370939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370940⟩, True.intro⟩, step370941⟩, True.intro⟩, True.intro⟩, step370942⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201702 : Forces 13 101 12 [1,3,0,11,0,7,5,0,9,6,8,2] [] Required := by
  refine advance 5 7 ?_ step292226
  decide +kernel

theorem step201703 : Forces 13 101 12 [1,3,0,0,11,7,5,0,9,6,8,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step201704 : Forces 13 101 12 [1,3,0,0,0,7,5,11,9,6,8,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step127583 : Forces 13 101 11 [1,3,0,0,0,7,5,0,9,6,8,2] [] Required := by
  refine splitGap ?_ step201700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201701⟩, step201702⟩, step201703⟩, True.intro⟩, True.intro⟩, step201704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70188 : Forces 13 101 10 [1,3,0,0,0,7,5,0,9,6,8,2] [] Required := by
  refine advance 10 12 ?_ step127583
  decide +kernel

theorem step32748 : Forces 13 101 9 [1,3,0,0,0,7,5,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step70183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70184⟩, step70185⟩, step70186⟩, True.intro⟩, True.intro⟩, step70187⟩, step70188⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14559 : Forces 13 101 8 [1,3,0,0,0,7,5,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step32742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32743⟩, step32744⟩, step32745⟩, True.intro⟩, True.intro⟩, step32746⟩, step32747⟩, True.intro⟩, step32748⟩, True.intro⟩
  decide +kernel

end Pure13L101
