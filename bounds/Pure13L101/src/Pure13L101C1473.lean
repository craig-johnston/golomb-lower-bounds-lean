import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40719 : Forces 13 101 9 [1,4,0,6,0,0,7,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step40720 : Forces 13 101 9 [1,4,8,6,0,0,7,0,0,3,0,2] [] Required := by
  refine priced 10000 [(405,p 0x64c5a8caa520e4cf1ca40c51852882942),(121,p 0x64c5a8caa520e44f18a40a51852882942),(304,p 0xc98b51954941c89e3148),(40,p 0xc98b51954941c89a2948),(81,p 0xc98b5194c941c89a2948),(223,p 0xc98b5154c841c89a2948),(122,p 0xc98b5154c841c79a2948),(607,p 0xc98b5134c841c79a2948),(121,p 0xc98b5134c841c7962948)] ?_
  decide +kernel

theorem step84536 : Forces 13 101 10 [1,4,0,6,8,0,7,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step84537 : Forces 13 101 10 [1,4,9,6,8,0,7,0,0,3,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step145573 : Forces 13 101 11 [1,4,0,6,8,9,7,0,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step145574 : Forces 13 101 11 [1,4,10,6,8,9,7,0,0,3,0,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step145575 : Forces 13 101 11 [1,4,0,6,8,9,7,10,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step145576 : Forces 13 101 11 [1,4,0,6,8,9,7,0,10,3,0,2] [] Required := by
  refine priced 7 [(1,p 0x64c5a862d254a41c420c2c418820c2)] ?_
  decide +kernel

theorem step224487 : Forces 13 101 12 [1,4,0,6,8,9,7,0,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step224488 : Forces 13 101 12 [1,4,11,6,8,9,7,0,0,3,10,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step450960 : Forces 13 101 20 [1,4,0,6,8,9,7,11,0,3,10,2] [19] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450961 : Forces 13 101 20 [1,4,19,6,8,9,7,11,0,3,10,2] [] Required := by
  refine collision 0 3 4 7 24 ?_
  decide +kernel

theorem step450962 : Forces 13 101 20 [1,4,0,6,8,9,7,11,19,3,10,2] [] Required := by
  refine collision 3 7 7 9 30 ?_
  decide +kernel

theorem step450774 : Forces 13 101 19 [1,4,0,6,8,9,7,11,0,3,10,2] [] Required := by
  refine splitGap ?_ step450960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step450184 : Forces 13 101 18 [1,4,0,6,8,9,7,11,0,3,10,2] [] Required := by
  refine advance 6 8 ?_ step450774
  decide +kernel

theorem step448030 : Forces 13 101 17 [1,4,0,6,8,9,7,11,0,3,10,2] [] Required := by
  refine advance 4 6 ?_ step450184
  decide +kernel

theorem step440870 : Forces 13 101 16 [1,4,0,6,8,9,7,11,0,3,10,2] [] Required := by
  refine advance 5 7 ?_ step448030
  decide +kernel

theorem step423664 : Forces 13 101 15 [1,4,0,6,8,9,7,11,0,3,10,2] [] Required := by
  refine advance 9 12 ?_ step440870
  decide +kernel

theorem step386946 : Forces 13 101 14 [1,4,0,6,8,9,7,11,0,3,10,2] [] Required := by
  refine advance 3 5 ?_ step423664
  decide +kernel

theorem step317970 : Forces 13 101 13 [1,4,0,6,8,9,7,11,0,3,10,2] [] Required := by
  refine advance 9 11 ?_ step386946
  decide +kernel

theorem step224489 : Forces 13 101 12 [1,4,0,6,8,9,7,11,0,3,10,2] [] Required := by
  refine advance 10 12 ?_ step317970
  decide +kernel

theorem step224490 : Forces 13 101 12 [1,4,0,6,8,9,7,0,11,3,10,2] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step145577 : Forces 13 101 11 [1,4,0,6,8,9,7,0,0,3,10,2] [] Required := by
  refine splitGap ?_ step224487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224489⟩, step224490⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84538 : Forces 13 101 10 [1,4,0,6,8,9,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step145573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145575⟩, step145576⟩, True.intro⟩, step145577⟩, True.intro⟩
  decide +kernel

theorem step145578 : Forces 13 101 11 [1,4,0,6,8,0,7,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step145579 : Forces 13 101 11 [1,4,10,6,8,0,7,9,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step224491 : Forces 13 101 12 [1,4,0,6,8,10,7,9,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224492 : Forces 13 101 12 [1,4,11,6,8,10,7,9,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step224493 : Forces 13 101 12 [1,4,0,6,8,10,7,9,11,3,0,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step224494 : Forces 13 101 12 [1,4,0,6,8,10,7,9,0,3,11,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step145580 : Forces 13 101 11 [1,4,0,6,8,10,7,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step224491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224492⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224493⟩, True.intro⟩, step224494⟩, True.intro⟩
  decide +kernel

theorem step145581 : Forces 13 101 11 [1,4,0,6,8,0,7,9,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step224495 : Forces 13 101 12 [1,4,0,6,8,0,7,9,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step224496 : Forces 13 101 12 [1,4,11,6,8,0,7,9,0,3,10,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step450185 : Forces 13 101 18 [1,4,0,6,8,11,7,9,0,3,10,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450186 : Forces 13 101 18 [1,4,17,6,8,11,7,9,0,3,10,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step450187 : Forces 13 101 18 [1,4,0,6,8,11,7,9,17,3,10,2] [] Required := by
  refine collision 3 7 8 12 32 ?_
  decide +kernel

theorem step448031 : Forces 13 101 17 [1,4,0,6,8,11,7,9,0,3,10,2] [] Required := by
  refine splitGap ?_ step450185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440871 : Forces 13 101 16 [1,4,0,6,8,11,7,9,0,3,10,2] [] Required := by
  refine advance 6 8 ?_ step448031
  decide +kernel

theorem step423665 : Forces 13 101 15 [1,4,0,6,8,11,7,9,0,3,10,2] [] Required := by
  refine advance 9 12 ?_ step440871
  decide +kernel

theorem step386947 : Forces 13 101 14 [1,4,0,6,8,11,7,9,0,3,10,2] [] Required := by
  refine advance 3 5 ?_ step423665
  decide +kernel

theorem step317971 : Forces 13 101 13 [1,4,0,6,8,11,7,9,0,3,10,2] [] Required := by
  refine advance 9 11 ?_ step386947
  decide +kernel

theorem step224497 : Forces 13 101 12 [1,4,0,6,8,11,7,9,0,3,10,2] [] Required := by
  refine advance 10 12 ?_ step317971
  decide +kernel

theorem step224498 : Forces 13 101 12 [1,4,0,6,8,0,7,9,11,3,10,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step145582 : Forces 13 101 11 [1,4,0,6,8,0,7,9,0,3,10,2] [] Required := by
  refine splitGap ?_ step224495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224496⟩, True.intro⟩, True.intro⟩, step224497⟩, True.intro⟩, True.intro⟩, step224498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84539 : Forces 13 101 10 [1,4,0,6,8,0,7,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step145578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145579⟩, True.intro⟩, True.intro⟩, step145580⟩, True.intro⟩, True.intro⟩, step145581⟩, True.intro⟩, step145582⟩, True.intro⟩
  decide +kernel

theorem step84540 : Forces 13 101 10 [1,4,0,6,8,0,7,0,9,3,0,2] [] Required := by
  refine priced 10002 [(227,p 0x3262d431692a520e44731439882c518828c2),(1137,p 0x3262d431692a520e44731439882c418820c2),(454,p 0xc98b508420318c)] ?_
  decide +kernel

theorem step84541 : Forces 13 101 10 [1,4,0,6,8,0,7,0,0,3,9,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step40721 : Forces 13 101 9 [1,4,0,6,8,0,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step84536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84537⟩, True.intro⟩, True.intro⟩, step84538⟩, True.intro⟩, step84539⟩, step84540⟩, True.intro⟩, step84541⟩, True.intro⟩
  decide +kernel

theorem step84542 : Forces 13 101 10 [1,4,0,6,0,8,7,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step84543 : Forces 13 101 10 [1,4,9,6,0,8,7,0,0,3,0,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step84544 : Forces 13 101 10 [1,4,0,6,9,8,7,0,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step145583 : Forces 13 101 11 [1,4,0,6,0,8,7,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step145584 : Forces 13 101 11 [1,4,10,6,0,8,7,9,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step145585 : Forces 13 101 11 [1,4,0,6,10,8,7,9,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step145586 : Forces 13 101 11 [1,4,0,6,0,8,7,9,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step145587 : Forces 13 101 11 [1,4,0,6,0,8,7,9,0,3,10,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step84545 : Forces 13 101 10 [1,4,0,6,0,8,7,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step145583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145584⟩, True.intro⟩, step145585⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145586⟩, True.intro⟩, step145587⟩, True.intro⟩
  decide +kernel

theorem step84546 : Forces 13 101 10 [1,4,0,6,0,8,7,0,9,3,0,2] [] Required := by
  refine priced 10002 [(1250,p 0x3262d431692a520e21061e394824418820c2),(417,p 0x19316a18b49321071e394824418820c2)] ?_
  decide +kernel

theorem step145588 : Forces 13 101 11 [1,4,0,6,0,8,7,0,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step145589 : Forces 13 101 11 [1,4,10,6,0,8,7,0,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step386948 : Forces 13 101 14 [1,4,0,6,10,8,7,0,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step386949 : Forces 13 101 14 [1,4,13,6,10,8,7,0,0,3,9,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step450188 : Forces 13 101 18 [1,4,0,6,10,8,7,13,0,3,9,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450189 : Forces 13 101 18 [1,4,17,6,10,8,7,13,0,3,9,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step450190 : Forces 13 101 18 [1,4,0,6,10,8,7,13,17,3,9,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step448032 : Forces 13 101 17 [1,4,0,6,10,8,7,13,0,3,9,2] [] Required := by
  refine splitGap ?_ step450188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440872 : Forces 13 101 16 [1,4,0,6,10,8,7,13,0,3,9,2] [] Required := by
  refine advance 3 5 ?_ step448032
  decide +kernel

theorem step423666 : Forces 13 101 15 [1,4,0,6,10,8,7,13,0,3,9,2] [] Required := by
  refine advance 5 7 ?_ step440872
  decide +kernel

theorem step386950 : Forces 13 101 14 [1,4,0,6,10,8,7,13,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423666
  decide +kernel

theorem step386951 : Forces 13 101 14 [1,4,0,6,10,8,7,0,13,3,9,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step317972 : Forces 13 101 13 [1,4,0,6,10,8,7,0,0,3,9,2] [] Required := by
  refine splitGap ?_ step386948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386950⟩, step386951⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224499 : Forces 13 101 12 [1,4,0,6,10,8,7,0,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step317972
  decide +kernel

theorem step145590 : Forces 13 101 11 [1,4,0,6,10,8,7,0,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224499
  decide +kernel

theorem step386952 : Forces 13 101 14 [1,4,0,6,0,8,7,10,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step386953 : Forces 13 101 14 [1,4,13,6,0,8,7,10,0,3,9,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step448033 : Forces 13 101 17 [1,4,0,6,13,8,7,10,0,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448034 : Forces 13 101 17 [1,4,16,6,13,8,7,10,0,3,9,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step448035 : Forces 13 101 17 [1,4,0,6,13,8,7,10,16,3,9,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step440873 : Forces 13 101 16 [1,4,0,6,13,8,7,10,0,3,9,2] [] Required := by
  refine splitGap ?_ step448033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448034⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448035⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423667 : Forces 13 101 15 [1,4,0,6,13,8,7,10,0,3,9,2] [] Required := by
  refine advance 5 7 ?_ step440873
  decide +kernel

theorem step386954 : Forces 13 101 14 [1,4,0,6,13,8,7,10,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423667
  decide +kernel

theorem step386955 : Forces 13 101 14 [1,4,0,6,0,8,7,10,13,3,9,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step317973 : Forces 13 101 13 [1,4,0,6,0,8,7,10,0,3,9,2] [] Required := by
  refine splitGap ?_ step386952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386953⟩, True.intro⟩, step386954⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386955⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224500 : Forces 13 101 12 [1,4,0,6,0,8,7,10,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step317973
  decide +kernel

theorem step145591 : Forces 13 101 11 [1,4,0,6,0,8,7,10,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224500
  decide +kernel

theorem step145592 : Forces 13 101 11 [1,4,0,6,0,8,7,0,10,3,9,2] [] Required := by
  refine priced 10002 [(1250,p 0x2a520e21061e314824418820c2),(417,p 0x1321071e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step84547 : Forces 13 101 10 [1,4,0,6,0,8,7,0,0,3,9,2] [] Required := by
  refine splitGap ?_ step145588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145589⟩, True.intro⟩, step145590⟩, True.intro⟩, True.intro⟩, step145591⟩, step145592⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40722 : Forces 13 101 9 [1,4,0,6,0,8,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step84542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84543⟩, True.intro⟩, step84544⟩, True.intro⟩, True.intro⟩, step84545⟩, step84546⟩, True.intro⟩, step84547⟩, True.intro⟩
  decide +kernel

theorem step84548 : Forces 13 101 10 [1,4,0,6,0,0,7,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step84549 : Forces 13 101 10 [1,4,9,6,0,0,7,8,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step84550 : Forces 13 101 10 [1,4,0,6,9,0,7,8,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step145593 : Forces 13 101 11 [1,4,0,6,0,9,7,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step145594 : Forces 13 101 11 [1,4,10,6,0,9,7,8,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step145595 : Forces 13 101 11 [1,4,0,6,10,9,7,8,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step145596 : Forces 13 101 11 [1,4,0,6,0,9,7,8,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step145597 : Forces 13 101 11 [1,4,0,6,0,9,7,8,0,3,10,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step84551 : Forces 13 101 10 [1,4,0,6,0,9,7,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step145593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145594⟩, True.intro⟩, step145595⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145596⟩, True.intro⟩, step145597⟩, True.intro⟩
  decide +kernel

theorem step84552 : Forces 13 101 10 [1,4,0,6,0,0,7,8,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step145598 : Forces 13 101 11 [1,4,0,6,0,0,7,8,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step145599 : Forces 13 101 11 [1,4,10,6,0,0,7,8,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step386956 : Forces 13 101 14 [1,4,0,6,10,0,7,8,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step386957 : Forces 13 101 14 [1,4,13,6,10,0,7,8,0,3,9,2] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step450191 : Forces 13 101 18 [1,4,0,6,10,13,7,8,0,3,9,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450192 : Forces 13 101 18 [1,4,17,6,10,13,7,8,0,3,9,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step450193 : Forces 13 101 18 [1,4,0,6,10,13,7,8,17,3,9,2] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step448036 : Forces 13 101 17 [1,4,0,6,10,13,7,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step450191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450193⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440874 : Forces 13 101 16 [1,4,0,6,10,13,7,8,0,3,9,2] [] Required := by
  refine advance 3 5 ?_ step448036
  decide +kernel

theorem step423668 : Forces 13 101 15 [1,4,0,6,10,13,7,8,0,3,9,2] [] Required := by
  refine advance 6 8 ?_ step440874
  decide +kernel

theorem step386958 : Forces 13 101 14 [1,4,0,6,10,13,7,8,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423668
  decide +kernel

theorem step386959 : Forces 13 101 14 [1,4,0,6,10,0,7,8,13,3,9,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step317974 : Forces 13 101 13 [1,4,0,6,10,0,7,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step386956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386957⟩, True.intro⟩, True.intro⟩, step386958⟩, True.intro⟩, True.intro⟩, step386959⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224501 : Forces 13 101 12 [1,4,0,6,10,0,7,8,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step317974
  decide +kernel

theorem step145600 : Forces 13 101 11 [1,4,0,6,10,0,7,8,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224501
  decide +kernel

theorem step386960 : Forces 13 101 14 [1,4,0,6,0,10,7,8,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step386961 : Forces 13 101 14 [1,4,13,6,0,10,7,8,0,3,9,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step448037 : Forces 13 101 17 [1,4,0,6,13,10,7,8,0,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450775 : Forces 13 101 19 [1,4,16,6,13,10,7,8,0,3,9,2] [18] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450776 : Forces 13 101 19 [1,4,16,6,13,10,7,8,18,3,9,2] [] Required := by
  refine collision 4 7 8 11 30 ?_
  decide +kernel

theorem step450194 : Forces 13 101 18 [1,4,16,6,13,10,7,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step450775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450776⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448038 : Forces 13 101 17 [1,4,16,6,13,10,7,8,0,3,9,2] [] Required := by
  refine advance 5 7 ?_ step450194
  decide +kernel

theorem step448039 : Forces 13 101 17 [1,4,0,6,13,10,7,8,16,3,9,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step440875 : Forces 13 101 16 [1,4,0,6,13,10,7,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step448037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423669 : Forces 13 101 15 [1,4,0,6,13,10,7,8,0,3,9,2] [] Required := by
  refine advance 6 8 ?_ step440875
  decide +kernel

theorem step386962 : Forces 13 101 14 [1,4,0,6,13,10,7,8,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423669
  decide +kernel

theorem step386963 : Forces 13 101 14 [1,4,0,6,0,10,7,8,13,3,9,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step317975 : Forces 13 101 13 [1,4,0,6,0,10,7,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step386960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386961⟩, True.intro⟩, step386962⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386963⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224502 : Forces 13 101 12 [1,4,0,6,0,10,7,8,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step317975
  decide +kernel

theorem step145601 : Forces 13 101 11 [1,4,0,6,0,10,7,8,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224502
  decide +kernel

theorem step145602 : Forces 13 101 11 [1,4,0,6,0,0,7,8,10,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step84553 : Forces 13 101 10 [1,4,0,6,0,0,7,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step145598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145599⟩, True.intro⟩, step145600⟩, step145601⟩, True.intro⟩, True.intro⟩, step145602⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40723 : Forces 13 101 9 [1,4,0,6,0,0,7,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step84548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84549⟩, True.intro⟩, step84550⟩, step84551⟩, True.intro⟩, True.intro⟩, step84552⟩, True.intro⟩, step84553⟩, True.intro⟩
  decide +kernel

theorem step40724 : Forces 13 101 9 [1,4,0,6,0,0,7,0,8,3,0,2] [] Required := by
  refine priced 7 [(1,p 0x64c5a862d254a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step84554 : Forces 13 101 10 [1,4,0,6,0,0,7,0,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step84555 : Forces 13 101 10 [1,4,9,6,0,0,7,0,0,3,8,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step317976 : Forces 13 101 13 [1,4,0,6,9,0,7,0,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step317977 : Forces 13 101 13 [1,4,12,6,9,0,7,0,0,3,8,2] [] Required := by
  refine priced 9 [(1,p 0xca64a0e4473143188),(1,p 0x1544841c398c),(1,p 0x1344841c318c)] ?_
  decide +kernel

theorem step423670 : Forces 13 101 15 [1,4,0,6,9,12,7,0,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step423671 : Forces 13 101 15 [1,4,14,6,9,12,7,0,0,3,8,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step423672 : Forces 13 101 15 [1,4,0,6,9,12,7,14,0,3,8,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step423673 : Forces 13 101 15 [1,4,0,6,9,12,7,0,14,3,8,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step386964 : Forces 13 101 14 [1,4,0,6,9,12,7,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step423670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423671⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423672⟩, step423673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317978 : Forces 13 101 13 [1,4,0,6,9,12,7,0,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step386964
  decide +kernel

theorem step423674 : Forces 13 101 15 [1,4,0,6,9,0,7,12,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step423675 : Forces 13 101 15 [1,4,14,6,9,0,7,12,0,3,8,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step448040 : Forces 13 101 17 [1,4,0,6,9,14,7,12,0,3,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448041 : Forces 13 101 17 [1,4,16,6,9,14,7,12,0,3,8,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step448042 : Forces 13 101 17 [1,4,0,6,9,14,7,12,16,3,8,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step440876 : Forces 13 101 16 [1,4,0,6,9,14,7,12,0,3,8,2] [] Required := by
  refine splitGap ?_ step448040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423676 : Forces 13 101 15 [1,4,0,6,9,14,7,12,0,3,8,2] [] Required := by
  refine advance 3 5 ?_ step440876
  decide +kernel

theorem step423677 : Forces 13 101 15 [1,4,0,6,9,0,7,12,14,3,8,2] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step386965 : Forces 13 101 14 [1,4,0,6,9,0,7,12,0,3,8,2] [] Required := by
  refine splitGap ?_ step423674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423675⟩, True.intro⟩, True.intro⟩, step423676⟩, True.intro⟩, True.intro⟩, step423677⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317979 : Forces 13 101 13 [1,4,0,6,9,0,7,12,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step386965
  decide +kernel

theorem step317980 : Forces 13 101 13 [1,4,0,6,9,0,7,0,12,3,8,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step224503 : Forces 13 101 12 [1,4,0,6,9,0,7,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step317976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317977⟩, True.intro⟩, True.intro⟩, step317978⟩, True.intro⟩, step317979⟩, step317980⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145603 : Forces 13 101 11 [1,4,0,6,9,0,7,0,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step224503
  decide +kernel

theorem step84556 : Forces 13 101 10 [1,4,0,6,9,0,7,0,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step145603
  decide +kernel

theorem step317981 : Forces 13 101 13 [1,4,0,6,0,9,7,0,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step317982 : Forces 13 101 13 [1,4,12,6,0,9,7,0,0,3,8,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step423678 : Forces 13 101 15 [1,4,0,6,12,9,7,0,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step423679 : Forces 13 101 15 [1,4,14,6,12,9,7,0,0,3,8,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step423680 : Forces 13 101 15 [1,4,0,6,12,9,7,14,0,3,8,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step423681 : Forces 13 101 15 [1,4,0,6,12,9,7,0,14,3,8,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step386966 : Forces 13 101 14 [1,4,0,6,12,9,7,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step423678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423680⟩, step423681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317983 : Forces 13 101 13 [1,4,0,6,12,9,7,0,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step386966
  decide +kernel

theorem step423682 : Forces 13 101 15 [1,4,0,6,0,9,7,12,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step423683 : Forces 13 101 15 [1,4,14,6,0,9,7,12,0,3,8,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step440877 : Forces 13 101 16 [1,4,0,6,14,9,7,12,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440878 : Forces 13 101 16 [1,4,15,6,14,9,7,12,0,3,8,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step440879 : Forces 13 101 16 [1,4,0,6,14,9,7,12,15,3,8,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step423684 : Forces 13 101 15 [1,4,0,6,14,9,7,12,0,3,8,2] [] Required := by
  refine splitGap ?_ step440877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440878⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440879⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440880 : Forces 13 101 16 [1,4,0,6,0,9,7,12,14,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step440881 : Forces 13 101 16 [1,4,15,6,0,9,7,12,14,3,8,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step440882 : Forces 13 101 16 [1,4,0,6,15,9,7,12,14,3,8,2] [] Required := by
  refine collision 3 7 7 11 37 ?_
  decide +kernel

theorem step423685 : Forces 13 101 15 [1,4,0,6,0,9,7,12,14,3,8,2] [] Required := by
  refine splitGap ?_ step440880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440881⟩, True.intro⟩, step440882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386967 : Forces 13 101 14 [1,4,0,6,0,9,7,12,0,3,8,2] [] Required := by
  refine splitGap ?_ step423682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423683⟩, True.intro⟩, step423684⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317984 : Forces 13 101 13 [1,4,0,6,0,9,7,12,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step386967
  decide +kernel

theorem step317985 : Forces 13 101 13 [1,4,0,6,0,9,7,0,12,3,8,2] [] Required := by
  refine priced 1 [(1,p 0x10840529418c6)] ?_
  decide +kernel

theorem step224504 : Forces 13 101 12 [1,4,0,6,0,9,7,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step317981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317982⟩, True.intro⟩, step317983⟩, True.intro⟩, True.intro⟩, step317984⟩, step317985⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145604 : Forces 13 101 11 [1,4,0,6,0,9,7,0,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step224504
  decide +kernel

theorem step84557 : Forces 13 101 10 [1,4,0,6,0,9,7,0,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step145604
  decide +kernel

theorem step317986 : Forces 13 101 13 [1,4,0,6,0,0,7,9,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step317987 : Forces 13 101 13 [1,4,12,6,0,0,7,9,0,3,8,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step423686 : Forces 13 101 15 [1,4,0,6,12,0,7,9,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step423687 : Forces 13 101 15 [1,4,14,6,12,0,7,9,0,3,8,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step440883 : Forces 13 101 16 [1,4,0,6,12,14,7,9,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440884 : Forces 13 101 16 [1,4,15,6,12,14,7,9,0,3,8,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step440885 : Forces 13 101 16 [1,4,0,6,12,14,7,9,15,3,8,2] [] Required := by
  refine collision 4 6 8 11 26 ?_
  decide +kernel

theorem step423688 : Forces 13 101 15 [1,4,0,6,12,14,7,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step440883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440885⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423689 : Forces 13 101 15 [1,4,0,6,12,0,7,9,14,3,8,2] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step386968 : Forces 13 101 14 [1,4,0,6,12,0,7,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step423686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423687⟩, True.intro⟩, True.intro⟩, step423688⟩, True.intro⟩, True.intro⟩, step423689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317988 : Forces 13 101 13 [1,4,0,6,12,0,7,9,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step386968
  decide +kernel

theorem step423690 : Forces 13 101 15 [1,4,0,6,0,12,7,9,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step423691 : Forces 13 101 15 [1,4,14,6,0,12,7,9,0,3,8,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step440886 : Forces 13 101 16 [1,4,0,6,14,12,7,9,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440887 : Forces 13 101 16 [1,4,15,6,14,12,7,9,0,3,8,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step440888 : Forces 13 101 16 [1,4,0,6,14,12,7,9,15,3,8,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step423692 : Forces 13 101 15 [1,4,0,6,14,12,7,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step440886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423693 : Forces 13 101 15 [1,4,0,6,0,12,7,9,14,3,8,2] [] Required := by
  refine priced 6 [(1,p 0x1a314824418820c2)] ?_
  decide +kernel

theorem step386969 : Forces 13 101 14 [1,4,0,6,0,12,7,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step423690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423691⟩, True.intro⟩, step423692⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423693⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317989 : Forces 13 101 13 [1,4,0,6,0,12,7,9,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step386969
  decide +kernel

theorem step317990 : Forces 13 101 13 [1,4,0,6,0,0,7,9,12,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step224505 : Forces 13 101 12 [1,4,0,6,0,0,7,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step317986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317987⟩, True.intro⟩, step317988⟩, step317989⟩, True.intro⟩, True.intro⟩, step317990⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145605 : Forces 13 101 11 [1,4,0,6,0,0,7,9,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step224505
  decide +kernel

theorem step84558 : Forces 13 101 10 [1,4,0,6,0,0,7,9,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step145605
  decide +kernel

theorem step84559 : Forces 13 101 10 [1,4,0,6,0,0,7,0,9,3,8,2] [] Required := by
  refine priced 25 [(1,p 0x64a41c99e39482c418820c2),(3,p 0x54941c79e314824418820c2),(2,p 0x1a294a),(1,p 0x294a)] ?_
  decide +kernel

theorem step40725 : Forces 13 101 9 [1,4,0,6,0,0,7,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step84554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84555⟩, True.intro⟩, step84556⟩, step84557⟩, True.intro⟩, step84558⟩, step84559⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18374 : Forces 13 101 8 [1,4,0,6,0,0,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step40719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40720⟩, True.intro⟩, step40721⟩, step40722⟩, True.intro⟩, step40723⟩, step40724⟩, True.intro⟩, step40725⟩, True.intro⟩
  decide +kernel

end Pure13L101
