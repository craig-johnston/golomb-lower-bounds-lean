import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23089 : Forces 13 101 9 [1,2,0,5,0,0,6,0,0,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step23090 : Forces 13 101 9 [1,2,8,5,0,0,6,0,0,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4d11ca40a51852882942),(1,p 0xc98b5194c941c89e3148),(1,p 0xc98b5134c841c79a2948)] ?_
  decide +kernel

theorem step23091 : Forces 13 101 9 [1,2,0,5,8,0,6,0,0,7,0,4] [] Required := by
  refine priced 10001 [(667,p 0x64c5a8cae520e4c831441882c518828c2),(444,p 0x64c5a8caa4a0e44731439882c518828c2),(222,p 0xb5ac318c)] ?_
  decide +kernel

theorem step51504 : Forces 13 101 10 [1,2,0,5,0,8,6,0,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step51505 : Forces 13 101 10 [1,2,9,5,0,8,6,0,0,7,0,4] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step51506 : Forces 13 101 10 [1,2,0,5,9,8,6,0,0,7,0,4] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step102434 : Forces 13 101 11 [1,2,0,5,0,8,6,9,0,7,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step102435 : Forces 13 101 11 [1,2,10,5,0,8,6,9,0,7,0,4] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step102436 : Forces 13 101 11 [1,2,0,5,10,8,6,9,0,7,0,4] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step102437 : Forces 13 101 11 [1,2,0,5,0,8,6,9,10,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step102438 : Forces 13 101 11 [1,2,0,5,0,8,6,9,0,7,10,4] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step51507 : Forces 13 101 10 [1,2,0,5,0,8,6,9,0,7,0,4] [] Required := by
  refine splitGap ?_ step102434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102435⟩, True.intro⟩, step102436⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102437⟩, True.intro⟩, step102438⟩, True.intro⟩
  decide +kernel

theorem step51508 : Forces 13 101 10 [1,2,0,5,0,8,6,0,9,7,0,4] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step102439 : Forces 13 101 11 [1,2,0,5,0,8,6,0,0,7,9,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step102440 : Forces 13 101 11 [1,2,10,5,0,8,6,0,0,7,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step168490 : Forces 13 101 12 [1,2,0,5,10,8,6,0,0,7,9,4] [11] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step168491 : Forces 13 101 12 [1,2,11,5,10,8,6,0,0,7,9,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step168492 : Forces 13 101 12 [1,2,0,5,10,8,6,11,0,7,9,4] [] Required := by
  refine priced 9999 [(833,p 0xc96940a49c4a4c2c518828c2),(417,p 0x5494a04a4e24418820c2)] ?_
  decide +kernel

theorem step168493 : Forces 13 101 12 [1,2,0,5,10,8,6,0,11,7,9,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step102441 : Forces 13 101 11 [1,2,0,5,10,8,6,0,0,7,9,4] [] Required := by
  refine splitGap ?_ step168490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168492⟩, step168493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102442 : Forces 13 101 11 [1,2,0,5,0,8,6,10,0,7,9,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step102443 : Forces 13 101 11 [1,2,0,5,0,8,6,0,10,7,9,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step51509 : Forces 13 101 10 [1,2,0,5,0,8,6,0,0,7,9,4] [] Required := by
  refine splitGap ?_ step102439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102440⟩, True.intro⟩, step102441⟩, True.intro⟩, True.intro⟩, step102442⟩, step102443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23092 : Forces 13 101 9 [1,2,0,5,0,8,6,0,0,7,0,4] [] Required := by
  refine splitGap ?_ step51504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51505⟩, True.intro⟩, step51506⟩, True.intro⟩, True.intro⟩, step51507⟩, step51508⟩, True.intro⟩, step51509⟩, True.intro⟩
  decide +kernel

theorem step51510 : Forces 13 101 10 [1,2,0,5,0,0,6,8,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step51511 : Forces 13 101 10 [1,2,9,5,0,0,6,8,0,7,0,4] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step51512 : Forces 13 101 10 [1,2,0,5,9,0,6,8,0,7,0,4] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step102444 : Forces 13 101 11 [1,2,0,5,0,9,6,8,0,7,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step102445 : Forces 13 101 11 [1,2,10,5,0,9,6,8,0,7,0,4] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step102446 : Forces 13 101 11 [1,2,0,5,10,9,6,8,0,7,0,4] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step102447 : Forces 13 101 11 [1,2,0,5,0,9,6,8,10,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step102448 : Forces 13 101 11 [1,2,0,5,0,9,6,8,0,7,10,4] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step51513 : Forces 13 101 10 [1,2,0,5,0,9,6,8,0,7,0,4] [] Required := by
  refine splitGap ?_ step102444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102445⟩, True.intro⟩, step102446⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102447⟩, True.intro⟩, step102448⟩, True.intro⟩
  decide +kernel

theorem step51514 : Forces 13 101 10 [1,2,0,5,0,0,6,8,9,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step102449 : Forces 13 101 11 [1,2,0,5,0,0,6,8,0,7,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step102450 : Forces 13 101 11 [1,2,10,5,0,0,6,8,0,7,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step102451 : Forces 13 101 11 [1,2,0,5,10,0,6,8,0,7,9,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step102452 : Forces 13 101 11 [1,2,0,5,0,10,6,8,0,7,9,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step102453 : Forces 13 101 11 [1,2,0,5,0,0,6,8,10,7,9,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step51515 : Forces 13 101 10 [1,2,0,5,0,0,6,8,0,7,9,4] [] Required := by
  refine splitGap ?_ step102449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102450⟩, True.intro⟩, step102451⟩, step102452⟩, True.intro⟩, True.intro⟩, step102453⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23093 : Forces 13 101 9 [1,2,0,5,0,0,6,8,0,7,0,4] [] Required := by
  refine splitGap ?_ step51510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51511⟩, True.intro⟩, step51512⟩, step51513⟩, True.intro⟩, True.intro⟩, step51514⟩, True.intro⟩, step51515⟩, True.intro⟩
  decide +kernel

theorem step23094 : Forces 13 101 9 [1,2,0,5,0,0,6,0,8,7,0,4] [] Required := by
  refine priced 9997 [(56,p 0x64c5a862d264b41c9a239482c518828c2),(57,p 0x64c5a862d264b41c99e39482c518828c2),(395,p 0x64c5a862d254a41c89e39482c518828c2),(509,p 0x64c5a862d254a41c89e394824418820c2),(339,p 0x64c5a862d254941c89e394824418820c2),(56,p 0x64c5a862d254941c89e314824418820c2)] ?_
  decide +kernel

theorem step51516 : Forces 13 101 10 [1,2,0,5,0,0,6,0,0,7,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step51517 : Forces 13 101 10 [1,2,9,5,0,0,6,0,0,7,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step102454 : Forces 13 101 11 [1,2,0,5,9,0,6,0,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step102455 : Forces 13 101 11 [1,2,10,5,9,0,6,0,0,7,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step102456 : Forces 13 101 11 [1,2,0,5,9,10,6,0,0,7,8,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step102457 : Forces 13 101 11 [1,2,0,5,9,0,6,10,0,7,8,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step102458 : Forces 13 101 11 [1,2,0,5,9,0,6,0,10,7,8,4] [] Required := by
  refine priced 9999 [(333,p 0x32520e4c831439882c518828c2),(334,p 0x2a520e44731439882c518828c2),(666,p 0x2a4a0e447314398824418820c2)] ?_
  decide +kernel

theorem step51518 : Forces 13 101 10 [1,2,0,5,9,0,6,0,0,7,8,4] [] Required := by
  refine splitGap ?_ step102454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102455⟩, True.intro⟩, True.intro⟩, step102456⟩, True.intro⟩, step102457⟩, step102458⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51519 : Forces 13 101 10 [1,2,0,5,0,9,6,0,0,7,8,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step51520 : Forces 13 101 10 [1,2,0,5,0,0,6,9,0,7,8,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step51521 : Forces 13 101 10 [1,2,0,5,0,0,6,0,9,7,8,4] [] Required := by
  refine priced 9999 [(156,p 0x64a41c9a239482c518828c2),(313,p 0x5ca41c89e39482c518828c2),(156,p 0x54a41c89e39482c418820c2),(625,p 0x54941c89e394824418820c2),(156,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step23095 : Forces 13 101 9 [1,2,0,5,0,0,6,0,0,7,8,4] [] Required := by
  refine splitGap ?_ step51516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51517⟩, True.intro⟩, step51518⟩, step51519⟩, True.intro⟩, step51520⟩, step51521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10691 : Forces 13 101 8 [1,2,0,5,0,0,6,0,0,7,0,4] [] Required := by
  refine splitGap ?_ step23089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23090⟩, True.intro⟩, step23091⟩, step23092⟩, True.intro⟩, step23093⟩, step23094⟩, True.intro⟩, step23095⟩, True.intro⟩
  decide +kernel

theorem step23096 : Forces 13 101 9 [1,2,0,5,0,0,6,0,0,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step23097 : Forces 13 101 9 [1,2,8,5,0,0,6,0,0,0,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step51522 : Forces 13 101 10 [1,2,0,5,8,0,6,0,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step51523 : Forces 13 101 10 [1,2,9,5,8,0,6,0,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step51524 : Forces 13 101 10 [1,2,0,5,8,9,6,0,0,0,7,4] [] Required := by
  refine priced 9 [(1,p 0xcb2a928388418420a2c518828c2),(2,p 0xaa64210)] ?_
  decide +kernel

theorem step51525 : Forces 13 101 10 [1,2,0,5,8,0,6,9,0,0,7,4] [] Required := by
  refine priced 9 [(1,p 0x1964b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step51526 : Forces 13 101 10 [1,2,0,5,8,0,6,0,9,0,7,4] [] Required := by
  refine priced 9999 [(833,p 0x1931492e520e4c831439882c518828c2),(278,p 0x1931492a4a0e44731439882c518828c2),(556,p 0xa528318c)] ?_
  decide +kernel

theorem step102459 : Forces 13 101 11 [1,2,0,5,8,0,6,0,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step102460 : Forces 13 101 11 [1,2,10,5,8,0,6,0,0,9,7,4] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step102461 : Forces 13 101 11 [1,2,0,5,8,10,6,0,0,9,7,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step102462 : Forces 13 101 11 [1,2,0,5,8,0,6,10,0,9,7,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step255849 : Forces 13 101 13 [1,2,0,5,8,0,6,0,10,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step255850 : Forces 13 101 13 [1,2,12,5,8,0,6,0,10,9,7,4] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step255851 : Forces 13 101 13 [1,2,0,5,8,12,6,0,10,9,7,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step255852 : Forces 13 101 13 [1,2,0,5,8,0,6,12,10,9,7,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step168494 : Forces 13 101 12 [1,2,0,5,8,0,6,0,10,9,7,4] [] Required := by
  refine splitGap ?_ step255849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255850⟩, True.intro⟩, True.intro⟩, step255851⟩, True.intro⟩, step255852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102463 : Forces 13 101 11 [1,2,0,5,8,0,6,0,10,9,7,4] [] Required := by
  refine advance 10 12 ?_ step168494
  decide +kernel

theorem step51527 : Forces 13 101 10 [1,2,0,5,8,0,6,0,0,9,7,4] [] Required := by
  refine splitGap ?_ step102459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102460⟩, True.intro⟩, True.intro⟩, step102461⟩, True.intro⟩, step102462⟩, step102463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23098 : Forces 13 101 9 [1,2,0,5,8,0,6,0,0,0,7,4] [] Required := by
  refine splitGap ?_ step51522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51523⟩, True.intro⟩, True.intro⟩, step51524⟩, True.intro⟩, step51525⟩, step51526⟩, step51527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51528 : Forces 13 101 10 [1,2,0,5,0,8,6,0,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step51529 : Forces 13 101 10 [1,2,9,5,0,8,6,0,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step51530 : Forces 13 101 10 [1,2,0,5,9,8,6,0,0,0,7,4] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step102464 : Forces 13 101 11 [1,2,0,5,0,8,6,9,0,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step102465 : Forces 13 101 11 [1,2,10,5,0,8,6,9,0,0,7,4] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step102466 : Forces 13 101 11 [1,2,0,5,10,8,6,9,0,0,7,4] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step255853 : Forces 13 101 13 [1,2,0,5,0,8,6,9,10,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255854 : Forces 13 101 13 [1,2,12,5,0,8,6,9,10,0,7,4] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step255855 : Forces 13 101 13 [1,2,0,5,12,8,6,9,10,0,7,4] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step255856 : Forces 13 101 13 [1,2,0,5,0,8,6,9,10,12,7,4] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step168495 : Forces 13 101 12 [1,2,0,5,0,8,6,9,10,0,7,4] [] Required := by
  refine splitGap ?_ step255853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255854⟩, True.intro⟩, step255855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102467 : Forces 13 101 11 [1,2,0,5,0,8,6,9,10,0,7,4] [] Required := by
  refine advance 10 12 ?_ step168495
  decide +kernel

theorem step255857 : Forces 13 101 13 [1,2,0,5,0,8,6,9,0,10,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step255858 : Forces 13 101 13 [1,2,12,5,0,8,6,9,0,10,7,4] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step255859 : Forces 13 101 13 [1,2,0,5,12,8,6,9,0,10,7,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step255860 : Forces 13 101 13 [1,2,0,5,0,8,6,9,12,10,7,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step168496 : Forces 13 101 12 [1,2,0,5,0,8,6,9,0,10,7,4] [] Required := by
  refine splitGap ?_ step255857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255858⟩, True.intro⟩, step255859⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102468 : Forces 13 101 11 [1,2,0,5,0,8,6,9,0,10,7,4] [] Required := by
  refine advance 10 12 ?_ step168496
  decide +kernel

theorem step51531 : Forces 13 101 10 [1,2,0,5,0,8,6,9,0,0,7,4] [] Required := by
  refine splitGap ?_ step102464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102465⟩, True.intro⟩, step102466⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102467⟩, step102468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102469 : Forces 13 101 11 [1,2,0,5,0,8,6,0,9,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step102470 : Forces 13 101 11 [1,2,10,5,0,8,6,0,9,0,7,4] [] Required := by
  refine priced 5 [(1,p 0xc96a49321071a2948),(2,p 0x8420294a)] ?_
  decide +kernel

theorem step102471 : Forces 13 101 11 [1,2,0,5,10,8,6,0,9,0,7,4] [] Required := by
  refine priced 33 [(1,p 0xc98a49931071683094144a083c718838c2),(3,p 0x3262924c941c420c24418820c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step255861 : Forces 13 101 13 [1,2,0,5,0,8,6,10,9,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255862 : Forces 13 101 13 [1,2,12,5,0,8,6,10,9,0,7,4] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step255863 : Forces 13 101 13 [1,2,0,5,12,8,6,10,9,0,7,4] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step255864 : Forces 13 101 13 [1,2,0,5,0,8,6,10,9,12,7,4] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step168497 : Forces 13 101 12 [1,2,0,5,0,8,6,10,9,0,7,4] [] Required := by
  refine splitGap ?_ step255861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255862⟩, True.intro⟩, step255863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102472 : Forces 13 101 11 [1,2,0,5,0,8,6,10,9,0,7,4] [] Required := by
  refine advance 10 12 ?_ step168497
  decide +kernel

theorem step102473 : Forces 13 101 11 [1,2,0,5,0,8,6,0,9,10,7,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step51532 : Forces 13 101 10 [1,2,0,5,0,8,6,0,9,0,7,4] [] Required := by
  refine splitGap ?_ step102469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102470⟩, True.intro⟩, step102471⟩, True.intro⟩, True.intro⟩, step102472⟩, True.intro⟩, step102473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102474 : Forces 13 101 11 [1,2,0,5,0,8,6,0,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step102475 : Forces 13 101 11 [1,2,10,5,0,8,6,0,0,9,7,4] [] Required := by
  refine priced 5 [(1,p 0x16a49321071a2948),(2,p 0x8420294a)] ?_
  decide +kernel

theorem step255865 : Forces 13 101 13 [1,2,0,5,10,8,6,0,0,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step255866 : Forces 13 101 13 [1,2,12,5,10,8,6,0,0,9,7,4] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step255867 : Forces 13 101 13 [1,2,0,5,10,8,6,12,0,9,7,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step350215 : Forces 13 101 14 [1,2,0,5,10,8,6,0,12,9,7,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step350216 : Forces 13 101 14 [1,2,13,5,10,8,6,0,12,9,7,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step449282 : Forces 13 101 18 [1,2,0,5,10,8,6,13,12,9,7,4] [17] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step449283 : Forces 13 101 18 [1,2,17,5,10,8,6,13,12,9,7,4] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step444571 : Forces 13 101 17 [1,2,0,5,10,8,6,13,12,9,7,4] [] Required := by
  refine splitGap ?_ step449282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432437 : Forces 13 101 16 [1,2,0,5,10,8,6,13,12,9,7,4] [] Required := by
  refine advance 9 11 ?_ step444571
  decide +kernel

theorem step404501 : Forces 13 101 15 [1,2,0,5,10,8,6,13,12,9,7,4] [] Required := by
  refine advance 3 5 ?_ step432437
  decide +kernel

theorem step350217 : Forces 13 101 14 [1,2,0,5,10,8,6,13,12,9,7,4] [] Required := by
  refine advance 5 7 ?_ step404501
  decide +kernel

theorem step255868 : Forces 13 101 13 [1,2,0,5,10,8,6,0,12,9,7,4] [] Required := by
  refine splitGap ?_ step350215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168498 : Forces 13 101 12 [1,2,0,5,10,8,6,0,0,9,7,4] [] Required := by
  refine splitGap ?_ step255865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255867⟩, step255868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102476 : Forces 13 101 11 [1,2,0,5,10,8,6,0,0,9,7,4] [] Required := by
  refine advance 10 12 ?_ step168498
  decide +kernel

theorem step102477 : Forces 13 101 11 [1,2,0,5,0,8,6,10,0,9,7,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step102478 : Forces 13 101 11 [1,2,0,5,0,8,6,0,10,9,7,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step51533 : Forces 13 101 10 [1,2,0,5,0,8,6,0,0,9,7,4] [] Required := by
  refine splitGap ?_ step102474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102475⟩, True.intro⟩, step102476⟩, True.intro⟩, True.intro⟩, step102477⟩, step102478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23099 : Forces 13 101 9 [1,2,0,5,0,8,6,0,0,0,7,4] [] Required := by
  refine splitGap ?_ step51528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51529⟩, True.intro⟩, step51530⟩, True.intro⟩, True.intro⟩, step51531⟩, step51532⟩, step51533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51534 : Forces 13 101 10 [1,2,0,5,0,0,6,8,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step51535 : Forces 13 101 10 [1,2,9,5,0,0,6,8,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step51536 : Forces 13 101 10 [1,2,0,5,9,0,6,8,0,0,7,4] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step102479 : Forces 13 101 11 [1,2,0,5,0,9,6,8,0,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step102480 : Forces 13 101 11 [1,2,10,5,0,9,6,8,0,0,7,4] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step102481 : Forces 13 101 11 [1,2,0,5,10,9,6,8,0,0,7,4] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step255869 : Forces 13 101 13 [1,2,0,5,0,9,6,8,10,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255870 : Forces 13 101 13 [1,2,12,5,0,9,6,8,10,0,7,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step255871 : Forces 13 101 13 [1,2,0,5,12,9,6,8,10,0,7,4] [] Required := by
  refine priced 10005 [(667,p 0x19314918a40c51c5a8c3c718838c2),(666,p 0x5294)] ?_
  decide +kernel

theorem step255872 : Forces 13 101 13 [1,2,0,5,0,9,6,8,10,12,7,4] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step168499 : Forces 13 101 12 [1,2,0,5,0,9,6,8,10,0,7,4] [] Required := by
  refine splitGap ?_ step255869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255870⟩, True.intro⟩, step255871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102482 : Forces 13 101 11 [1,2,0,5,0,9,6,8,10,0,7,4] [] Required := by
  refine advance 10 12 ?_ step168499
  decide +kernel

theorem step255873 : Forces 13 101 13 [1,2,0,5,0,9,6,8,0,10,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step255874 : Forces 13 101 13 [1,2,12,5,0,9,6,8,0,10,7,4] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step255875 : Forces 13 101 13 [1,2,0,5,12,9,6,8,0,10,7,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step255876 : Forces 13 101 13 [1,2,0,5,0,9,6,8,12,10,7,4] [] Required := by
  refine priced 25 [(1,p 0x1e39482c418820c2),(3,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step168500 : Forces 13 101 12 [1,2,0,5,0,9,6,8,0,10,7,4] [] Required := by
  refine splitGap ?_ step255873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255874⟩, True.intro⟩, step255875⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102483 : Forces 13 101 11 [1,2,0,5,0,9,6,8,0,10,7,4] [] Required := by
  refine advance 10 12 ?_ step168500
  decide +kernel

theorem step51537 : Forces 13 101 10 [1,2,0,5,0,9,6,8,0,0,7,4] [] Required := by
  refine splitGap ?_ step102479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102480⟩, True.intro⟩, step102481⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102482⟩, step102483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102484 : Forces 13 101 11 [1,2,0,5,0,0,6,8,9,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step102485 : Forces 13 101 11 [1,2,10,5,0,0,6,8,9,0,7,4] [] Required := by
  refine collision 1 4 7 9 17 ?_
  decide +kernel

theorem step102486 : Forces 13 101 11 [1,2,0,5,10,0,6,8,9,0,7,4] [] Required := by
  refine priced 10000 [(222,p 0xc98a48c5205a8e4c831441882c518828c2),(445,p 0xc98a48b520528e4c831441882c518828c2),(222,p 0xc98a48b520528e4c831439882c518828c2),(222,p 0x64c524529044731431882c518828c2)] ?_
  decide +kernel

theorem step255877 : Forces 13 101 13 [1,2,0,5,0,10,6,8,9,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255878 : Forces 13 101 13 [1,2,12,5,0,10,6,8,9,0,7,4] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step255879 : Forces 13 101 13 [1,2,0,5,12,10,6,8,9,0,7,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step255880 : Forces 13 101 13 [1,2,0,5,0,10,6,8,9,12,7,4] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step168501 : Forces 13 101 12 [1,2,0,5,0,10,6,8,9,0,7,4] [] Required := by
  refine splitGap ?_ step255877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255878⟩, True.intro⟩, step255879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102487 : Forces 13 101 11 [1,2,0,5,0,10,6,8,9,0,7,4] [] Required := by
  refine advance 10 12 ?_ step168501
  decide +kernel

theorem step102488 : Forces 13 101 11 [1,2,0,5,0,0,6,8,9,10,7,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step51538 : Forces 13 101 10 [1,2,0,5,0,0,6,8,9,0,7,4] [] Required := by
  refine splitGap ?_ step102484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102485⟩, True.intro⟩, step102486⟩, step102487⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102489 : Forces 13 101 11 [1,2,0,5,0,0,6,8,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step102490 : Forces 13 101 11 [1,2,10,5,0,0,6,8,0,9,7,4] [] Required := by
  refine priced 5 [(1,p 0x16a4894a079a2948),(2,p 0x1a294a)] ?_
  decide +kernel

theorem step255881 : Forces 13 101 13 [1,2,0,5,10,0,6,8,0,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step255882 : Forces 13 101 13 [1,2,12,5,10,0,6,8,0,9,7,4] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step350218 : Forces 13 101 14 [1,2,0,5,10,12,6,8,0,9,7,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350219 : Forces 13 101 14 [1,2,13,5,10,12,6,8,0,9,7,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step350220 : Forces 13 101 14 [1,2,0,5,10,12,6,8,13,9,7,4] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step255883 : Forces 13 101 13 [1,2,0,5,10,12,6,8,0,9,7,4] [] Required := by
  refine splitGap ?_ step350218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350219⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350220⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255884 : Forces 13 101 13 [1,2,0,5,10,0,6,8,12,9,7,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step168502 : Forces 13 101 12 [1,2,0,5,10,0,6,8,0,9,7,4] [] Required := by
  refine splitGap ?_ step255881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255882⟩, True.intro⟩, True.intro⟩, step255883⟩, True.intro⟩, True.intro⟩, step255884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102491 : Forces 13 101 11 [1,2,0,5,10,0,6,8,0,9,7,4] [] Required := by
  refine advance 10 12 ?_ step168502
  decide +kernel

theorem step102492 : Forces 13 101 11 [1,2,0,5,0,10,6,8,0,9,7,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step102493 : Forces 13 101 11 [1,2,0,5,0,0,6,8,10,9,7,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step51539 : Forces 13 101 10 [1,2,0,5,0,0,6,8,0,9,7,4] [] Required := by
  refine splitGap ?_ step102489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102490⟩, True.intro⟩, step102491⟩, step102492⟩, True.intro⟩, True.intro⟩, step102493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23100 : Forces 13 101 9 [1,2,0,5,0,0,6,8,0,0,7,4] [] Required := by
  refine splitGap ?_ step51534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51535⟩, True.intro⟩, step51536⟩, step51537⟩, True.intro⟩, True.intro⟩, step51538⟩, step51539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51540 : Forces 13 101 10 [1,2,0,5,0,0,6,0,8,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step51541 : Forces 13 101 10 [1,2,9,5,0,0,6,0,8,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step102494 : Forces 13 101 11 [1,2,0,5,9,0,6,0,8,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step102495 : Forces 13 101 11 [1,2,10,5,9,0,6,0,8,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step255885 : Forces 13 101 13 [1,2,0,5,9,10,6,0,8,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step255886 : Forces 13 101 13 [1,2,12,5,9,10,6,0,8,0,7,4] [] Required := by
  refine collision 1 4 4 6 19 ?_
  decide +kernel

theorem step255887 : Forces 13 101 13 [1,2,0,5,9,10,6,12,8,0,7,4] [] Required := by
  refine priced 10005 [(667,p 0x19314918a40c51c5a8c3c718838c2),(666,p 0x5294)] ?_
  decide +kernel

theorem step255888 : Forces 13 101 13 [1,2,0,5,9,10,6,0,8,12,7,4] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step168503 : Forces 13 101 12 [1,2,0,5,9,10,6,0,8,0,7,4] [] Required := by
  refine splitGap ?_ step255885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255887⟩, True.intro⟩, step255888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102496 : Forces 13 101 11 [1,2,0,5,9,10,6,0,8,0,7,4] [] Required := by
  refine advance 10 12 ?_ step168503
  decide +kernel

theorem step102497 : Forces 13 101 11 [1,2,0,5,9,0,6,10,8,0,7,4] [] Required := by
  refine priced 10000 [(222,p 0xc98a48c5205a8e4c831441882c518828c2),(445,p 0xc98a48b520528e4c831441882c518828c2),(222,p 0xc98a48b520528e4c831439882c518828c2),(222,p 0x64c524529044731431882c518828c2)] ?_
  decide +kernel

theorem step255889 : Forces 13 101 13 [1,2,0,5,9,0,6,0,8,10,7,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step255890 : Forces 13 101 13 [1,2,12,5,9,0,6,0,8,10,7,4] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step255891 : Forces 13 101 13 [1,2,0,5,9,12,6,0,8,10,7,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step255892 : Forces 13 101 13 [1,2,0,5,9,0,6,12,8,10,7,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step168504 : Forces 13 101 12 [1,2,0,5,9,0,6,0,8,10,7,4] [] Required := by
  refine splitGap ?_ step255889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255890⟩, True.intro⟩, True.intro⟩, step255891⟩, True.intro⟩, step255892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102498 : Forces 13 101 11 [1,2,0,5,9,0,6,0,8,10,7,4] [] Required := by
  refine advance 10 12 ?_ step168504
  decide +kernel

theorem step51542 : Forces 13 101 10 [1,2,0,5,9,0,6,0,8,0,7,4] [] Required := by
  refine splitGap ?_ step102494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102495⟩, True.intro⟩, True.intro⟩, step102496⟩, True.intro⟩, step102497⟩, True.intro⟩, step102498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102499 : Forces 13 101 11 [1,2,0,5,0,9,6,0,8,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step102500 : Forces 13 101 11 [1,2,10,5,0,9,6,0,8,0,7,4] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step102501 : Forces 13 101 11 [1,2,0,5,10,9,6,0,8,0,7,4] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step255893 : Forces 13 101 13 [1,2,0,5,0,9,6,10,8,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255894 : Forces 13 101 13 [1,2,12,5,0,9,6,10,8,0,7,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step255895 : Forces 13 101 13 [1,2,0,5,12,9,6,10,8,0,7,4] [] Required := by
  refine priced 10005 [(667,p 0x19314918a40c51c5a8c3c718838c2),(666,p 0x5294)] ?_
  decide +kernel

theorem step255896 : Forces 13 101 13 [1,2,0,5,0,9,6,10,8,12,7,4] [] Required := by
  refine priced 9996 [(185,p 0x26414834618830c2),(741,p 0x22314824418820c2),(555,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step168505 : Forces 13 101 12 [1,2,0,5,0,9,6,10,8,0,7,4] [] Required := by
  refine splitGap ?_ step255893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255894⟩, True.intro⟩, step255895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102502 : Forces 13 101 11 [1,2,0,5,0,9,6,10,8,0,7,4] [] Required := by
  refine advance 10 12 ?_ step168505
  decide +kernel

theorem step102503 : Forces 13 101 11 [1,2,0,5,0,9,6,0,8,10,7,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step51543 : Forces 13 101 10 [1,2,0,5,0,9,6,0,8,0,7,4] [] Required := by
  refine splitGap ?_ step102499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102500⟩, True.intro⟩, step102501⟩, True.intro⟩, True.intro⟩, step102502⟩, True.intro⟩, step102503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102504 : Forces 13 101 11 [1,2,0,5,0,0,6,9,8,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step102505 : Forces 13 101 11 [1,2,10,5,0,0,6,9,8,0,7,4] [] Required := by
  refine collision 1 4 7 9 17 ?_
  decide +kernel

theorem step102506 : Forces 13 101 11 [1,2,0,5,10,0,6,9,8,0,7,4] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step255897 : Forces 13 101 13 [1,2,0,5,0,10,6,9,8,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255898 : Forces 13 101 13 [1,2,12,5,0,10,6,9,8,0,7,4] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step255899 : Forces 13 101 13 [1,2,0,5,12,10,6,9,8,0,7,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step255900 : Forces 13 101 13 [1,2,0,5,0,10,6,9,8,12,7,4] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step168506 : Forces 13 101 12 [1,2,0,5,0,10,6,9,8,0,7,4] [] Required := by
  refine splitGap ?_ step255897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255898⟩, True.intro⟩, step255899⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102507 : Forces 13 101 11 [1,2,0,5,0,10,6,9,8,0,7,4] [] Required := by
  refine advance 10 12 ?_ step168506
  decide +kernel

theorem step102508 : Forces 13 101 11 [1,2,0,5,0,0,6,9,8,10,7,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step51544 : Forces 13 101 10 [1,2,0,5,0,0,6,9,8,0,7,4] [] Required := by
  refine splitGap ?_ step102504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102505⟩, True.intro⟩, step102506⟩, step102507⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102509 : Forces 13 101 11 [1,2,0,5,0,0,6,0,8,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step102510 : Forces 13 101 11 [1,2,10,5,0,0,6,0,8,9,7,4] [] Required := by
  refine collision 1 4 8 10 17 ?_
  decide +kernel

theorem step255901 : Forces 13 101 13 [1,2,0,5,10,0,6,0,8,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step255902 : Forces 13 101 13 [1,2,12,5,10,0,6,0,8,9,7,4] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step255903 : Forces 13 101 13 [1,2,0,5,10,12,6,0,8,9,7,4] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step255904 : Forces 13 101 13 [1,2,0,5,10,0,6,12,8,9,7,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step168507 : Forces 13 101 12 [1,2,0,5,10,0,6,0,8,9,7,4] [] Required := by
  refine splitGap ?_ step255901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255902⟩, True.intro⟩, True.intro⟩, step255903⟩, True.intro⟩, step255904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102511 : Forces 13 101 11 [1,2,0,5,10,0,6,0,8,9,7,4] [] Required := by
  refine advance 10 12 ?_ step168507
  decide +kernel

theorem step102512 : Forces 13 101 11 [1,2,0,5,0,10,6,0,8,9,7,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step102513 : Forces 13 101 11 [1,2,0,5,0,0,6,10,8,9,7,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step51545 : Forces 13 101 10 [1,2,0,5,0,0,6,0,8,9,7,4] [] Required := by
  refine splitGap ?_ step102509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102510⟩, True.intro⟩, step102511⟩, step102512⟩, True.intro⟩, step102513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23101 : Forces 13 101 9 [1,2,0,5,0,0,6,0,8,0,7,4] [] Required := by
  refine splitGap ?_ step51540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51541⟩, True.intro⟩, step51542⟩, step51543⟩, True.intro⟩, step51544⟩, True.intro⟩, step51545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51546 : Forces 13 101 10 [1,2,0,5,0,0,6,0,0,8,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step51547 : Forces 13 101 10 [1,2,9,5,0,0,6,0,0,8,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step102514 : Forces 13 101 11 [1,2,0,5,9,0,6,0,0,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step102515 : Forces 13 101 11 [1,2,10,5,9,0,6,0,0,8,7,4] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step102516 : Forces 13 101 11 [1,2,0,5,9,10,6,0,0,8,7,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step255905 : Forces 13 101 13 [1,2,0,5,9,0,6,10,0,8,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step255906 : Forces 13 101 13 [1,2,12,5,9,0,6,10,0,8,7,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step350221 : Forces 13 101 14 [1,2,0,5,9,12,6,10,0,8,7,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350222 : Forces 13 101 14 [1,2,13,5,9,12,6,10,0,8,7,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step350223 : Forces 13 101 14 [1,2,0,5,9,12,6,10,13,8,7,4] [] Required := by
  refine collision 3 7 8 12 32 ?_
  decide +kernel

theorem step255907 : Forces 13 101 13 [1,2,0,5,9,12,6,10,0,8,7,4] [] Required := by
  refine splitGap ?_ step350221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350223⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255908 : Forces 13 101 13 [1,2,0,5,9,0,6,10,12,8,7,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step168508 : Forces 13 101 12 [1,2,0,5,9,0,6,10,0,8,7,4] [] Required := by
  refine splitGap ?_ step255905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255906⟩, True.intro⟩, True.intro⟩, step255907⟩, True.intro⟩, True.intro⟩, step255908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102517 : Forces 13 101 11 [1,2,0,5,9,0,6,10,0,8,7,4] [] Required := by
  refine advance 10 12 ?_ step168508
  decide +kernel

theorem step255909 : Forces 13 101 13 [1,2,0,5,9,0,6,0,10,8,7,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step255910 : Forces 13 101 13 [1,2,12,5,9,0,6,0,10,8,7,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step255911 : Forces 13 101 13 [1,2,0,5,9,12,6,0,10,8,7,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step255912 : Forces 13 101 13 [1,2,0,5,9,0,6,12,10,8,7,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step168509 : Forces 13 101 12 [1,2,0,5,9,0,6,0,10,8,7,4] [] Required := by
  refine splitGap ?_ step255909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255910⟩, True.intro⟩, True.intro⟩, step255911⟩, True.intro⟩, step255912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102518 : Forces 13 101 11 [1,2,0,5,9,0,6,0,10,8,7,4] [] Required := by
  refine advance 10 12 ?_ step168509
  decide +kernel

theorem step51548 : Forces 13 101 10 [1,2,0,5,9,0,6,0,0,8,7,4] [] Required := by
  refine splitGap ?_ step102514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102515⟩, True.intro⟩, True.intro⟩, step102516⟩, True.intro⟩, step102517⟩, step102518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51549 : Forces 13 101 10 [1,2,0,5,0,9,6,0,0,8,7,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step51550 : Forces 13 101 10 [1,2,0,5,0,0,6,9,0,8,7,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step102519 : Forces 13 101 11 [1,2,0,5,0,0,6,0,9,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step102520 : Forces 13 101 11 [1,2,10,5,0,0,6,0,9,8,7,4] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step102521 : Forces 13 101 11 [1,2,0,5,10,0,6,0,9,8,7,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step102522 : Forces 13 101 11 [1,2,0,5,0,10,6,0,9,8,7,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step102523 : Forces 13 101 11 [1,2,0,5,0,0,6,10,9,8,7,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step51551 : Forces 13 101 10 [1,2,0,5,0,0,6,0,9,8,7,4] [] Required := by
  refine splitGap ?_ step102519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102520⟩, True.intro⟩, step102521⟩, step102522⟩, True.intro⟩, step102523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23102 : Forces 13 101 9 [1,2,0,5,0,0,6,0,0,8,7,4] [] Required := by
  refine splitGap ?_ step51546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51547⟩, True.intro⟩, step51548⟩, step51549⟩, True.intro⟩, step51550⟩, step51551⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10692 : Forces 13 101 8 [1,2,0,5,0,0,6,0,0,0,7,4] [] Required := by
  refine splitGap ?_ step23096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23097⟩, True.intro⟩, step23098⟩, step23099⟩, True.intro⟩, step23100⟩, step23101⟩, step23102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10693 : Forces 13 101 8 [1,2,0,5,0,0,0,6,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x196593128269a239482c518828c2),(1,p 0x1965925282689e314824418820c2),(1,p 0x1965325282279a29481c318818c2)] ?_
  decide +kernel

theorem step10694 : Forces 13 101 8 [1,2,7,5,0,0,0,6,0,0,0,4] [] Required := by
  refine priced 18 [(1,p 0xcb2c9894134d11ca40a51852882942),(1,p 0x1965925282689e3148),(1,p 0x1965325282279a2948)] ?_
  decide +kernel

theorem step10695 : Forces 13 101 8 [1,2,0,5,7,0,0,6,0,0,0,4] [] Required := by
  refine priced 10002 [(175,p 0xcb2c9894174c8314418834618830c2),(176,p 0xcb2c9894154c8314418834618830c2),(409,p 0xcb2c98941544831441882c518828c2),(176,p 0xcb2c96941544831441882c518828c2),(58,p 0xcb2b94941134631431882c518828c2)] ?_
  decide +kernel

end Pure13L101
