import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31884 : Forces 13 101 9 [1,3,0,5,0,0,0,7,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step31885 : Forces 13 101 9 [1,3,8,5,0,0,0,7,0,6,0,2] [] Required := by
  refine priced 9999 [(251,p 0x64c5a8c9894154d118a40c51862882942),(171,p 0x64c5a8c9894134d118a40c51862882942),(251,p 0x64c5a8c94941344f14a40a51852882942),(164,p 0x3262d46494a09a278a520528c2944),(178,p 0xc98b51525282689e2948),(105,p 0xc98b51525282289a2948),(171,p 0x3262d45494a08a2314a),(181,p 0x3262d45494a089e314a),(101,p 0x3262d44c94a089e314a),(4,p 0xc98b5094a489e314a),(177,p 0xc96b5094a489e314a),(321,p 0x18b5894a479a294a)] ?_
  decide +kernel

theorem step67704 : Forces 13 101 10 [1,3,0,5,8,0,0,7,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step67705 : Forces 13 101 10 [1,3,9,5,8,0,0,7,0,6,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step123781 : Forces 13 101 11 [1,3,0,5,8,9,0,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step123782 : Forces 13 101 11 [1,3,10,5,8,9,0,7,0,6,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step123783 : Forces 13 101 11 [1,3,0,5,8,9,10,7,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step123784 : Forces 13 101 11 [1,3,0,5,8,9,0,7,10,6,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step197441 : Forces 13 101 12 [1,3,0,5,8,9,0,7,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step197442 : Forces 13 101 12 [1,3,11,5,8,9,0,7,0,6,10,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step197443 : Forces 13 101 12 [1,3,0,5,8,9,11,7,0,6,10,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step197444 : Forces 13 101 12 [1,3,0,5,8,9,0,7,11,6,10,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step123785 : Forces 13 101 11 [1,3,0,5,8,9,0,7,0,6,10,2] [] Required := by
  refine splitGap ?_ step197441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197442⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197443⟩, True.intro⟩, step197444⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67706 : Forces 13 101 10 [1,3,0,5,8,9,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step123781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123782⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123783⟩, True.intro⟩, step123784⟩, True.intro⟩, step123785⟩, True.intro⟩
  decide +kernel

theorem step123786 : Forces 13 101 11 [1,3,0,5,8,0,9,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step123787 : Forces 13 101 11 [1,3,10,5,8,0,9,7,0,6,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step123788 : Forces 13 101 11 [1,3,0,5,8,10,9,7,0,6,0,2] [] Required := by
  refine priced 10003 [(526,p 0x64c5a8c98940a49c4a4c34518828c2),(527,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step123789 : Forces 13 101 11 [1,3,0,5,8,0,9,7,10,6,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step123790 : Forces 13 101 11 [1,3,0,5,8,0,9,7,0,6,10,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step67707 : Forces 13 101 10 [1,3,0,5,8,0,9,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step123786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123787⟩, True.intro⟩, True.intro⟩, step123788⟩, True.intro⟩, True.intro⟩, step123789⟩, True.intro⟩, step123790⟩, True.intro⟩
  decide +kernel

theorem step67708 : Forces 13 101 10 [1,3,0,5,8,0,0,7,9,6,0,2] [] Required := by
  refine priced 10000 [(741,p 0x3262d4316918b4154c831439882c518828c2),(370,p 0x3262d4316918b41544731431882c518828c2),(1111,p 0xb5ac318c)] ?_
  decide +kernel

theorem step123791 : Forces 13 101 11 [1,3,0,5,8,0,0,7,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step123792 : Forces 13 101 11 [1,3,10,5,8,0,0,7,0,6,9,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step286865 : Forces 13 101 13 [1,3,0,5,8,10,0,7,0,6,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step286866 : Forces 13 101 13 [1,3,12,5,8,10,0,7,0,6,9,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step413188 : Forces 13 101 15 [1,3,0,5,8,10,12,7,0,6,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413189 : Forces 13 101 15 [1,3,14,5,8,10,12,7,0,6,9,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413190 : Forces 13 101 15 [1,3,0,5,8,10,12,7,14,6,9,2] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step367159 : Forces 13 101 14 [1,3,0,5,8,10,12,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step413188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286867 : Forces 13 101 13 [1,3,0,5,8,10,12,7,0,6,9,2] [] Required := by
  refine advance 3 5 ?_ step367159
  decide +kernel

theorem step286868 : Forces 13 101 13 [1,3,0,5,8,10,0,7,12,6,9,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step197445 : Forces 13 101 12 [1,3,0,5,8,10,0,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step286865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286866⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286867⟩, True.intro⟩, step286868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123793 : Forces 13 101 11 [1,3,0,5,8,10,0,7,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step197445
  decide +kernel

theorem step123794 : Forces 13 101 11 [1,3,0,5,8,0,10,7,0,6,9,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step123795 : Forces 13 101 11 [1,3,0,5,8,0,0,7,10,6,9,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step67709 : Forces 13 101 10 [1,3,0,5,8,0,0,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step123791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123792⟩, True.intro⟩, True.intro⟩, step123793⟩, step123794⟩, True.intro⟩, step123795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31886 : Forces 13 101 9 [1,3,0,5,8,0,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step67704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67705⟩, True.intro⟩, True.intro⟩, step67706⟩, step67707⟩, True.intro⟩, step67708⟩, True.intro⟩, step67709⟩, True.intro⟩
  decide +kernel

theorem step67710 : Forces 13 101 10 [1,3,0,5,0,8,0,7,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step67711 : Forces 13 101 10 [1,3,9,5,0,8,0,7,0,6,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0a9473111ca40c51862883142),(357,p 0x64c5a8a94941320e61a2948),(1429,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step123796 : Forces 13 101 11 [1,3,0,5,9,8,0,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step123797 : Forces 13 101 11 [1,3,10,5,9,8,0,7,0,6,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step123798 : Forces 13 101 11 [1,3,0,5,9,8,10,7,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step123799 : Forces 13 101 11 [1,3,0,5,9,8,0,7,10,6,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step197446 : Forces 13 101 12 [1,3,0,5,9,8,0,7,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step197447 : Forces 13 101 12 [1,3,11,5,9,8,0,7,0,6,10,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step197448 : Forces 13 101 12 [1,3,0,5,9,8,11,7,0,6,10,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step197449 : Forces 13 101 12 [1,3,0,5,9,8,0,7,11,6,10,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step123800 : Forces 13 101 11 [1,3,0,5,9,8,0,7,0,6,10,2] [] Required := by
  refine splitGap ?_ step197446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197447⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197448⟩, True.intro⟩, step197449⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67712 : Forces 13 101 10 [1,3,0,5,9,8,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step123796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123797⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123798⟩, True.intro⟩, step123799⟩, True.intro⟩, step123800⟩, True.intro⟩
  decide +kernel

theorem step123801 : Forces 13 101 11 [1,3,0,5,0,8,9,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step123802 : Forces 13 101 11 [1,3,10,5,0,8,9,7,0,6,0,2] [] Required := by
  refine priced 10000 [(357,p 0x19316a32625029271493111ca40c51862883142),(714,p 0x19316a2a525025271a2948),(1072,p 0xc98b51325281a2948)] ?_
  decide +kernel

theorem step197450 : Forces 13 101 12 [1,3,0,5,10,8,9,7,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step197451 : Forces 13 101 12 [1,3,11,5,10,8,9,7,0,6,0,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step197452 : Forces 13 101 12 [1,3,0,5,10,8,9,7,11,6,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step197453 : Forces 13 101 12 [1,3,0,5,10,8,9,7,0,6,11,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step123803 : Forces 13 101 11 [1,3,0,5,10,8,9,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step197450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197451⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197452⟩, True.intro⟩, step197453⟩, True.intro⟩
  decide +kernel

theorem step123804 : Forces 13 101 11 [1,3,0,5,0,8,9,7,10,6,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step123805 : Forces 13 101 11 [1,3,0,5,0,8,9,7,0,6,10,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step67713 : Forces 13 101 10 [1,3,0,5,0,8,9,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step123801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123802⟩, True.intro⟩, step123803⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123804⟩, True.intro⟩, step123805⟩, True.intro⟩
  decide +kernel

theorem step67714 : Forces 13 101 10 [1,3,0,5,0,8,0,7,9,6,0,2] [] Required := by
  refine priced 10000 [(114,p 0x3262d4316918b41524e622394834518828c2),(568,p 0x3262d4316918b41524e62239482c518828c2),(113,p 0x3262d4316918b41524e61e31482c518828c2),(455,p 0x3262d4316918b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step123806 : Forces 13 101 11 [1,3,0,5,0,8,0,7,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step123807 : Forces 13 101 11 [1,3,10,5,0,8,0,7,0,6,9,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step123808 : Forces 13 101 11 [1,3,0,5,10,8,0,7,0,6,9,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step123809 : Forces 13 101 11 [1,3,0,5,0,8,10,7,0,6,9,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step123810 : Forces 13 101 11 [1,3,0,5,0,8,0,7,10,6,9,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step67715 : Forces 13 101 10 [1,3,0,5,0,8,0,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step123806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123807⟩, True.intro⟩, step123808⟩, True.intro⟩, step123809⟩, True.intro⟩, step123810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31887 : Forces 13 101 9 [1,3,0,5,0,8,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step67710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67711⟩, True.intro⟩, step67712⟩, True.intro⟩, step67713⟩, True.intro⟩, step67714⟩, True.intro⟩, step67715⟩, True.intro⟩
  decide +kernel

theorem step67716 : Forces 13 101 10 [1,3,0,5,0,0,8,7,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step67717 : Forces 13 101 10 [1,3,9,5,0,0,8,7,0,6,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d464a4a0524e4cf18a40a51852882942),(238,p 0x64c5a8a94940949c89a2948),(1191,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step123811 : Forces 13 101 11 [1,3,0,5,9,0,8,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step123812 : Forces 13 101 11 [1,3,10,5,9,0,8,7,0,6,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step197454 : Forces 13 101 12 [1,3,0,5,9,10,8,7,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step197455 : Forces 13 101 12 [1,3,11,5,9,10,8,7,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step197456 : Forces 13 101 12 [1,3,0,5,9,10,8,7,11,6,0,2] [] Required := by
  refine collision 3 6 7 10 24 ?_
  decide +kernel

theorem step197457 : Forces 13 101 12 [1,3,0,5,9,10,8,7,0,6,11,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step123813 : Forces 13 101 11 [1,3,0,5,9,10,8,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step197454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197456⟩, True.intro⟩, step197457⟩, True.intro⟩
  decide +kernel

theorem step123814 : Forces 13 101 11 [1,3,0,5,9,0,8,7,10,6,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step197458 : Forces 13 101 12 [1,3,0,5,9,0,8,7,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step197459 : Forces 13 101 12 [1,3,11,5,9,0,8,7,0,6,10,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step367160 : Forces 13 101 14 [1,3,0,5,9,11,8,7,0,6,10,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step367161 : Forces 13 101 14 [1,3,13,5,9,11,8,7,0,6,10,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step367162 : Forces 13 101 14 [1,3,0,5,9,11,8,7,13,6,10,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step286869 : Forces 13 101 13 [1,3,0,5,9,11,8,7,0,6,10,2] [] Required := by
  refine splitGap ?_ step367160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367162⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197460 : Forces 13 101 12 [1,3,0,5,9,11,8,7,0,6,10,2] [] Required := by
  refine advance 10 12 ?_ step286869
  decide +kernel

theorem step197461 : Forces 13 101 12 [1,3,0,5,9,0,8,7,11,6,10,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step123815 : Forces 13 101 11 [1,3,0,5,9,0,8,7,0,6,10,2] [] Required := by
  refine splitGap ?_ step197458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197459⟩, True.intro⟩, True.intro⟩, step197460⟩, True.intro⟩, True.intro⟩, step197461⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67718 : Forces 13 101 10 [1,3,0,5,9,0,8,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step123811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123812⟩, True.intro⟩, True.intro⟩, step123813⟩, True.intro⟩, True.intro⟩, step123814⟩, True.intro⟩, step123815⟩, True.intro⟩
  decide +kernel

theorem step123816 : Forces 13 101 11 [1,3,0,5,0,9,8,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step123817 : Forces 13 101 11 [1,3,10,5,0,9,8,7,0,6,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step123818 : Forces 13 101 11 [1,3,0,5,10,9,8,7,0,6,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step123819 : Forces 13 101 11 [1,3,0,5,0,9,8,7,10,6,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step197462 : Forces 13 101 12 [1,3,0,5,0,9,8,7,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step197463 : Forces 13 101 12 [1,3,11,5,0,9,8,7,0,6,10,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step197464 : Forces 13 101 12 [1,3,0,5,11,9,8,7,0,6,10,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step197465 : Forces 13 101 12 [1,3,0,5,0,9,8,7,11,6,10,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step123820 : Forces 13 101 11 [1,3,0,5,0,9,8,7,0,6,10,2] [] Required := by
  refine splitGap ?_ step197462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197463⟩, True.intro⟩, step197464⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67719 : Forces 13 101 10 [1,3,0,5,0,9,8,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step123816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123817⟩, True.intro⟩, step123818⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123819⟩, True.intro⟩, step123820⟩, True.intro⟩
  decide +kernel

theorem step67720 : Forces 13 101 10 [1,3,0,5,0,0,8,7,9,6,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step67721 : Forces 13 101 10 [1,3,0,5,0,0,8,7,0,6,9,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step31888 : Forces 13 101 9 [1,3,0,5,0,0,8,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step67716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67717⟩, True.intro⟩, step67718⟩, step67719⟩, True.intro⟩, True.intro⟩, step67720⟩, True.intro⟩, step67721⟩, True.intro⟩
  decide +kernel

theorem step31889 : Forces 13 101 9 [1,3,0,5,0,0,0,7,8,6,0,2] [] Required := by
  refine priced 40 [(1,p 0x64c5a862d231682a9a239482c518828c2),(2,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x64c5a862d231682699e31482c418820c2),(1,p 0x64c5a862d231682689a314824418820c2)] ?_
  decide +kernel

theorem step67722 : Forces 13 101 10 [1,3,0,5,0,0,0,7,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step67723 : Forces 13 101 10 [1,3,9,5,0,0,0,7,0,6,8,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step67724 : Forces 13 101 10 [1,3,0,5,9,0,0,7,0,6,8,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step197466 : Forces 13 101 12 [1,3,0,5,0,9,0,7,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step197467 : Forces 13 101 12 [1,3,11,5,0,9,0,7,0,6,8,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step197468 : Forces 13 101 12 [1,3,0,5,11,9,0,7,0,6,8,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step286870 : Forces 13 101 13 [1,3,0,5,0,9,11,7,0,6,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step286871 : Forces 13 101 13 [1,3,12,5,0,9,11,7,0,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step367163 : Forces 13 101 14 [1,3,0,5,12,9,11,7,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step367164 : Forces 13 101 14 [1,3,13,5,12,9,11,7,0,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step367165 : Forces 13 101 14 [1,3,0,5,12,9,11,7,13,6,8,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step286872 : Forces 13 101 13 [1,3,0,5,12,9,11,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step367163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367165⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286873 : Forces 13 101 13 [1,3,0,5,0,9,11,7,12,6,8,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step197469 : Forces 13 101 12 [1,3,0,5,0,9,11,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step286870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286871⟩, True.intro⟩, step286872⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197470 : Forces 13 101 12 [1,3,0,5,0,9,0,7,11,6,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step123821 : Forces 13 101 11 [1,3,0,5,0,9,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step197466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197467⟩, True.intro⟩, step197468⟩, True.intro⟩, step197469⟩, True.intro⟩, step197470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67725 : Forces 13 101 10 [1,3,0,5,0,9,0,7,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step123821
  decide +kernel

theorem step67726 : Forces 13 101 10 [1,3,0,5,0,0,9,7,0,6,8,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step67727 : Forces 13 101 10 [1,3,0,5,0,0,0,7,9,6,8,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step31890 : Forces 13 101 9 [1,3,0,5,0,0,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step67722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67723⟩, True.intro⟩, step67724⟩, step67725⟩, step67726⟩, True.intro⟩, step67727⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14376 : Forces 13 101 8 [1,3,0,5,0,0,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step31884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31885⟩, True.intro⟩, step31886⟩, step31887⟩, step31888⟩, True.intro⟩, step31889⟩, True.intro⟩, step31890⟩, True.intro⟩
  decide +kernel

theorem step31891 : Forces 13 101 9 [1,3,0,5,0,0,0,0,7,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca69a239482c518828c2),(1,p 0xc98b50c5a49a689e314824418820c2),(1,p 0x64c5a89a279a29481c318818c2)] ?_
  decide +kernel

theorem step31892 : Forces 13 101 9 [1,3,8,5,0,0,0,0,7,6,0,2] [] Required := by
  refine collision 2 4 8 10 13 ?_
  decide +kernel

theorem step31893 : Forces 13 101 9 [1,3,0,5,8,0,0,0,7,6,0,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step67728 : Forces 13 101 10 [1,3,0,5,0,8,0,0,7,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step67729 : Forces 13 101 10 [1,3,9,5,0,8,0,0,7,6,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step123822 : Forces 13 101 11 [1,3,0,5,9,8,0,0,7,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step123823 : Forces 13 101 11 [1,3,10,5,9,8,0,0,7,6,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step197471 : Forces 13 101 12 [1,3,0,5,9,8,10,0,7,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step197472 : Forces 13 101 12 [1,3,11,5,9,8,10,0,7,6,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step197473 : Forces 13 101 12 [1,3,0,5,9,8,10,11,7,6,0,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step197474 : Forces 13 101 12 [1,3,0,5,9,8,10,0,7,6,11,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step123824 : Forces 13 101 11 [1,3,0,5,9,8,10,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step197471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197473⟩, True.intro⟩, True.intro⟩, step197474⟩, True.intro⟩
  decide +kernel

theorem step123825 : Forces 13 101 11 [1,3,0,5,9,8,0,10,7,6,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step197475 : Forces 13 101 12 [1,3,0,5,9,8,0,0,7,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step197476 : Forces 13 101 12 [1,3,11,5,9,8,0,0,7,6,10,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step436168 : Forces 13 101 16 [1,3,0,5,9,8,11,0,7,6,10,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step436169 : Forces 13 101 16 [1,3,15,5,9,8,11,0,7,6,10,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step436170 : Forces 13 101 16 [1,3,0,5,9,8,11,15,7,6,10,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step413191 : Forces 13 101 15 [1,3,0,5,9,8,11,0,7,6,10,2] [] Required := by
  refine splitGap ?_ step436168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436169⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367166 : Forces 13 101 14 [1,3,0,5,9,8,11,0,7,6,10,2] [] Required := by
  refine advance 3 5 ?_ step413191
  decide +kernel

theorem step286874 : Forces 13 101 13 [1,3,0,5,9,8,11,0,7,6,10,2] [] Required := by
  refine advance 8 10 ?_ step367166
  decide +kernel

theorem step197477 : Forces 13 101 12 [1,3,0,5,9,8,11,0,7,6,10,2] [] Required := by
  refine advance 10 12 ?_ step286874
  decide +kernel

theorem step197478 : Forces 13 101 12 [1,3,0,5,9,8,0,11,7,6,10,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step123826 : Forces 13 101 11 [1,3,0,5,9,8,0,0,7,6,10,2] [] Required := by
  refine splitGap ?_ step197475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197476⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197477⟩, step197478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67730 : Forces 13 101 10 [1,3,0,5,9,8,0,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step123822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123823⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123824⟩, step123825⟩, True.intro⟩, True.intro⟩, step123826⟩, True.intro⟩
  decide +kernel

theorem step67731 : Forces 13 101 10 [1,3,0,5,0,8,9,0,7,6,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step67732 : Forces 13 101 10 [1,3,0,5,0,8,0,9,7,6,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d4316918b41524e61e39482c518828c2)] ?_
  decide +kernel

theorem step123827 : Forces 13 101 11 [1,3,0,5,0,8,0,0,7,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step123828 : Forces 13 101 11 [1,3,10,5,0,8,0,0,7,6,9,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step123829 : Forces 13 101 11 [1,3,0,5,10,8,0,0,7,6,9,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step286875 : Forces 13 101 13 [1,3,0,5,0,8,10,0,7,6,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step286876 : Forces 13 101 13 [1,3,12,5,0,8,10,0,7,6,9,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step286877 : Forces 13 101 13 [1,3,0,5,12,8,10,0,7,6,9,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step286878 : Forces 13 101 13 [1,3,0,5,0,8,10,12,7,6,9,2] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step197479 : Forces 13 101 12 [1,3,0,5,0,8,10,0,7,6,9,2] [] Required := by
  refine splitGap ?_ step286875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286876⟩, True.intro⟩, step286877⟩, True.intro⟩, True.intro⟩, step286878⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123830 : Forces 13 101 11 [1,3,0,5,0,8,10,0,7,6,9,2] [] Required := by
  refine advance 10 12 ?_ step197479
  decide +kernel

theorem step123831 : Forces 13 101 11 [1,3,0,5,0,8,0,10,7,6,9,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step67733 : Forces 13 101 10 [1,3,0,5,0,8,0,0,7,6,9,2] [] Required := by
  refine splitGap ?_ step123827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123828⟩, True.intro⟩, step123829⟩, True.intro⟩, step123830⟩, step123831⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31894 : Forces 13 101 9 [1,3,0,5,0,8,0,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step67728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67729⟩, True.intro⟩, step67730⟩, True.intro⟩, step67731⟩, step67732⟩, True.intro⟩, True.intro⟩, step67733⟩, True.intro⟩
  decide +kernel

theorem step67734 : Forces 13 101 10 [1,3,0,5,0,0,8,0,7,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c9a239482c518828c2),(1,p 0x64c5a862d24c941c89e314824418820c2),(1,p 0x3262d44c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step67735 : Forces 13 101 10 [1,3,9,5,0,0,8,0,7,6,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step123832 : Forces 13 101 11 [1,3,0,5,9,0,8,0,7,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step123833 : Forces 13 101 11 [1,3,10,5,9,0,8,0,7,6,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step197480 : Forces 13 101 12 [1,3,0,5,9,10,8,0,7,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step197481 : Forces 13 101 12 [1,3,11,5,9,10,8,0,7,6,0,2] [] Required := by
  refine collision 1 4 4 6 19 ?_
  decide +kernel

theorem step197482 : Forces 13 101 12 [1,3,0,5,9,10,8,11,7,6,0,2] [] Required := by
  refine collision 3 6 7 10 24 ?_
  decide +kernel

theorem step197483 : Forces 13 101 12 [1,3,0,5,9,10,8,0,7,6,11,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step123834 : Forces 13 101 11 [1,3,0,5,9,10,8,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step197480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197481⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197482⟩, True.intro⟩, True.intro⟩, step197483⟩, True.intro⟩
  decide +kernel

theorem step123835 : Forces 13 101 11 [1,3,0,5,9,0,8,10,7,6,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step197484 : Forces 13 101 12 [1,3,0,5,9,0,8,0,7,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step197485 : Forces 13 101 12 [1,3,11,5,9,0,8,0,7,6,10,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step197486 : Forces 13 101 12 [1,3,0,5,9,11,8,0,7,6,10,2] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step197487 : Forces 13 101 12 [1,3,0,5,9,0,8,11,7,6,10,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step123836 : Forces 13 101 11 [1,3,0,5,9,0,8,0,7,6,10,2] [] Required := by
  refine splitGap ?_ step197484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197485⟩, True.intro⟩, True.intro⟩, step197486⟩, True.intro⟩, step197487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67736 : Forces 13 101 10 [1,3,0,5,9,0,8,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step123832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123833⟩, True.intro⟩, True.intro⟩, step123834⟩, True.intro⟩, step123835⟩, True.intro⟩, True.intro⟩, step123836⟩, True.intro⟩
  decide +kernel

theorem step67737 : Forces 13 101 10 [1,3,0,5,0,9,8,0,7,6,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step67738 : Forces 13 101 10 [1,3,0,5,0,0,8,9,7,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step123837 : Forces 13 101 11 [1,3,0,5,0,0,8,0,7,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step123838 : Forces 13 101 11 [1,3,10,5,0,0,8,0,7,6,9,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step123839 : Forces 13 101 11 [1,3,0,5,10,0,8,0,7,6,9,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step286879 : Forces 13 101 13 [1,3,0,5,0,10,8,0,7,6,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step286880 : Forces 13 101 13 [1,3,12,5,0,10,8,0,7,6,9,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step286881 : Forces 13 101 13 [1,3,0,5,12,10,8,0,7,6,9,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step286882 : Forces 13 101 13 [1,3,0,5,0,10,8,12,7,6,9,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step197488 : Forces 13 101 12 [1,3,0,5,0,10,8,0,7,6,9,2] [] Required := by
  refine splitGap ?_ step286879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286880⟩, True.intro⟩, step286881⟩, True.intro⟩, True.intro⟩, step286882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123840 : Forces 13 101 11 [1,3,0,5,0,10,8,0,7,6,9,2] [] Required := by
  refine advance 10 12 ?_ step197488
  decide +kernel

theorem step123841 : Forces 13 101 11 [1,3,0,5,0,0,8,10,7,6,9,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step67739 : Forces 13 101 10 [1,3,0,5,0,0,8,0,7,6,9,2] [] Required := by
  refine splitGap ?_ step123837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123838⟩, True.intro⟩, step123839⟩, step123840⟩, True.intro⟩, step123841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31895 : Forces 13 101 9 [1,3,0,5,0,0,8,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step67734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67735⟩, True.intro⟩, step67736⟩, step67737⟩, True.intro⟩, step67738⟩, True.intro⟩, True.intro⟩, step67739⟩, True.intro⟩
  decide +kernel

theorem step31896 : Forces 13 101 9 [1,3,0,5,0,0,0,8,7,6,0,2] [] Required := by
  refine priced 40 [(1,p 0x64c5a862d231682a9a239482c518828c2),(2,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x64c5a862d231682699e31482c418820c2),(1,p 0x64c5a862d231682689a314824418820c2)] ?_
  decide +kernel

theorem step31897 : Forces 13 101 9 [1,3,0,5,0,0,0,0,7,6,8,2] [] Required := by
  refine priced 10002 [(1667,p 0xaa679e314824418820c2),(1666,p 0x2279a294a)] ?_
  decide +kernel

theorem step14377 : Forces 13 101 8 [1,3,0,5,0,0,0,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step31891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31892⟩, True.intro⟩, step31893⟩, step31894⟩, step31895⟩, step31896⟩, True.intro⟩, True.intro⟩, step31897⟩, True.intro⟩
  decide +kernel

end Pure13L101
