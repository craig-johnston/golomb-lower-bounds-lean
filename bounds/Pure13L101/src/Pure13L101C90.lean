import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23124 : Forces 13 101 9 [1,2,0,5,0,0,0,6,0,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step23125 : Forces 13 101 9 [1,2,8,5,0,0,0,6,0,0,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step23126 : Forces 13 101 9 [1,2,0,5,8,0,0,6,0,0,7,4] [] Required := by
  refine priced 10002 [(175,p 0x32c9894154c8314418834618830c2),(351,p 0x32c9894154c831441882c518828c2),(527,p 0x32c96941344831439882c518828c2)] ?_
  decide +kernel

theorem step51600 : Forces 13 101 10 [1,2,0,5,0,8,0,6,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step51601 : Forces 13 101 10 [1,2,9,5,0,8,0,6,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step51602 : Forces 13 101 10 [1,2,0,5,9,8,0,6,0,0,7,4] [] Required := by
  refine priced 9997 [(476,p 0x1964c4a0a92730839441c834618830c2),(476,p 0x1964c4a0992730839439c82c518828c2),(477,p 0xa52839ce)] ?_
  decide +kernel

theorem step102584 : Forces 13 101 11 [1,2,0,5,0,8,9,6,0,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step102585 : Forces 13 101 11 [1,2,10,5,0,8,9,6,0,0,7,4] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step102586 : Forces 13 101 11 [1,2,0,5,10,8,9,6,0,0,7,4] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step255913 : Forces 13 101 13 [1,2,0,5,0,8,9,6,10,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255914 : Forces 13 101 13 [1,2,12,5,0,8,9,6,10,0,7,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step255915 : Forces 13 101 13 [1,2,0,5,12,8,9,6,10,0,7,4] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step255916 : Forces 13 101 13 [1,2,0,5,0,8,9,6,10,12,7,4] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step168518 : Forces 13 101 12 [1,2,0,5,0,8,9,6,10,0,7,4] [] Required := by
  refine splitGap ?_ step255913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255914⟩, True.intro⟩, step255915⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102587 : Forces 13 101 11 [1,2,0,5,0,8,9,6,10,0,7,4] [] Required := by
  refine advance 10 12 ?_ step168518
  decide +kernel

theorem step102588 : Forces 13 101 11 [1,2,0,5,0,8,9,6,0,10,7,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step51603 : Forces 13 101 10 [1,2,0,5,0,8,9,6,0,0,7,4] [] Required := by
  refine splitGap ?_ step102584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102585⟩, True.intro⟩, step102586⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102587⟩, step102588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102589 : Forces 13 101 11 [1,2,0,5,0,8,0,6,9,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102590 : Forces 13 101 11 [1,2,10,5,0,8,0,6,9,0,7,4] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step102591 : Forces 13 101 11 [1,2,0,5,10,8,0,6,9,0,7,4] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step255917 : Forces 13 101 13 [1,2,0,5,0,8,10,6,9,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255918 : Forces 13 101 13 [1,2,12,5,0,8,10,6,9,0,7,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step255919 : Forces 13 101 13 [1,2,0,5,12,8,10,6,9,0,7,4] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step255920 : Forces 13 101 13 [1,2,0,5,0,8,10,6,9,12,7,4] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step168519 : Forces 13 101 12 [1,2,0,5,0,8,10,6,9,0,7,4] [] Required := by
  refine splitGap ?_ step255917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255918⟩, True.intro⟩, step255919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102592 : Forces 13 101 11 [1,2,0,5,0,8,10,6,9,0,7,4] [] Required := by
  refine advance 10 12 ?_ step168519
  decide +kernel

theorem step102593 : Forces 13 101 11 [1,2,0,5,0,8,0,6,9,10,7,4] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step51604 : Forces 13 101 10 [1,2,0,5,0,8,0,6,9,0,7,4] [] Required := by
  refine splitGap ?_ step102589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102590⟩, True.intro⟩, step102591⟩, True.intro⟩, step102592⟩, True.intro⟩, True.intro⟩, step102593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102594 : Forces 13 101 11 [1,2,0,5,0,8,0,6,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102595 : Forces 13 101 11 [1,2,10,5,0,8,0,6,0,9,7,4] [] Required := by
  refine priced 10001 [(870,p 0xc96941120e61a3148),(434,p 0xa9294111ce61a2948),(2609,p 0x12948739c314a)] ?_
  decide +kernel

theorem step102596 : Forces 13 101 11 [1,2,0,5,10,8,0,6,0,9,7,4] [] Required := by
  refine priced 33 [(2,p 0x64c4a0a92730839441c834618830c2),(1,p 0x64c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step102597 : Forces 13 101 11 [1,2,0,5,0,8,10,6,0,9,7,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step102598 : Forces 13 101 11 [1,2,0,5,0,8,0,6,10,9,7,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step51605 : Forces 13 101 10 [1,2,0,5,0,8,0,6,0,9,7,4] [] Required := by
  refine splitGap ?_ step102594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102595⟩, True.intro⟩, step102596⟩, True.intro⟩, step102597⟩, True.intro⟩, step102598⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23127 : Forces 13 101 9 [1,2,0,5,0,8,0,6,0,0,7,4] [] Required := by
  refine splitGap ?_ step51600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51601⟩, True.intro⟩, step51602⟩, True.intro⟩, step51603⟩, True.intro⟩, step51604⟩, step51605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51606 : Forces 13 101 10 [1,2,0,5,0,0,8,6,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step51607 : Forces 13 101 10 [1,2,9,5,0,0,8,6,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step51608 : Forces 13 101 10 [1,2,0,5,9,0,8,6,0,0,7,4] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step102599 : Forces 13 101 11 [1,2,0,5,0,9,8,6,0,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step102600 : Forces 13 101 11 [1,2,10,5,0,9,8,6,0,0,7,4] [] Required := by
  refine collision 1 4 5 7 17 ?_
  decide +kernel

theorem step102601 : Forces 13 101 11 [1,2,0,5,10,9,8,6,0,0,7,4] [] Required := by
  refine priced 9997 [(476,p 0x32c98940a49c4a4c34618830c2),(476,p 0x32c98940949c4a4c2c518828c2),(953,p 0x5294)] ?_
  decide +kernel

theorem step255921 : Forces 13 101 13 [1,2,0,5,0,9,8,6,10,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255922 : Forces 13 101 13 [1,2,12,5,0,9,8,6,10,0,7,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step255923 : Forces 13 101 13 [1,2,0,5,12,9,8,6,10,0,7,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step255924 : Forces 13 101 13 [1,2,0,5,0,9,8,6,10,12,7,4] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step168520 : Forces 13 101 12 [1,2,0,5,0,9,8,6,10,0,7,4] [] Required := by
  refine splitGap ?_ step255921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255922⟩, True.intro⟩, step255923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102602 : Forces 13 101 11 [1,2,0,5,0,9,8,6,10,0,7,4] [] Required := by
  refine advance 10 12 ?_ step168520
  decide +kernel

theorem step102603 : Forces 13 101 11 [1,2,0,5,0,9,8,6,0,10,7,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step51609 : Forces 13 101 10 [1,2,0,5,0,9,8,6,0,0,7,4] [] Required := by
  refine splitGap ?_ step102599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102600⟩, True.intro⟩, step102601⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102602⟩, step102603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102604 : Forces 13 101 11 [1,2,0,5,0,0,8,6,9,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step102605 : Forces 13 101 11 [1,2,10,5,0,0,8,6,9,0,7,4] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step102606 : Forces 13 101 11 [1,2,0,5,10,0,8,6,9,0,7,4] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step255925 : Forces 13 101 13 [1,2,0,5,0,10,8,6,9,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255926 : Forces 13 101 13 [1,2,12,5,0,10,8,6,9,0,7,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step255927 : Forces 13 101 13 [1,2,0,5,12,10,8,6,9,0,7,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step255928 : Forces 13 101 13 [1,2,0,5,0,10,8,6,9,12,7,4] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step168521 : Forces 13 101 12 [1,2,0,5,0,10,8,6,9,0,7,4] [] Required := by
  refine splitGap ?_ step255925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255926⟩, True.intro⟩, step255927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102607 : Forces 13 101 11 [1,2,0,5,0,10,8,6,9,0,7,4] [] Required := by
  refine advance 10 12 ?_ step168521
  decide +kernel

theorem step102608 : Forces 13 101 11 [1,2,0,5,0,0,8,6,9,10,7,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step51610 : Forces 13 101 10 [1,2,0,5,0,0,8,6,9,0,7,4] [] Required := by
  refine splitGap ?_ step102604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102605⟩, True.intro⟩, step102606⟩, step102607⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102609 : Forces 13 101 11 [1,2,0,5,0,0,8,6,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step102610 : Forces 13 101 11 [1,2,10,5,0,0,8,6,0,9,7,4] [] Required := by
  refine priced 5 [(1,p 0x16a4894a079a2948),(2,p 0x1a294a)] ?_
  decide +kernel

theorem step255929 : Forces 13 101 13 [1,2,0,5,10,0,8,6,0,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step255930 : Forces 13 101 13 [1,2,12,5,10,0,8,6,0,9,7,4] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step255931 : Forces 13 101 13 [1,2,0,5,10,12,8,6,0,9,7,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step255932 : Forces 13 101 13 [1,2,0,5,10,0,8,6,12,9,7,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step168522 : Forces 13 101 12 [1,2,0,5,10,0,8,6,0,9,7,4] [] Required := by
  refine splitGap ?_ step255929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255930⟩, True.intro⟩, True.intro⟩, step255931⟩, True.intro⟩, True.intro⟩, step255932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102611 : Forces 13 101 11 [1,2,0,5,10,0,8,6,0,9,7,4] [] Required := by
  refine advance 10 12 ?_ step168522
  decide +kernel

theorem step255933 : Forces 13 101 13 [1,2,0,5,0,10,8,6,0,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step255934 : Forces 13 101 13 [1,2,12,5,0,10,8,6,0,9,7,4] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step350224 : Forces 13 101 14 [1,2,0,5,12,10,8,6,0,9,7,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350225 : Forces 13 101 14 [1,2,13,5,12,10,8,6,0,9,7,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step350226 : Forces 13 101 14 [1,2,0,5,12,10,8,6,13,9,7,4] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step255935 : Forces 13 101 13 [1,2,0,5,12,10,8,6,0,9,7,4] [] Required := by
  refine splitGap ?_ step350224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350225⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255936 : Forces 13 101 13 [1,2,0,5,0,10,8,6,12,9,7,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step168523 : Forces 13 101 12 [1,2,0,5,0,10,8,6,0,9,7,4] [] Required := by
  refine splitGap ?_ step255933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255934⟩, True.intro⟩, step255935⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255936⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102612 : Forces 13 101 11 [1,2,0,5,0,10,8,6,0,9,7,4] [] Required := by
  refine advance 10 12 ?_ step168523
  decide +kernel

theorem step102613 : Forces 13 101 11 [1,2,0,5,0,0,8,6,10,9,7,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step51611 : Forces 13 101 10 [1,2,0,5,0,0,8,6,0,9,7,4] [] Required := by
  refine splitGap ?_ step102609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102610⟩, True.intro⟩, step102611⟩, step102612⟩, True.intro⟩, True.intro⟩, step102613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23128 : Forces 13 101 9 [1,2,0,5,0,0,8,6,0,0,7,4] [] Required := by
  refine splitGap ?_ step51606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51607⟩, True.intro⟩, step51608⟩, step51609⟩, True.intro⟩, True.intro⟩, step51610⟩, step51611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51612 : Forces 13 101 10 [1,2,0,5,0,0,0,6,8,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step51613 : Forces 13 101 10 [1,2,9,5,0,0,0,6,8,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step51614 : Forces 13 101 10 [1,2,0,5,9,0,0,6,8,0,7,4] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step102614 : Forces 13 101 11 [1,2,0,5,0,9,0,6,8,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102615 : Forces 13 101 11 [1,2,10,5,0,9,0,6,8,0,7,4] [] Required := by
  refine priced 5 [(1,p 0xc96a4911ce61a2948),(2,p 0x739c294a)] ?_
  decide +kernel

theorem step102616 : Forces 13 101 11 [1,2,0,5,10,9,0,6,8,0,7,4] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step255937 : Forces 13 101 13 [1,2,0,5,0,9,10,6,8,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255938 : Forces 13 101 13 [1,2,12,5,0,9,10,6,8,0,7,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step255939 : Forces 13 101 13 [1,2,0,5,12,9,10,6,8,0,7,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step255940 : Forces 13 101 13 [1,2,0,5,0,9,10,6,8,12,7,4] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step168524 : Forces 13 101 12 [1,2,0,5,0,9,10,6,8,0,7,4] [] Required := by
  refine splitGap ?_ step255937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255938⟩, True.intro⟩, step255939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102617 : Forces 13 101 11 [1,2,0,5,0,9,10,6,8,0,7,4] [] Required := by
  refine advance 10 12 ?_ step168524
  decide +kernel

theorem step102618 : Forces 13 101 11 [1,2,0,5,0,9,0,6,8,10,7,4] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step51615 : Forces 13 101 10 [1,2,0,5,0,9,0,6,8,0,7,4] [] Required := by
  refine splitGap ?_ step102614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102615⟩, True.intro⟩, step102616⟩, True.intro⟩, step102617⟩, True.intro⟩, True.intro⟩, step102618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102619 : Forces 13 101 11 [1,2,0,5,0,0,9,6,8,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step102620 : Forces 13 101 11 [1,2,10,5,0,0,9,6,8,0,7,4] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step102621 : Forces 13 101 11 [1,2,0,5,10,0,9,6,8,0,7,4] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step255941 : Forces 13 101 13 [1,2,0,5,0,10,9,6,8,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255942 : Forces 13 101 13 [1,2,12,5,0,10,9,6,8,0,7,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step255943 : Forces 13 101 13 [1,2,0,5,12,10,9,6,8,0,7,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step255944 : Forces 13 101 13 [1,2,0,5,0,10,9,6,8,12,7,4] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step168525 : Forces 13 101 12 [1,2,0,5,0,10,9,6,8,0,7,4] [] Required := by
  refine splitGap ?_ step255941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255942⟩, True.intro⟩, step255943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102622 : Forces 13 101 11 [1,2,0,5,0,10,9,6,8,0,7,4] [] Required := by
  refine advance 10 12 ?_ step168525
  decide +kernel

theorem step102623 : Forces 13 101 11 [1,2,0,5,0,0,9,6,8,10,7,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step51616 : Forces 13 101 10 [1,2,0,5,0,0,9,6,8,0,7,4] [] Required := by
  refine splitGap ?_ step102619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102620⟩, True.intro⟩, step102621⟩, step102622⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51617 : Forces 13 101 10 [1,2,0,5,0,0,0,6,8,9,7,4] [] Required := by
  refine priced 10002 [(471,p 0x2e9a2414834518828c2),(117,p 0x2689e39482c518820c2),(118,p 0x2689e39482c418820c2),(118,p 0x2689e314824418820c2),(117,p 0x2289e314824418820c2),(353,p 0x2289a314824418820c2)] ?_
  decide +kernel

theorem step23129 : Forces 13 101 9 [1,2,0,5,0,0,0,6,8,0,7,4] [] Required := by
  refine splitGap ?_ step51612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51613⟩, True.intro⟩, step51614⟩, step51615⟩, step51616⟩, True.intro⟩, True.intro⟩, step51617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51618 : Forces 13 101 10 [1,2,0,5,0,0,0,6,0,8,7,4] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step51619 : Forces 13 101 10 [1,2,9,5,0,0,0,6,0,8,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step102624 : Forces 13 101 11 [1,2,0,5,9,0,0,6,0,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step102625 : Forces 13 101 11 [1,2,10,5,9,0,0,6,0,8,7,4] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step102626 : Forces 13 101 11 [1,2,0,5,9,10,0,6,0,8,7,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step255945 : Forces 13 101 13 [1,2,0,5,9,0,10,6,0,8,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step255946 : Forces 13 101 13 [1,2,12,5,9,0,10,6,0,8,7,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step350227 : Forces 13 101 14 [1,2,0,5,9,12,10,6,0,8,7,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350228 : Forces 13 101 14 [1,2,13,5,9,12,10,6,0,8,7,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step350229 : Forces 13 101 14 [1,2,0,5,9,12,10,6,13,8,7,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step255947 : Forces 13 101 13 [1,2,0,5,9,12,10,6,0,8,7,4] [] Required := by
  refine splitGap ?_ step350227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350229⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255948 : Forces 13 101 13 [1,2,0,5,9,0,10,6,12,8,7,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step168526 : Forces 13 101 12 [1,2,0,5,9,0,10,6,0,8,7,4] [] Required := by
  refine splitGap ?_ step255945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255946⟩, True.intro⟩, True.intro⟩, step255947⟩, True.intro⟩, True.intro⟩, step255948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102627 : Forces 13 101 11 [1,2,0,5,9,0,10,6,0,8,7,4] [] Required := by
  refine advance 10 12 ?_ step168526
  decide +kernel

theorem step102628 : Forces 13 101 11 [1,2,0,5,9,0,0,6,10,8,7,4] [] Required := by
  refine priced 9999 [(667,p 0x134c831439882c518828c2),(666,p 0x13447314318824418820c2)] ?_
  decide +kernel

theorem step51620 : Forces 13 101 10 [1,2,0,5,9,0,0,6,0,8,7,4] [] Required := by
  refine splitGap ?_ step102624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102625⟩, True.intro⟩, True.intro⟩, step102626⟩, step102627⟩, True.intro⟩, step102628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102629 : Forces 13 101 11 [1,2,0,5,0,9,0,6,0,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102630 : Forces 13 101 11 [1,2,10,5,0,9,0,6,0,8,7,4] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step102631 : Forces 13 101 11 [1,2,0,5,10,9,0,6,0,8,7,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step102632 : Forces 13 101 11 [1,2,0,5,0,9,10,6,0,8,7,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step102633 : Forces 13 101 11 [1,2,0,5,0,9,0,6,10,8,7,4] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step51621 : Forces 13 101 10 [1,2,0,5,0,9,0,6,0,8,7,4] [] Required := by
  refine splitGap ?_ step102629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102630⟩, True.intro⟩, step102631⟩, True.intro⟩, step102632⟩, True.intro⟩, step102633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51622 : Forces 13 101 10 [1,2,0,5,0,0,9,6,0,8,7,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step51623 : Forces 13 101 10 [1,2,0,5,0,0,0,6,9,8,7,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step23130 : Forces 13 101 9 [1,2,0,5,0,0,0,6,0,8,7,4] [] Required := by
  refine splitGap ?_ step51618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51619⟩, True.intro⟩, step51620⟩, step51621⟩, step51622⟩, True.intro⟩, step51623⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10700 : Forces 13 101 8 [1,2,0,5,0,0,0,6,0,0,7,4] [] Required := by
  refine splitGap ?_ step23124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23125⟩, True.intro⟩, step23126⟩, step23127⟩, step23128⟩, True.intro⟩, step23129⟩, step23130⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
