import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24440 : Forces 13 101 9 [1,2,0,0,0,7,0,0,0,5,6,4] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step24441 : Forces 13 101 9 [1,2,8,0,0,7,0,0,0,5,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step54888 : Forces 13 101 10 [1,2,0,8,0,7,0,0,0,5,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step54889 : Forces 13 101 10 [1,2,9,8,0,7,0,0,0,5,6,4] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step258753 : Forces 13 101 13 [1,2,0,8,9,7,0,0,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step258754 : Forces 13 101 13 [1,2,12,8,9,7,0,0,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step351408 : Forces 13 101 14 [1,2,0,8,9,7,12,0,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step351409 : Forces 13 101 14 [1,2,13,8,9,7,12,0,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405023 : Forces 13 101 15 [1,2,0,8,9,7,12,13,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405024 : Forces 13 101 15 [1,2,14,8,9,7,12,13,0,5,6,4] [] Required := by
  refine collision 0 4 6 8 25 ?_
  decide +kernel

theorem step405025 : Forces 13 101 15 [1,2,0,8,9,7,12,13,14,5,6,4] [] Required := by
  refine collision 6 8 8 11 25 ?_
  decide +kernel

theorem step351410 : Forces 13 101 14 [1,2,0,8,9,7,12,13,0,5,6,4] [] Required := by
  refine splitGap ?_ step405023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351411 : Forces 13 101 14 [1,2,0,8,9,7,12,0,13,5,6,4] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step258755 : Forces 13 101 13 [1,2,0,8,9,7,12,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step351408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351409⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351410⟩, step351411⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351412 : Forces 13 101 14 [1,2,0,8,9,7,0,12,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step351413 : Forces 13 101 14 [1,2,13,8,9,7,0,12,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405026 : Forces 13 101 15 [1,2,0,8,9,7,13,12,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405027 : Forces 13 101 15 [1,2,14,8,9,7,13,12,0,5,6,4] [] Required := by
  refine collision 0 4 6 8 25 ?_
  decide +kernel

theorem step405028 : Forces 13 101 15 [1,2,0,8,9,7,13,12,14,5,6,4] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step351414 : Forces 13 101 14 [1,2,0,8,9,7,13,12,0,5,6,4] [] Required := by
  refine splitGap ?_ step405026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351415 : Forces 13 101 14 [1,2,0,8,9,7,0,12,13,5,6,4] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step258756 : Forces 13 101 13 [1,2,0,8,9,7,0,12,0,5,6,4] [] Required := by
  refine splitGap ?_ step351412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351413⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351414⟩, True.intro⟩, step351415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258757 : Forces 13 101 13 [1,2,0,8,9,7,0,0,12,5,6,4] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step171174 : Forces 13 101 12 [1,2,0,8,9,7,0,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step258753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258754⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258755⟩, step258756⟩, step258757⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106057 : Forces 13 101 11 [1,2,0,8,9,7,0,0,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step171174
  decide +kernel

theorem step54890 : Forces 13 101 10 [1,2,0,8,9,7,0,0,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step106057
  decide +kernel

theorem step258758 : Forces 13 101 13 [1,2,0,8,0,7,9,0,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step258759 : Forces 13 101 13 [1,2,12,8,0,7,9,0,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step351416 : Forces 13 101 14 [1,2,0,8,12,7,9,0,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step351417 : Forces 13 101 14 [1,2,13,8,12,7,9,0,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405029 : Forces 13 101 15 [1,2,0,8,12,7,9,13,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405030 : Forces 13 101 15 [1,2,14,8,12,7,9,13,0,5,6,4] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step405031 : Forces 13 101 15 [1,2,0,8,12,7,9,13,14,5,6,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step351418 : Forces 13 101 14 [1,2,0,8,12,7,9,13,0,5,6,4] [] Required := by
  refine splitGap ?_ step405029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405030⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405031⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351419 : Forces 13 101 14 [1,2,0,8,12,7,9,0,13,5,6,4] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step258760 : Forces 13 101 13 [1,2,0,8,12,7,9,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step351416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351418⟩, step351419⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351420 : Forces 13 101 14 [1,2,0,8,0,7,9,12,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step351421 : Forces 13 101 14 [1,2,13,8,0,7,9,12,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step351422 : Forces 13 101 14 [1,2,0,8,13,7,9,12,0,5,6,4] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step351423 : Forces 13 101 14 [1,2,0,8,0,7,9,12,13,5,6,4] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step258761 : Forces 13 101 13 [1,2,0,8,0,7,9,12,0,5,6,4] [] Required := by
  refine splitGap ?_ step351420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351421⟩, True.intro⟩, step351422⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258762 : Forces 13 101 13 [1,2,0,8,0,7,9,0,12,5,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x2a420e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step171175 : Forces 13 101 12 [1,2,0,8,0,7,9,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step258758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258759⟩, True.intro⟩, step258760⟩, True.intro⟩, True.intro⟩, step258761⟩, step258762⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106058 : Forces 13 101 11 [1,2,0,8,0,7,9,0,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step171175
  decide +kernel

theorem step54891 : Forces 13 101 10 [1,2,0,8,0,7,9,0,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step106058
  decide +kernel

theorem step258763 : Forces 13 101 13 [1,2,0,8,0,7,0,9,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step258764 : Forces 13 101 13 [1,2,12,8,0,7,0,9,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step351424 : Forces 13 101 14 [1,2,0,8,12,7,0,9,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step351425 : Forces 13 101 14 [1,2,13,8,12,7,0,9,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step351426 : Forces 13 101 14 [1,2,0,8,12,7,13,9,0,5,6,4] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step351427 : Forces 13 101 14 [1,2,0,8,12,7,0,9,13,5,6,4] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step258765 : Forces 13 101 13 [1,2,0,8,12,7,0,9,0,5,6,4] [] Required := by
  refine splitGap ?_ step351424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351426⟩, True.intro⟩, step351427⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351428 : Forces 13 101 14 [1,2,0,8,0,7,12,9,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step351429 : Forces 13 101 14 [1,2,13,8,0,7,12,9,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step351430 : Forces 13 101 14 [1,2,0,8,13,7,12,9,0,5,6,4] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step351431 : Forces 13 101 14 [1,2,0,8,0,7,12,9,13,5,6,4] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step258766 : Forces 13 101 13 [1,2,0,8,0,7,12,9,0,5,6,4] [] Required := by
  refine splitGap ?_ step351428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351429⟩, True.intro⟩, step351430⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351431⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258767 : Forces 13 101 13 [1,2,0,8,0,7,0,9,12,5,6,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step171176 : Forces 13 101 12 [1,2,0,8,0,7,0,9,0,5,6,4] [] Required := by
  refine splitGap ?_ step258763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258764⟩, True.intro⟩, step258765⟩, True.intro⟩, step258766⟩, True.intro⟩, step258767⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106059 : Forces 13 101 11 [1,2,0,8,0,7,0,9,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step171176
  decide +kernel

theorem step54892 : Forces 13 101 10 [1,2,0,8,0,7,0,9,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step106059
  decide +kernel

theorem step54893 : Forces 13 101 10 [1,2,0,8,0,7,0,0,9,5,6,4] [] Required := by
  refine priced 6 [(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step24442 : Forces 13 101 9 [1,2,0,8,0,7,0,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step54888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54889⟩, True.intro⟩, step54890⟩, True.intro⟩, step54891⟩, step54892⟩, step54893⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24443 : Forces 13 101 9 [1,2,0,0,8,7,0,0,0,5,6,4] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step24444 : Forces 13 101 9 [1,2,0,0,0,7,8,0,0,5,6,4] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step54894 : Forces 13 101 10 [1,2,0,0,0,7,0,8,0,5,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step54895 : Forces 13 101 10 [1,2,9,0,0,7,0,8,0,5,6,4] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step258768 : Forces 13 101 13 [1,2,0,9,0,7,0,8,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step258769 : Forces 13 101 13 [1,2,12,9,0,7,0,8,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step351432 : Forces 13 101 14 [1,2,0,9,12,7,0,8,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step351433 : Forces 13 101 14 [1,2,13,9,12,7,0,8,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step351434 : Forces 13 101 14 [1,2,0,9,12,7,13,8,0,5,6,4] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step351435 : Forces 13 101 14 [1,2,0,9,12,7,0,8,13,5,6,4] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step258770 : Forces 13 101 13 [1,2,0,9,12,7,0,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step351432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351433⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351434⟩, True.intro⟩, step351435⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351436 : Forces 13 101 14 [1,2,0,9,0,7,12,8,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step351437 : Forces 13 101 14 [1,2,13,9,0,7,12,8,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step351438 : Forces 13 101 14 [1,2,0,9,13,7,12,8,0,5,6,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step351439 : Forces 13 101 14 [1,2,0,9,0,7,12,8,13,5,6,4] [] Required := by
  refine priced 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step258771 : Forces 13 101 13 [1,2,0,9,0,7,12,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step351436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351437⟩, True.intro⟩, step351438⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258772 : Forces 13 101 13 [1,2,0,9,0,7,0,8,12,5,6,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step171177 : Forces 13 101 12 [1,2,0,9,0,7,0,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step258768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258769⟩, True.intro⟩, step258770⟩, True.intro⟩, step258771⟩, True.intro⟩, step258772⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106060 : Forces 13 101 11 [1,2,0,9,0,7,0,8,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step171177
  decide +kernel

theorem step54896 : Forces 13 101 10 [1,2,0,9,0,7,0,8,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step106060
  decide +kernel

theorem step258773 : Forces 13 101 13 [1,2,0,0,9,7,0,8,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step258774 : Forces 13 101 13 [1,2,12,0,9,7,0,8,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step351440 : Forces 13 101 14 [1,2,0,12,9,7,0,8,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step351441 : Forces 13 101 14 [1,2,13,12,9,7,0,8,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step351442 : Forces 13 101 14 [1,2,0,12,9,7,13,8,0,5,6,4] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step351443 : Forces 13 101 14 [1,2,0,12,9,7,0,8,13,5,6,4] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step258775 : Forces 13 101 13 [1,2,0,12,9,7,0,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step351440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351442⟩, True.intro⟩, step351443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351444 : Forces 13 101 14 [1,2,0,0,9,7,12,8,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step351445 : Forces 13 101 14 [1,2,13,0,9,7,12,8,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405032 : Forces 13 101 15 [1,2,0,13,9,7,12,8,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405033 : Forces 13 101 15 [1,2,14,13,9,7,12,8,0,5,6,4] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step405034 : Forces 13 101 15 [1,2,0,13,9,7,12,8,14,5,6,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step351446 : Forces 13 101 14 [1,2,0,13,9,7,12,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step405032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405033⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351447 : Forces 13 101 14 [1,2,0,0,9,7,12,8,13,5,6,4] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step258776 : Forces 13 101 13 [1,2,0,0,9,7,12,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step351444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351445⟩, step351446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351447⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258777 : Forces 13 101 13 [1,2,0,0,9,7,0,8,12,5,6,4] [] Required := by
  refine priced 3 [(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step171178 : Forces 13 101 12 [1,2,0,0,9,7,0,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step258773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258774⟩, step258775⟩, True.intro⟩, True.intro⟩, step258776⟩, True.intro⟩, step258777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106061 : Forces 13 101 11 [1,2,0,0,9,7,0,8,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step171178
  decide +kernel

theorem step54897 : Forces 13 101 10 [1,2,0,0,9,7,0,8,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step106061
  decide +kernel

theorem step258778 : Forces 13 101 13 [1,2,0,0,0,7,9,8,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step258779 : Forces 13 101 13 [1,2,12,0,0,7,9,8,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step351448 : Forces 13 101 14 [1,2,0,12,0,7,9,8,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step351449 : Forces 13 101 14 [1,2,13,12,0,7,9,8,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405035 : Forces 13 101 15 [1,2,0,12,13,7,9,8,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405036 : Forces 13 101 15 [1,2,14,12,13,7,9,8,0,5,6,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step405037 : Forces 13 101 15 [1,2,0,12,13,7,9,8,14,5,6,4] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step351450 : Forces 13 101 14 [1,2,0,12,13,7,9,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step405035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351451 : Forces 13 101 14 [1,2,0,12,0,7,9,8,13,5,6,4] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step258780 : Forces 13 101 13 [1,2,0,12,0,7,9,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step351448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351449⟩, True.intro⟩, step351450⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258781 : Forces 13 101 13 [1,2,0,0,12,7,9,8,0,5,6,4] [] Required := by
  refine priced 3 [(1,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step258782 : Forces 13 101 13 [1,2,0,0,0,7,9,8,12,5,6,4] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step171179 : Forces 13 101 12 [1,2,0,0,0,7,9,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step258778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258779⟩, step258780⟩, step258781⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106062 : Forces 13 101 11 [1,2,0,0,0,7,9,8,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step171179
  decide +kernel

theorem step54898 : Forces 13 101 10 [1,2,0,0,0,7,9,8,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step106062
  decide +kernel

theorem step54899 : Forces 13 101 10 [1,2,0,0,0,7,0,8,9,5,6,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step24445 : Forces 13 101 9 [1,2,0,0,0,7,0,8,0,5,6,4] [] Required := by
  refine splitGap ?_ step54894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54895⟩, step54896⟩, step54897⟩, True.intro⟩, step54898⟩, True.intro⟩, step54899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24446 : Forces 13 101 9 [1,2,0,0,0,7,0,0,8,5,6,4] [] Required := by
  refine priced 10000 [(417,p 0xba641cc3cd24418820c2),(833,p 0xaa641cc3cd24418820c2),(417,p 0x9a239cc3cd1c318818c2),(416,p 0x99e39cc34d1c318818c2)] ?_
  decide +kernel

theorem step11033 : Forces 13 101 8 [1,2,0,0,0,7,0,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step24440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24441⟩, step24442⟩, step24443⟩, True.intro⟩, step24444⟩, step24445⟩, step24446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24447 : Forces 13 101 9 [1,2,0,0,0,0,7,0,0,5,6,4] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step24448 : Forces 13 101 9 [1,2,8,0,0,0,7,0,0,5,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step54900 : Forces 13 101 10 [1,2,0,8,0,0,7,0,0,5,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step54901 : Forces 13 101 10 [1,2,9,8,0,0,7,0,0,5,6,4] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step258783 : Forces 13 101 13 [1,2,0,8,9,0,7,0,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step258784 : Forces 13 101 13 [1,2,12,8,9,0,7,0,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step351452 : Forces 13 101 14 [1,2,0,8,9,12,7,0,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step351453 : Forces 13 101 14 [1,2,13,8,9,12,7,0,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405038 : Forces 13 101 15 [1,2,0,8,9,12,7,13,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405039 : Forces 13 101 15 [1,2,14,8,9,12,7,13,0,5,6,4] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step405040 : Forces 13 101 15 [1,2,0,8,9,12,7,13,14,5,6,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step351454 : Forces 13 101 14 [1,2,0,8,9,12,7,13,0,5,6,4] [] Required := by
  refine splitGap ?_ step405038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405040⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351455 : Forces 13 101 14 [1,2,0,8,9,12,7,0,13,5,6,4] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step258785 : Forces 13 101 13 [1,2,0,8,9,12,7,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step351452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351454⟩, step351455⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351456 : Forces 13 101 14 [1,2,0,8,9,0,7,12,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step351457 : Forces 13 101 14 [1,2,13,8,9,0,7,12,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405041 : Forces 13 101 15 [1,2,0,8,9,13,7,12,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405042 : Forces 13 101 15 [1,2,14,8,9,13,7,12,0,5,6,4] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step405043 : Forces 13 101 15 [1,2,0,8,9,13,7,12,14,5,6,4] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step351458 : Forces 13 101 14 [1,2,0,8,9,13,7,12,0,5,6,4] [] Required := by
  refine splitGap ?_ step405041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405044 : Forces 13 101 15 [1,2,0,8,9,0,7,12,13,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step405045 : Forces 13 101 15 [1,2,14,8,9,0,7,12,13,5,6,4] [] Required := by
  refine collision 1 4 8 11 24 ?_
  decide +kernel

theorem step405046 : Forces 13 101 15 [1,2,0,8,9,14,7,12,13,5,6,4] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step351459 : Forces 13 101 14 [1,2,0,8,9,0,7,12,13,5,6,4] [] Required := by
  refine splitGap ?_ step405044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405045⟩, True.intro⟩, True.intro⟩, step405046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258786 : Forces 13 101 13 [1,2,0,8,9,0,7,12,0,5,6,4] [] Required := by
  refine splitGap ?_ step351456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351457⟩, True.intro⟩, True.intro⟩, step351458⟩, True.intro⟩, True.intro⟩, step351459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258787 : Forces 13 101 13 [1,2,0,8,9,0,7,0,12,5,6,4] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step171180 : Forces 13 101 12 [1,2,0,8,9,0,7,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step258783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258784⟩, True.intro⟩, True.intro⟩, step258785⟩, True.intro⟩, step258786⟩, step258787⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106063 : Forces 13 101 11 [1,2,0,8,9,0,7,0,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step171180
  decide +kernel

theorem step54902 : Forces 13 101 10 [1,2,0,8,9,0,7,0,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step106063
  decide +kernel

theorem step258788 : Forces 13 101 13 [1,2,0,8,0,9,7,0,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step258789 : Forces 13 101 13 [1,2,12,8,0,9,7,0,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step351460 : Forces 13 101 14 [1,2,0,8,12,9,7,0,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step351461 : Forces 13 101 14 [1,2,13,8,12,9,7,0,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step351462 : Forces 13 101 14 [1,2,0,8,12,9,7,13,0,5,6,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step351463 : Forces 13 101 14 [1,2,0,8,12,9,7,0,13,5,6,4] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step258790 : Forces 13 101 13 [1,2,0,8,12,9,7,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step351460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351462⟩, step351463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351464 : Forces 13 101 14 [1,2,0,8,0,9,7,12,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step351465 : Forces 13 101 14 [1,2,13,8,0,9,7,12,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405047 : Forces 13 101 15 [1,2,0,8,13,9,7,12,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405048 : Forces 13 101 15 [1,2,14,8,13,9,7,12,0,5,6,4] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step405049 : Forces 13 101 15 [1,2,0,8,13,9,7,12,14,5,6,4] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step351466 : Forces 13 101 14 [1,2,0,8,13,9,7,12,0,5,6,4] [] Required := by
  refine splitGap ?_ step405047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405048⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351467 : Forces 13 101 14 [1,2,0,8,0,9,7,12,13,5,6,4] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step258791 : Forces 13 101 13 [1,2,0,8,0,9,7,12,0,5,6,4] [] Required := by
  refine splitGap ?_ step351464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351465⟩, True.intro⟩, step351466⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351467⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258792 : Forces 13 101 13 [1,2,0,8,0,9,7,0,12,5,6,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step171181 : Forces 13 101 12 [1,2,0,8,0,9,7,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step258788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258789⟩, True.intro⟩, step258790⟩, True.intro⟩, True.intro⟩, step258791⟩, step258792⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106064 : Forces 13 101 11 [1,2,0,8,0,9,7,0,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step171181
  decide +kernel

theorem step54903 : Forces 13 101 10 [1,2,0,8,0,9,7,0,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step106064
  decide +kernel

theorem step258793 : Forces 13 101 13 [1,2,0,8,0,0,7,9,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step258794 : Forces 13 101 13 [1,2,12,8,0,0,7,9,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step351468 : Forces 13 101 14 [1,2,0,8,12,0,7,9,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step351469 : Forces 13 101 14 [1,2,13,8,12,0,7,9,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step351470 : Forces 13 101 14 [1,2,0,8,12,13,7,9,0,5,6,4] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step351471 : Forces 13 101 14 [1,2,0,8,12,0,7,9,13,5,6,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step258795 : Forces 13 101 13 [1,2,0,8,12,0,7,9,0,5,6,4] [] Required := by
  refine splitGap ?_ step351468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351469⟩, True.intro⟩, True.intro⟩, step351470⟩, True.intro⟩, True.intro⟩, step351471⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351472 : Forces 13 101 14 [1,2,0,8,0,12,7,9,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step351473 : Forces 13 101 14 [1,2,13,8,0,12,7,9,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405050 : Forces 13 101 15 [1,2,0,8,13,12,7,9,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405051 : Forces 13 101 15 [1,2,14,8,13,12,7,9,0,5,6,4] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step405052 : Forces 13 101 15 [1,2,0,8,13,12,7,9,14,5,6,4] [] Required := by
  refine collision 4 6 8 11 25 ?_
  decide +kernel

theorem step351474 : Forces 13 101 14 [1,2,0,8,13,12,7,9,0,5,6,4] [] Required := by
  refine splitGap ?_ step405050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405052⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351475 : Forces 13 101 14 [1,2,0,8,0,12,7,9,13,5,6,4] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step258796 : Forces 13 101 13 [1,2,0,8,0,12,7,9,0,5,6,4] [] Required := by
  refine splitGap ?_ step351472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351473⟩, True.intro⟩, step351474⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351475⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258797 : Forces 13 101 13 [1,2,0,8,0,0,7,9,12,5,6,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step171182 : Forces 13 101 12 [1,2,0,8,0,0,7,9,0,5,6,4] [] Required := by
  refine splitGap ?_ step258793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258794⟩, True.intro⟩, step258795⟩, step258796⟩, True.intro⟩, True.intro⟩, step258797⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106065 : Forces 13 101 11 [1,2,0,8,0,0,7,9,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step171182
  decide +kernel

theorem step54904 : Forces 13 101 10 [1,2,0,8,0,0,7,9,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step106065
  decide +kernel

theorem step54905 : Forces 13 101 10 [1,2,0,8,0,0,7,0,9,5,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x54941c89e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step24449 : Forces 13 101 9 [1,2,0,8,0,0,7,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step54900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54901⟩, True.intro⟩, step54902⟩, step54903⟩, True.intro⟩, step54904⟩, step54905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54906 : Forces 13 101 10 [1,2,0,0,8,0,7,0,0,5,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step54907 : Forces 13 101 10 [1,2,9,0,8,0,7,0,0,5,6,4] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step258798 : Forces 13 101 13 [1,2,0,9,8,0,7,0,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step258799 : Forces 13 101 13 [1,2,12,9,8,0,7,0,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step351476 : Forces 13 101 14 [1,2,0,9,8,12,7,0,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step351477 : Forces 13 101 14 [1,2,13,9,8,12,7,0,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step351478 : Forces 13 101 14 [1,2,0,9,8,12,7,13,0,5,6,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step405053 : Forces 13 101 15 [1,2,0,9,8,12,7,0,13,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step405054 : Forces 13 101 15 [1,2,14,9,8,12,7,0,13,5,6,4] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step405055 : Forces 13 101 15 [1,2,0,9,8,12,7,14,13,5,6,4] [] Required := by
  refine collision 4 7 7 9 27 ?_
  decide +kernel

theorem step351479 : Forces 13 101 14 [1,2,0,9,8,12,7,0,13,5,6,4] [] Required := by
  refine splitGap ?_ step405053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258800 : Forces 13 101 13 [1,2,0,9,8,12,7,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step351476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351478⟩, step351479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351480 : Forces 13 101 14 [1,2,0,9,8,0,7,12,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step351481 : Forces 13 101 14 [1,2,13,9,8,0,7,12,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405056 : Forces 13 101 15 [1,2,0,9,8,13,7,12,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405057 : Forces 13 101 15 [1,2,14,9,8,13,7,12,0,5,6,4] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step405058 : Forces 13 101 15 [1,2,0,9,8,13,7,12,14,5,6,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step351482 : Forces 13 101 14 [1,2,0,9,8,13,7,12,0,5,6,4] [] Required := by
  refine splitGap ?_ step405056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405057⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405058⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405059 : Forces 13 101 15 [1,2,0,9,8,0,7,12,13,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step405060 : Forces 13 101 15 [1,2,14,9,8,0,7,12,13,5,6,4] [] Required := by
  refine collision 1 4 7 9 25 ?_
  decide +kernel

theorem step444632 : Forces 13 101 17 [1,2,0,9,8,14,7,12,13,5,6,4] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step444633 : Forces 13 101 17 [1,2,16,9,8,14,7,12,13,5,6,4] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step432652 : Forces 13 101 16 [1,2,0,9,8,14,7,12,13,5,6,4] [] Required := by
  refine splitGap ?_ step444632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405061 : Forces 13 101 15 [1,2,0,9,8,14,7,12,13,5,6,4] [] Required := by
  refine advance 9 12 ?_ step432652
  decide +kernel

theorem step351483 : Forces 13 101 14 [1,2,0,9,8,0,7,12,13,5,6,4] [] Required := by
  refine splitGap ?_ step405059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405060⟩, True.intro⟩, True.intro⟩, step405061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258801 : Forces 13 101 13 [1,2,0,9,8,0,7,12,0,5,6,4] [] Required := by
  refine splitGap ?_ step351480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351481⟩, True.intro⟩, True.intro⟩, step351482⟩, True.intro⟩, True.intro⟩, step351483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258802 : Forces 13 101 13 [1,2,0,9,8,0,7,0,12,5,6,4] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step171183 : Forces 13 101 12 [1,2,0,9,8,0,7,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step258798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258799⟩, True.intro⟩, True.intro⟩, step258800⟩, True.intro⟩, step258801⟩, step258802⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106066 : Forces 13 101 11 [1,2,0,9,8,0,7,0,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step171183
  decide +kernel

theorem step54908 : Forces 13 101 10 [1,2,0,9,8,0,7,0,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step106066
  decide +kernel

theorem step54909 : Forces 13 101 10 [1,2,0,0,8,9,7,0,0,5,6,4] [] Required := by
  refine priced 4 [(1,p 0x2a890838b1c318818c2),(1,p 0x55121071618c6)] ?_
  decide +kernel

theorem step258803 : Forces 13 101 13 [1,2,0,0,8,0,7,9,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step258804 : Forces 13 101 13 [1,2,12,0,8,0,7,9,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step351484 : Forces 13 101 14 [1,2,0,12,8,0,7,9,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step351485 : Forces 13 101 14 [1,2,13,12,8,0,7,9,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step351486 : Forces 13 101 14 [1,2,0,12,8,13,7,9,0,5,6,4] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step351487 : Forces 13 101 14 [1,2,0,12,8,0,7,9,13,5,6,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step258805 : Forces 13 101 13 [1,2,0,12,8,0,7,9,0,5,6,4] [] Required := by
  refine splitGap ?_ step351484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351485⟩, True.intro⟩, True.intro⟩, step351486⟩, True.intro⟩, True.intro⟩, step351487⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351488 : Forces 13 101 14 [1,2,0,0,8,12,7,9,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step351489 : Forces 13 101 14 [1,2,13,0,8,12,7,9,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405062 : Forces 13 101 15 [1,2,0,13,8,12,7,9,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405063 : Forces 13 101 15 [1,2,14,13,8,12,7,9,0,5,6,4] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step405064 : Forces 13 101 15 [1,2,0,13,8,12,7,9,14,5,6,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step351490 : Forces 13 101 14 [1,2,0,13,8,12,7,9,0,5,6,4] [] Required := by
  refine splitGap ?_ step405062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405063⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405064⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351491 : Forces 13 101 14 [1,2,0,0,8,12,7,9,13,5,6,4] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step258806 : Forces 13 101 13 [1,2,0,0,8,12,7,9,0,5,6,4] [] Required := by
  refine splitGap ?_ step351488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351489⟩, step351490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351491⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258807 : Forces 13 101 13 [1,2,0,0,8,0,7,9,12,5,6,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step171184 : Forces 13 101 12 [1,2,0,0,8,0,7,9,0,5,6,4] [] Required := by
  refine splitGap ?_ step258803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258804⟩, step258805⟩, True.intro⟩, step258806⟩, True.intro⟩, True.intro⟩, step258807⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106067 : Forces 13 101 11 [1,2,0,0,8,0,7,9,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step171184
  decide +kernel

theorem step54910 : Forces 13 101 10 [1,2,0,0,8,0,7,9,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step106067
  decide +kernel

theorem step54911 : Forces 13 101 10 [1,2,0,0,8,0,7,0,9,5,6,4] [] Required := by
  refine priced 10000 [(3333,p 0x4c841c78c628b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step24450 : Forces 13 101 9 [1,2,0,0,8,0,7,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step54906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54907⟩, step54908⟩, True.intro⟩, step54909⟩, True.intro⟩, step54910⟩, step54911⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24451 : Forces 13 101 9 [1,2,0,0,0,8,7,0,0,5,6,4] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step24452 : Forces 13 101 9 [1,2,0,0,0,0,7,8,0,5,6,4] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step24453 : Forces 13 101 9 [1,2,0,0,0,0,7,0,8,5,6,4] [] Required := by
  refine priced 3 [(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step11034 : Forces 13 101 8 [1,2,0,0,0,0,7,0,0,5,6,4] [] Required := by
  refine splitGap ?_ step24447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24448⟩, step24449⟩, step24450⟩, step24451⟩, True.intro⟩, step24452⟩, step24453⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
