import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step21871 : Forces 13 101 9 [1,2,0,0,0,4,0,0,0,7,6,5] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step21872 : Forces 13 101 9 [1,2,8,0,0,4,0,0,0,7,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step49523 : Forces 13 101 10 [1,2,0,8,0,4,0,0,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step49524 : Forces 13 101 10 [1,2,9,8,0,4,0,0,0,7,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49525 : Forces 13 101 10 [1,2,0,8,9,4,0,0,0,7,6,5] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step49526 : Forces 13 101 10 [1,2,0,8,0,4,9,0,0,7,6,5] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step100189 : Forces 13 101 11 [1,2,0,8,0,4,0,9,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step100190 : Forces 13 101 11 [1,2,10,8,0,4,0,9,0,7,6,5] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step100191 : Forces 13 101 11 [1,2,0,8,10,4,0,9,0,7,6,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step253135 : Forces 13 101 13 [1,2,0,8,0,4,10,9,0,7,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step253136 : Forces 13 101 13 [1,2,12,8,0,4,10,9,0,7,6,5] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step432151 : Forces 13 101 16 [1,2,0,8,12,4,10,9,0,7,6,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432152 : Forces 13 101 16 [1,2,15,8,12,4,10,9,0,7,6,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step432153 : Forces 13 101 16 [1,2,0,8,12,4,10,9,15,7,6,5] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step403931 : Forces 13 101 15 [1,2,0,8,12,4,10,9,0,7,6,5] [] Required := by
  refine splitGap ?_ step432151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432153⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349061 : Forces 13 101 14 [1,2,0,8,12,4,10,9,0,7,6,5] [] Required := by
  refine advance 5 7 ?_ step403931
  decide +kernel

theorem step253137 : Forces 13 101 13 [1,2,0,8,12,4,10,9,0,7,6,5] [] Required := by
  refine advance 9 11 ?_ step349061
  decide +kernel

theorem step253138 : Forces 13 101 13 [1,2,0,8,0,4,10,9,12,7,6,5] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step165750 : Forces 13 101 12 [1,2,0,8,0,4,10,9,0,7,6,5] [] Required := by
  refine splitGap ?_ step253135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253136⟩, True.intro⟩, step253137⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100192 : Forces 13 101 11 [1,2,0,8,0,4,10,9,0,7,6,5] [] Required := by
  refine advance 10 12 ?_ step165750
  decide +kernel

theorem step100193 : Forces 13 101 11 [1,2,0,8,0,4,0,9,10,7,6,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step49527 : Forces 13 101 10 [1,2,0,8,0,4,0,9,0,7,6,5] [] Required := by
  refine splitGap ?_ step100189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100190⟩, True.intro⟩, step100191⟩, True.intro⟩, step100192⟩, True.intro⟩, step100193⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49528 : Forces 13 101 10 [1,2,0,8,0,4,0,0,9,7,6,5] [] Required := by
  refine priced 10002 [(833,p 0x5d320e61e394824418820c2),(834,p 0x55120e61e314824418820c2)] ?_
  decide +kernel

theorem step21873 : Forces 13 101 9 [1,2,0,8,0,4,0,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step49523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49524⟩, True.intro⟩, step49525⟩, True.intro⟩, step49526⟩, step49527⟩, step49528⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49529 : Forces 13 101 10 [1,2,0,0,8,4,0,0,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step49530 : Forces 13 101 10 [1,2,9,0,8,4,0,0,0,7,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step100194 : Forces 13 101 11 [1,2,0,9,8,4,0,0,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step100195 : Forces 13 101 11 [1,2,10,9,8,4,0,0,0,7,6,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step100196 : Forces 13 101 11 [1,2,0,9,8,4,10,0,0,7,6,5] [] Required := by
  refine priced 10002 [(1667,p 0x194c841c420c24418820c2),(1666,p 0x264210),(1667,p 0x4210)] ?_
  decide +kernel

theorem step100197 : Forces 13 101 11 [1,2,0,9,8,4,0,10,0,7,6,5] [] Required := by
  refine priced 9997 [(833,p 0x64c4a0a92730839441c834618830c2),(834,p 0x94a439ce)] ?_
  decide +kernel

theorem step100198 : Forces 13 101 11 [1,2,0,9,8,4,0,0,10,7,6,5] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step49531 : Forces 13 101 10 [1,2,0,9,8,4,0,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step100194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100195⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100196⟩, step100197⟩, step100198⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49532 : Forces 13 101 10 [1,2,0,0,8,4,9,0,0,7,6,5] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step100199 : Forces 13 101 11 [1,2,0,0,8,4,0,9,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step100200 : Forces 13 101 11 [1,2,10,0,8,4,0,9,0,7,6,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step100201 : Forces 13 101 11 [1,2,0,10,8,4,0,9,0,7,6,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step100202 : Forces 13 101 11 [1,2,0,0,8,4,10,9,0,7,6,5] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step100203 : Forces 13 101 11 [1,2,0,0,8,4,0,9,10,7,6,5] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step49533 : Forces 13 101 10 [1,2,0,0,8,4,0,9,0,7,6,5] [] Required := by
  refine splitGap ?_ step100199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100200⟩, step100201⟩, True.intro⟩, True.intro⟩, step100202⟩, True.intro⟩, step100203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49534 : Forces 13 101 10 [1,2,0,0,8,4,0,0,9,7,6,5] [] Required := by
  refine priced 9997 [(370,p 0x65524e610728f34618830c2),(1111,p 0x5511ce60e728d1c318818c2),(371,p 0x4cf1ce60e728d1c318818c2),(370,p 0x2678e730b1c318818c2)] ?_
  decide +kernel

theorem step21874 : Forces 13 101 9 [1,2,0,0,8,4,0,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step49529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49530⟩, step49531⟩, True.intro⟩, True.intro⟩, step49532⟩, step49533⟩, step49534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49535 : Forces 13 101 10 [1,2,0,0,0,4,8,0,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step49536 : Forces 13 101 10 [1,2,9,0,0,4,8,0,0,7,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step100204 : Forces 13 101 11 [1,2,0,9,0,4,8,0,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step100205 : Forces 13 101 11 [1,2,10,9,0,4,8,0,0,7,6,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step100206 : Forces 13 101 11 [1,2,0,9,10,4,8,0,0,7,6,5] [] Required := by
  refine priced 10002 [(1667,p 0x194c841c420c24418820c2),(1666,p 0x264210),(1667,p 0x4210)] ?_
  decide +kernel

theorem step100207 : Forces 13 101 11 [1,2,0,9,0,4,8,10,0,7,6,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step100208 : Forces 13 101 11 [1,2,0,9,0,4,8,0,10,7,6,5] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step49537 : Forces 13 101 10 [1,2,0,9,0,4,8,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step100204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100205⟩, True.intro⟩, step100206⟩, True.intro⟩, True.intro⟩, step100207⟩, step100208⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49538 : Forces 13 101 10 [1,2,0,0,9,4,8,0,0,7,6,5] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step100209 : Forces 13 101 11 [1,2,0,0,0,4,8,9,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step100210 : Forces 13 101 11 [1,2,10,0,0,4,8,9,0,7,6,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step403932 : Forces 13 101 15 [1,2,0,10,0,4,8,9,0,7,6,5] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403933 : Forces 13 101 15 [1,2,14,10,0,4,8,9,0,7,6,5] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step403934 : Forces 13 101 15 [1,2,0,10,14,4,8,9,0,7,6,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step403935 : Forces 13 101 15 [1,2,0,10,0,4,8,9,14,7,6,5] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step349062 : Forces 13 101 14 [1,2,0,10,0,4,8,9,0,7,6,5] [] Required := by
  refine splitGap ?_ step403932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403933⟩, True.intro⟩, step403934⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403935⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253139 : Forces 13 101 13 [1,2,0,10,0,4,8,9,0,7,6,5] [] Required := by
  refine advance 9 11 ?_ step349062
  decide +kernel

theorem step165751 : Forces 13 101 12 [1,2,0,10,0,4,8,9,0,7,6,5] [] Required := by
  refine advance 5 7 ?_ step253139
  decide +kernel

theorem step100211 : Forces 13 101 11 [1,2,0,10,0,4,8,9,0,7,6,5] [] Required := by
  refine advance 10 12 ?_ step165751
  decide +kernel

theorem step100212 : Forces 13 101 11 [1,2,0,0,10,4,8,9,0,7,6,5] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step100213 : Forces 13 101 11 [1,2,0,0,0,4,8,9,10,7,6,5] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step49539 : Forces 13 101 10 [1,2,0,0,0,4,8,9,0,7,6,5] [] Required := by
  refine splitGap ?_ step100209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100210⟩, step100211⟩, step100212⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100213⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49540 : Forces 13 101 10 [1,2,0,0,0,4,8,0,9,7,6,5] [] Required := by
  refine priced 9999 [(370,p 0x54941c4a0c44f24418820c2),(1111,p 0x4c941c420c3cd24418820c2),(371,p 0x4c841c420c3cb1c318818c2),(370,p 0x294a)] ?_
  decide +kernel

theorem step21875 : Forces 13 101 9 [1,2,0,0,0,4,8,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step49535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49536⟩, step49537⟩, step49538⟩, True.intro⟩, True.intro⟩, step49539⟩, step49540⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49541 : Forces 13 101 10 [1,2,0,0,0,4,0,8,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step49542 : Forces 13 101 10 [1,2,9,0,0,4,0,8,0,7,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step100214 : Forces 13 101 11 [1,2,0,9,0,4,0,8,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step100215 : Forces 13 101 11 [1,2,10,9,0,4,0,8,0,7,6,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step253140 : Forces 13 101 13 [1,2,0,9,10,4,0,8,0,7,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step253141 : Forces 13 101 13 [1,2,12,9,10,4,0,8,0,7,6,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step432154 : Forces 13 101 16 [1,2,0,9,10,4,12,8,0,7,6,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432155 : Forces 13 101 16 [1,2,15,9,10,4,12,8,0,7,6,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step432156 : Forces 13 101 16 [1,2,0,9,10,4,12,8,15,7,6,5] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step403936 : Forces 13 101 15 [1,2,0,9,10,4,12,8,0,7,6,5] [] Required := by
  refine splitGap ?_ step432154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432156⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349063 : Forces 13 101 14 [1,2,0,9,10,4,12,8,0,7,6,5] [] Required := by
  refine advance 4 6 ?_ step403936
  decide +kernel

theorem step253142 : Forces 13 101 13 [1,2,0,9,10,4,12,8,0,7,6,5] [] Required := by
  refine advance 9 11 ?_ step349063
  decide +kernel

theorem step253143 : Forces 13 101 13 [1,2,0,9,10,4,0,8,12,7,6,5] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step165752 : Forces 13 101 12 [1,2,0,9,10,4,0,8,0,7,6,5] [] Required := by
  refine splitGap ?_ step253140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253141⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253142⟩, True.intro⟩, step253143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100216 : Forces 13 101 11 [1,2,0,9,10,4,0,8,0,7,6,5] [] Required := by
  refine advance 10 12 ?_ step165752
  decide +kernel

theorem step100217 : Forces 13 101 11 [1,2,0,9,0,4,10,8,0,7,6,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step100218 : Forces 13 101 11 [1,2,0,9,0,4,0,8,10,7,6,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step49543 : Forces 13 101 10 [1,2,0,9,0,4,0,8,0,7,6,5] [] Required := by
  refine splitGap ?_ step100214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100215⟩, True.intro⟩, step100216⟩, True.intro⟩, step100217⟩, True.intro⟩, step100218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49544 : Forces 13 101 10 [1,2,0,0,9,4,0,8,0,7,6,5] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step49545 : Forces 13 101 10 [1,2,0,0,0,4,9,8,0,7,6,5] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step49546 : Forces 13 101 10 [1,2,0,0,0,4,0,8,9,7,6,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step21876 : Forces 13 101 9 [1,2,0,0,0,4,0,8,0,7,6,5] [] Required := by
  refine splitGap ?_ step49541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49542⟩, step49543⟩, step49544⟩, True.intro⟩, step49545⟩, True.intro⟩, step49546⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21877 : Forces 13 101 9 [1,2,0,0,0,4,0,0,8,7,6,5] [] Required := by
  refine priced 10 [(1,p 0xaa641cc3cd24418820c2),(1,p 0xaa239cc3cd24318818c2)] ?_
  decide +kernel

theorem step10276 : Forces 13 101 8 [1,2,0,0,0,4,0,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step21871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21872⟩, step21873⟩, step21874⟩, True.intro⟩, step21875⟩, step21876⟩, step21877⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1452 : Forces 13 101 6 [1,2,0,0,0,0,4,0,0,0,0,0] [5] Required := by
  refine priced 18 [(1,p 0xcb2cb2c92839344f2c518828c2),(1,p 0xcb2cb299283913cd24418820c2),(1,p 0xcb2ca6990838f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step1453 : Forces 13 101 6 [1,2,5,0,0,0,4,0,0,0,0,0] [] Required := by
  refine priced 9999 [(96,p 0x6596595ca41c9a278c41862083102),(385,p 0x65965954941c89e68a41852082902),(384,p 0x6596574c941c89e58841842082102),(289,p 0x6596554c841c89e58841842082102),(384,p 0x6596554c841c79a58841842082102),(1026,p 0x65955325081a294a),(353,p 0x65755321081a294a),(96,p 0xc630529421081a294a),(352,p 0x6318294a1a294a)] ?_
  decide +kernel

theorem step1454 : Forces 13 101 6 [1,2,0,5,0,0,4,0,0,0,0,0] [] Required := by
  refine priced 9998 [(58,p 0x65965964b41c9a2414834518828c2),(58,p 0x65965964b41c9a241482c518828c2),(58,p 0x6596595ca41c9a241482c518828c2),(349,p 0x6596595ca41c8a239482c518828c2),(175,p 0x65965954941c89e394824418820c2),(349,p 0x65965754941c89e314824418820c2),(174,p 0x6596574c941c89e314824418820c2),(174,p 0x6596574c841c89e314824418820c2)] ?_
  decide +kernel

theorem step1455 : Forces 13 101 6 [1,2,0,0,5,0,4,0,0,0,0,0] [] Required := by
  refine priced 10000 [(727,p 0x6596595ca41c990628f2c518828c2),(182,p 0x6596594c941c890628d2c518828c2),(485,p 0x6596554c841c78e628b1c318818c2),(61,p 0x6596534c841c78c628b1c318818c2),(60,p 0x6595494a4318c1c318818c2),(182,p 0xcae5294),(1333,p 0x325ad6)] ?_
  decide +kernel

theorem step1456 : Forces 13 101 6 [1,2,0,0,0,5,4,0,0,0,0,0] [] Required := by
  refine priced 10005 [(148,p 0x65965964b41c520c4d13c718838c2),(350,p 0x65965954941c4a0c44f24418820c2),(732,p 0x6596594c941c420c3cd24418820c2),(31,p 0x6596554c841c420c3cb1c318818c2),(215,p 0x65965544841c420c3cb1c318818c2),(31,p 0x6595d544841c420c3c91c318818c2),(123,p 0x6595d344841c420c2c91c318818c2),(31,p 0xcb2ba68908388418294a1c318818c2)] ?_
  decide +kernel

theorem step1457 : Forces 13 101 6 [1,2,0,0,0,0,4,5,0,0,0,0] [] Required := by
  refine priced 10004 [(556,p 0x65965931281693934512c518828c2),(555,p 0x65965525281293913cb24418820c2),(556,p 0x32cb2992940f34b1c318818c2)] ?_
  decide +kernel

theorem step1458 : Forces 13 101 6 [1,2,0,0,0,0,4,0,5,0,0,0] [] Required := by
  refine priced 10000 [(135,p 0x65964c524c9883954d13c718838c2),(406,p 0x65964c524b94839344f2c518828c2),(135,p 0x65964c52499283913cd24418820c2),(405,p 0x65964c52499283913cb24418820c2),(270,p 0x65964b524992838f3cb24318818c2),(135,p 0x64b5ac294a)] ?_
  decide +kernel

theorem step4104 : Forces 13 101 7 [1,2,0,0,0,0,4,0,0,5,0,0] [6] Required := by
  refine priced 18 [(1,p 0x659316a32c92839344f2c518828c2),(1,p 0x659316a3299283913cd24418820c2),(1,p 0x659316a26990838f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step4105 : Forces 13 101 7 [1,2,6,0,0,0,4,0,0,5,0,0] [] Required := by
  refine priced 10004 [(556,p 0x32c98b51964b41c9a278a41852082902),(555,p 0x32c98b5174c841c89e68841842082102),(556,p 0x32c98b51544841c79a2908)] ?_
  decide +kernel

theorem step4106 : Forces 13 101 7 [1,2,0,6,0,0,4,0,0,5,0,0] [] Required := by
  refine priced 10004 [(556,p 0x32c98b51964b41c9a239482c518828c2),(555,p 0x32c98b5174c841c89e314824418820c2),(556,p 0x32c98b51544841c79a29481c318818c2)] ?_
  decide +kernel

theorem step4107 : Forces 13 101 7 [1,2,0,0,6,0,4,0,0,5,0,0] [] Required := by
  refine priced 10004 [(556,p 0x32c98b51964b41c990628f2c518828c2),(555,p 0x32c98b5174c841c88e628d24418820c2),(556,p 0x32c98b51544841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step4108 : Forces 13 101 7 [1,2,0,0,0,6,4,0,0,5,0,0] [] Required := by
  refine priced 10004 [(556,p 0x32c98b51964b41c4a0c44f2c518828c2),(555,p 0x32c98b5174c841c420c3cd24418820c2),(556,p 0x1964c5a8aa2420e34b1c318818c2)] ?_
  decide +kernel

theorem step4109 : Forces 13 101 7 [1,2,0,0,0,0,4,6,0,5,0,0] [] Required := by
  refine priced 10003 [(556,p 0x32c98b519312814939344f2c518828c2),(555,p 0x1964c5a8b9494113cd24418820c2),(556,p 0x1964c5a8992940f34b1c318818c2),(555,p 0x325ad6)] ?_
  decide +kernel

theorem step4110 : Forces 13 101 7 [1,2,0,0,0,0,4,0,6,5,0,0] [] Required := by
  refine priced 18 [(1,p 0x32c98b50c5a4c92839344f2c518828c2),(1,p 0x32c98b50c5a499283913cd24418820c2),(1,p 0x1964c5a8990838f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step4111 : Forces 13 101 7 [1,2,0,0,0,0,4,0,0,5,6,0] [] Required := by
  refine priced 10004 [(556,p 0x326316318a32c96839344f2c518828c2),(555,p 0x326316318a2e99083913cd24418820c2),(556,p 0x326316318a2a890838f34b1c318818c2)] ?_
  decide +kernel

theorem step10277 : Forces 13 101 8 [1,2,0,0,0,0,4,0,0,5,0,6] [7] Required := by
  refine priced 18 [(1,p 0x19316a32c92839344f2c518828c2),(1,p 0x19316a3299283913cd24418820c2),(1,p 0x19316a26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step10278 : Forces 13 101 8 [1,2,7,0,0,0,4,0,0,5,0,6] [] Required := by
  refine priced 10001 [(741,p 0xc98b51954a41c8a268a41852082902),(370,p 0xc98b51754941c89e58841842082102),(926,p 0xc98b51544841c79a2108)] ?_
  decide +kernel

theorem step10279 : Forces 13 101 8 [1,2,0,7,0,0,4,0,0,5,0,6] [] Required := by
  refine priced 10000 [(667,p 0xc98b5195ca41c8a239482c518828c2),(666,p 0xc98b51754941c89e314824418820c2)] ?_
  decide +kernel

theorem step10280 : Forces 13 101 8 [1,2,0,0,7,0,4,0,0,5,0,6] [] Required := by
  refine priced 10000 [(833,p 0xc98b5195ca41c890628f2c518828c2),(834,p 0xc98b5154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step10281 : Forces 13 101 8 [1,2,0,0,0,7,4,0,0,5,0,6] [] Required := by
  refine priced 10001 [(741,p 0xc98b51954941c420c44f24418820c2),(370,p 0xc98b5194c941c420c3cd24418820c2),(370,p 0xc98b5174c841c420c3cd24418820c2),(371,p 0xc98b5154c841c420c3c91c318818c2)] ?_
  decide +kernel

theorem step10282 : Forces 13 101 8 [1,2,0,0,0,0,4,7,0,5,0,6] [] Required := by
  refine priced 10004 [(290,p 0xc98b51931281693934512c518828c2),(290,p 0xc98b5192d281493934512c518828c2),(290,p 0xc98b5192d2814939344f2c518828c2),(724,p 0x19316a12948f2c91c318818c2),(145,p 0xb5ac318c)] ?_
  decide +kernel

theorem step10283 : Forces 13 101 8 [1,2,0,0,0,0,4,0,7,5,0,6] [] Required := by
  refine priced 10000 [(115,p 0xc98b50c5a4b94839344f2c518828c2),(230,p 0xc98b50c5a4a94839344f2c518828c2),(115,p 0xc98b50c5a4a9483913cd2c518828c2),(115,p 0xc98b50c5a4a9483913cd24418820c2),(345,p 0xc98b50c5a4a9283913cd24418820c2),(344,p 0xc98b50c5a499283913cd24418820c2),(345,p 0xc98b50c5a4992838f3cb1c318818c2),(230,p 0xb5ac294a)] ?_
  decide +kernel

theorem step21878 : Forces 13 101 9 [1,2,0,0,0,0,4,0,0,5,7,6] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step21879 : Forces 13 101 9 [1,2,8,0,0,0,4,0,0,5,7,6] [] Required := by
  refine priced 10002 [(1429,p 0x194c941c89e68841842082102),(1428,p 0x1344841c6962108)] ?_
  decide +kernel

theorem step21880 : Forces 13 101 9 [1,2,0,8,0,0,4,0,0,5,7,6] [] Required := by
  refine priced 10000 [(667,p 0x195ca41c9a239482c518828c2),(333,p 0x1754941c89e314824418820c2),(333,p 0x174c841c89e314824418820c2)] ?_
  decide +kernel

theorem step21881 : Forces 13 101 9 [1,2,0,0,8,0,4,0,0,5,7,6] [] Required := by
  refine priced 10000 [(833,p 0x195ca41c890628f2c518828c2),(834,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step21882 : Forces 13 101 9 [1,2,0,0,0,8,4,0,0,5,7,6] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step21883 : Forces 13 101 9 [1,2,0,0,0,0,4,8,0,5,7,6] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step21884 : Forces 13 101 9 [1,2,0,0,0,0,4,0,8,5,7,6] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step10284 : Forces 13 101 8 [1,2,0,0,0,0,4,0,0,5,7,6] [] Required := by
  refine splitGap ?_ step21878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21879⟩, step21880⟩, step21881⟩, step21882⟩, True.intro⟩, step21883⟩, step21884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4112 : Forces 13 101 7 [1,2,0,0,0,0,4,0,0,5,0,6] [] Required := by
  refine splitGap ?_ step10277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10278⟩, step10279⟩, step10280⟩, step10281⟩, True.intro⟩, step10282⟩, step10283⟩, True.intro⟩, step10284⟩, True.intro⟩
  decide +kernel

theorem step1459 : Forces 13 101 6 [1,2,0,0,0,0,4,0,0,5,0,0] [] Required := by
  refine splitGap ?_ step4104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4105⟩, step4106⟩, step4107⟩, step4108⟩, True.intro⟩, step4109⟩, step4110⟩, True.intro⟩, step4111⟩, step4112⟩
  decide +kernel

end Pure13L101
