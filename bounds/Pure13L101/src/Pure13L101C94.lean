import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23173 : Forces 13 101 9 [1,2,0,5,0,7,0,0,0,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step23174 : Forces 13 101 9 [1,2,8,5,0,7,0,0,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step51726 : Forces 13 101 10 [1,2,0,5,8,7,0,0,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step51727 : Forces 13 101 10 [1,2,9,5,8,7,0,0,0,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step51728 : Forces 13 101 10 [1,2,0,5,8,7,9,0,0,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xcb2a928388418420a2c518828c2),(2,p 0xaa64210)] ?_
  decide +kernel

theorem step51729 : Forces 13 101 10 [1,2,0,5,8,7,0,9,0,0,6,4] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0x5494a439ce)] ?_
  decide +kernel

theorem step168610 : Forces 13 101 12 [1,2,0,5,8,7,0,0,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step168611 : Forces 13 101 12 [1,2,11,5,8,7,0,0,9,0,6,4] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step168612 : Forces 13 101 12 [1,2,0,5,8,7,11,0,9,0,6,4] [] Required := by
  refine priced 12 [(1,p 0xc98a4992907128308414420834618830c2)] ?_
  decide +kernel

theorem step168613 : Forces 13 101 12 [1,2,0,5,8,7,0,11,9,0,6,4] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step168614 : Forces 13 101 12 [1,2,0,5,8,7,0,0,9,11,6,4] [] Required := by
  refine collision 3 6 8 10 20 ?_
  decide +kernel

theorem step102784 : Forces 13 101 11 [1,2,0,5,8,7,0,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step168610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168611⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168612⟩, step168613⟩, True.intro⟩, step168614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51730 : Forces 13 101 10 [1,2,0,5,8,7,0,0,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step102784
  decide +kernel

theorem step51731 : Forces 13 101 10 [1,2,0,5,8,7,0,0,0,9,6,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step23175 : Forces 13 101 9 [1,2,0,5,8,7,0,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step51726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51727⟩, True.intro⟩, True.intro⟩, True.intro⟩, step51728⟩, step51729⟩, step51730⟩, step51731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51732 : Forces 13 101 10 [1,2,0,5,0,7,8,0,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step51733 : Forces 13 101 10 [1,2,9,5,0,7,8,0,0,0,6,4] [] Required := by
  refine priced 10 [(1,p 0x6594c941c420c3c52902946),(1,p 0x6554c941c420c3c52902946)] ?_
  decide +kernel

theorem step168615 : Forces 13 101 12 [1,2,0,5,9,7,8,0,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step168616 : Forces 13 101 12 [1,2,11,5,9,7,8,0,0,0,6,4] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step256028 : Forces 13 101 13 [1,2,0,5,9,7,8,11,0,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step256029 : Forces 13 101 13 [1,2,12,5,9,7,8,11,0,0,6,4] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step256030 : Forces 13 101 13 [1,2,0,5,9,7,8,11,12,0,6,4] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c5205a8e34618830c2),(834,p 0x5294)] ?_
  decide +kernel

theorem step350246 : Forces 13 101 14 [1,2,0,5,9,7,8,11,0,12,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350247 : Forces 13 101 14 [1,2,13,5,9,7,8,11,0,12,6,4] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step350248 : Forces 13 101 14 [1,2,0,5,9,7,8,11,13,12,6,4] [] Required := by
  refine collision 4 8 8 12 35 ?_
  decide +kernel

theorem step256031 : Forces 13 101 13 [1,2,0,5,9,7,8,11,0,12,6,4] [] Required := by
  refine splitGap ?_ step350246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350248⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168617 : Forces 13 101 12 [1,2,0,5,9,7,8,11,0,0,6,4] [] Required := by
  refine splitGap ?_ step256028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256030⟩, step256031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256032 : Forces 13 101 13 [1,2,0,5,9,7,8,0,11,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step256033 : Forces 13 101 13 [1,2,12,5,9,7,8,0,11,0,6,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step256034 : Forces 13 101 13 [1,2,0,5,9,7,8,12,11,0,6,4] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520528e34618830c2)] ?_
  decide +kernel

theorem step256035 : Forces 13 101 13 [1,2,0,5,9,7,8,0,11,12,6,4] [] Required := by
  refine collision 3 7 8 11 29 ?_
  decide +kernel

theorem step168618 : Forces 13 101 12 [1,2,0,5,9,7,8,0,11,0,6,4] [] Required := by
  refine splitGap ?_ step256032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256033⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256034⟩, True.intro⟩, step256035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168619 : Forces 13 101 12 [1,2,0,5,9,7,8,0,0,11,6,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step102785 : Forces 13 101 11 [1,2,0,5,9,7,8,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step168615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168617⟩, step168618⟩, step168619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51734 : Forces 13 101 10 [1,2,0,5,9,7,8,0,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step102785
  decide +kernel

theorem step168620 : Forces 13 101 12 [1,2,0,5,0,7,8,9,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step168621 : Forces 13 101 12 [1,2,11,5,0,7,8,9,0,0,6,4] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a0314a),(1667,p 0x94a4314a),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step256036 : Forces 13 101 13 [1,2,0,5,11,7,8,9,0,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step256037 : Forces 13 101 13 [1,2,12,5,11,7,8,9,0,0,6,4] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step350249 : Forces 13 101 14 [1,2,0,5,11,7,8,9,12,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step350250 : Forces 13 101 14 [1,2,13,5,11,7,8,9,12,0,6,4] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step350251 : Forces 13 101 14 [1,2,0,5,11,7,8,9,12,13,6,4] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step256038 : Forces 13 101 13 [1,2,0,5,11,7,8,9,12,0,6,4] [] Required := by
  refine splitGap ?_ step350249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256039 : Forces 13 101 13 [1,2,0,5,11,7,8,9,0,12,6,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step168622 : Forces 13 101 12 [1,2,0,5,11,7,8,9,0,0,6,4] [] Required := by
  refine splitGap ?_ step256036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256038⟩, step256039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256040 : Forces 13 101 13 [1,2,0,5,0,7,8,9,11,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step256041 : Forces 13 101 13 [1,2,12,5,0,7,8,9,11,0,6,4] [] Required := by
  refine collision 0 4 7 9 20 ?_
  decide +kernel

theorem step256042 : Forces 13 101 13 [1,2,0,5,12,7,8,9,11,0,6,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step350252 : Forces 13 101 14 [1,2,0,5,0,7,8,9,11,12,6,4] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step350253 : Forces 13 101 14 [1,2,13,5,0,7,8,9,11,12,6,4] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step350254 : Forces 13 101 14 [1,2,0,5,13,7,8,9,11,12,6,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step256043 : Forces 13 101 13 [1,2,0,5,0,7,8,9,11,12,6,4] [] Required := by
  refine splitGap ?_ step350252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350253⟩, True.intro⟩, step350254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168623 : Forces 13 101 12 [1,2,0,5,0,7,8,9,11,0,6,4] [] Required := by
  refine splitGap ?_ step256040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256041⟩, True.intro⟩, step256042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168624 : Forces 13 101 12 [1,2,0,5,0,7,8,9,0,11,6,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step102786 : Forces 13 101 11 [1,2,0,5,0,7,8,9,0,0,6,4] [] Required := by
  refine splitGap ?_ step168620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168621⟩, True.intro⟩, step168622⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168623⟩, step168624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51735 : Forces 13 101 10 [1,2,0,5,0,7,8,9,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step102786
  decide +kernel

theorem step168625 : Forces 13 101 12 [1,2,0,5,0,7,8,0,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step168626 : Forces 13 101 12 [1,2,11,5,0,7,8,0,9,0,6,4] [] Required := by
  refine priced 5 [(1,p 0x192d49264a0e21061e3148)] ?_
  decide +kernel

theorem step256044 : Forces 13 101 13 [1,2,0,5,11,7,8,0,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step256045 : Forces 13 101 13 [1,2,12,5,11,7,8,0,9,0,6,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step350255 : Forces 13 101 14 [1,2,0,5,11,7,8,12,9,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step350256 : Forces 13 101 14 [1,2,13,5,11,7,8,12,9,0,6,4] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step350257 : Forces 13 101 14 [1,2,0,5,11,7,8,12,9,13,6,4] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step256046 : Forces 13 101 13 [1,2,0,5,11,7,8,12,9,0,6,4] [] Required := by
  refine splitGap ?_ step350255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256047 : Forces 13 101 13 [1,2,0,5,11,7,8,0,9,12,6,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step168627 : Forces 13 101 12 [1,2,0,5,11,7,8,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step256044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256045⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256046⟩, True.intro⟩, step256047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256048 : Forces 13 101 13 [1,2,0,5,0,7,8,11,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step256049 : Forces 13 101 13 [1,2,12,5,0,7,8,11,9,0,6,4] [] Required := by
  refine collision 0 4 7 9 20 ?_
  decide +kernel

theorem step256050 : Forces 13 101 13 [1,2,0,5,12,7,8,11,9,0,6,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step350258 : Forces 13 101 14 [1,2,0,5,0,7,8,11,9,12,6,4] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step350259 : Forces 13 101 14 [1,2,13,5,0,7,8,11,9,12,6,4] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step350260 : Forces 13 101 14 [1,2,0,5,13,7,8,11,9,12,6,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step256051 : Forces 13 101 13 [1,2,0,5,0,7,8,11,9,12,6,4] [] Required := by
  refine splitGap ?_ step350258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350259⟩, True.intro⟩, step350260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168628 : Forces 13 101 12 [1,2,0,5,0,7,8,11,9,0,6,4] [] Required := by
  refine splitGap ?_ step256048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256049⟩, True.intro⟩, step256050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256052 : Forces 13 101 13 [1,2,0,5,0,7,8,0,9,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step256053 : Forces 13 101 13 [1,2,12,5,0,7,8,0,9,11,6,4] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step256054 : Forces 13 101 13 [1,2,0,5,12,7,8,0,9,11,6,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step256055 : Forces 13 101 13 [1,2,0,5,0,7,8,12,9,11,6,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step168629 : Forces 13 101 12 [1,2,0,5,0,7,8,0,9,11,6,4] [] Required := by
  refine splitGap ?_ step256052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256053⟩, True.intro⟩, step256054⟩, True.intro⟩, True.intro⟩, step256055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102787 : Forces 13 101 11 [1,2,0,5,0,7,8,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step168625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168626⟩, True.intro⟩, step168627⟩, True.intro⟩, True.intro⟩, step168628⟩, True.intro⟩, step168629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51736 : Forces 13 101 10 [1,2,0,5,0,7,8,0,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step102787
  decide +kernel

theorem step51737 : Forces 13 101 10 [1,2,0,5,0,7,8,0,0,9,6,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step23176 : Forces 13 101 9 [1,2,0,5,0,7,8,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step51732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51733⟩, True.intro⟩, step51734⟩, True.intro⟩, True.intro⟩, step51735⟩, step51736⟩, step51737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51738 : Forces 13 101 10 [1,2,0,5,0,7,0,8,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step51739 : Forces 13 101 10 [1,2,9,5,0,7,0,8,0,0,6,4] [] Required := by
  refine priced 9999 [(251,p 0x1964c4a0a92731118a40c51862882942),(171,p 0x1964c4a0992731118a40c51862882942),(251,p 0x1964a4a0990730f14a40a51852882942),(164,p 0xcb24a504c839878a520528c2944),(178,p 0x32a92941320e61e2948),(105,p 0x32a92941120e61a2948),(171,p 0xcaa4a50448398314a),(181,p 0xcaa4a50447398314a),(101,p 0xca64a50447398314a),(4,p 0x324a52447398314a),(177,p 0x2e4a52447398314a),(321,p 0x12948739c294a)] ?_
  decide +kernel

theorem step51740 : Forces 13 101 10 [1,2,0,5,9,7,0,8,0,0,6,4] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0x5494a439ce)] ?_
  decide +kernel

theorem step168630 : Forces 13 101 12 [1,2,0,5,0,7,9,8,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step168631 : Forces 13 101 12 [1,2,11,5,0,7,9,8,0,0,6,4] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step168632 : Forces 13 101 12 [1,2,0,5,11,7,9,8,0,0,6,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step256056 : Forces 13 101 13 [1,2,0,5,0,7,9,8,11,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step256057 : Forces 13 101 13 [1,2,12,5,0,7,9,8,11,0,6,4] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step256058 : Forces 13 101 13 [1,2,0,5,12,7,9,8,11,0,6,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step350261 : Forces 13 101 14 [1,2,0,5,0,7,9,8,11,12,6,4] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step350262 : Forces 13 101 14 [1,2,13,5,0,7,9,8,11,12,6,4] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step350263 : Forces 13 101 14 [1,2,0,5,13,7,9,8,11,12,6,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step256059 : Forces 13 101 13 [1,2,0,5,0,7,9,8,11,12,6,4] [] Required := by
  refine splitGap ?_ step350261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350262⟩, True.intro⟩, step350263⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168633 : Forces 13 101 12 [1,2,0,5,0,7,9,8,11,0,6,4] [] Required := by
  refine splitGap ?_ step256056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256057⟩, True.intro⟩, step256058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168634 : Forces 13 101 12 [1,2,0,5,0,7,9,8,0,11,6,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step102788 : Forces 13 101 11 [1,2,0,5,0,7,9,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step168630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168631⟩, True.intro⟩, step168632⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168633⟩, step168634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51741 : Forces 13 101 10 [1,2,0,5,0,7,9,8,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step102788
  decide +kernel

theorem step168635 : Forces 13 101 12 [1,2,0,5,0,7,0,8,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step168636 : Forces 13 101 12 [1,2,11,5,0,7,0,8,9,0,6,4] [] Required := by
  refine priced 10001 [(833,p 0xc98a48a520992730f18a40a51852882942),(834,p 0xc96a49320e61a3148)] ?_
  decide +kernel

theorem step256060 : Forces 13 101 13 [1,2,0,5,11,7,0,8,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step256061 : Forces 13 101 13 [1,2,12,5,11,7,0,8,9,0,6,4] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step256062 : Forces 13 101 13 [1,2,0,5,11,7,12,8,9,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step256063 : Forces 13 101 13 [1,2,0,5,11,7,0,8,9,12,6,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step168637 : Forces 13 101 12 [1,2,0,5,11,7,0,8,9,0,6,4] [] Required := by
  refine splitGap ?_ step256060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256061⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256062⟩, True.intro⟩, True.intro⟩, step256063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256064 : Forces 13 101 13 [1,2,0,5,0,7,11,8,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step256065 : Forces 13 101 13 [1,2,12,5,0,7,11,8,9,0,6,4] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step256066 : Forces 13 101 13 [1,2,0,5,12,7,11,8,9,0,6,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step256067 : Forces 13 101 13 [1,2,0,5,0,7,11,8,9,12,6,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step168638 : Forces 13 101 12 [1,2,0,5,0,7,11,8,9,0,6,4] [] Required := by
  refine splitGap ?_ step256064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256065⟩, True.intro⟩, step256066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168639 : Forces 13 101 12 [1,2,0,5,0,7,0,8,9,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step102789 : Forces 13 101 11 [1,2,0,5,0,7,0,8,9,0,6,4] [] Required := by
  refine splitGap ?_ step168635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168636⟩, True.intro⟩, step168637⟩, True.intro⟩, step168638⟩, True.intro⟩, True.intro⟩, step168639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51742 : Forces 13 101 10 [1,2,0,5,0,7,0,8,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step102789
  decide +kernel

theorem step168640 : Forces 13 101 12 [1,2,0,5,0,7,0,8,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step168641 : Forces 13 101 12 [1,2,11,5,0,7,0,8,0,9,6,4] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step256068 : Forces 13 101 13 [1,2,0,5,11,7,0,8,0,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step256069 : Forces 13 101 13 [1,2,12,5,11,7,0,8,0,9,6,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step256070 : Forces 13 101 13 [1,2,0,5,11,7,12,8,0,9,6,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step350264 : Forces 13 101 14 [1,2,0,5,11,7,0,8,12,9,6,4] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step350265 : Forces 13 101 14 [1,2,13,5,11,7,0,8,12,9,6,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step350266 : Forces 13 101 14 [1,2,0,5,11,7,13,8,12,9,6,4] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step256071 : Forces 13 101 13 [1,2,0,5,11,7,0,8,12,9,6,4] [] Required := by
  refine splitGap ?_ step350264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350265⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168642 : Forces 13 101 12 [1,2,0,5,11,7,0,8,0,9,6,4] [] Required := by
  refine splitGap ?_ step256068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256069⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256070⟩, True.intro⟩, step256071⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168643 : Forces 13 101 12 [1,2,0,5,0,7,11,8,0,9,6,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step168644 : Forces 13 101 12 [1,2,0,5,0,7,0,8,11,9,6,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step102790 : Forces 13 101 11 [1,2,0,5,0,7,0,8,0,9,6,4] [] Required := by
  refine splitGap ?_ step168640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168641⟩, True.intro⟩, step168642⟩, True.intro⟩, step168643⟩, True.intro⟩, step168644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51743 : Forces 13 101 10 [1,2,0,5,0,7,0,8,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step102790
  decide +kernel

theorem step23177 : Forces 13 101 9 [1,2,0,5,0,7,0,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step51738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51739⟩, True.intro⟩, step51740⟩, True.intro⟩, step51741⟩, True.intro⟩, step51742⟩, step51743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51744 : Forces 13 101 10 [1,2,0,5,0,7,0,0,8,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step51745 : Forces 13 101 10 [1,2,9,5,0,7,0,0,8,0,6,4] [] Required := by
  refine priced 3 [(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step168645 : Forces 13 101 12 [1,2,0,5,9,7,0,0,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step168646 : Forces 13 101 12 [1,2,11,5,9,7,0,0,8,0,6,4] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step256072 : Forces 13 101 13 [1,2,0,5,9,7,11,0,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step256073 : Forces 13 101 13 [1,2,12,5,9,7,11,0,8,0,6,4] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step256074 : Forces 13 101 13 [1,2,0,5,9,7,11,12,8,0,6,4] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520528e34618830c2)] ?_
  decide +kernel

theorem step256075 : Forces 13 101 13 [1,2,0,5,9,7,11,0,8,12,6,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step168647 : Forces 13 101 12 [1,2,0,5,9,7,11,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step256072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256073⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256074⟩, True.intro⟩, step256075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256076 : Forces 13 101 13 [1,2,0,5,9,7,0,11,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step256077 : Forces 13 101 13 [1,2,12,5,9,7,0,11,8,0,6,4] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step256078 : Forces 13 101 13 [1,2,0,5,9,7,12,11,8,0,6,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step350267 : Forces 13 101 14 [1,2,0,5,9,7,0,11,8,12,6,4] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step350268 : Forces 13 101 14 [1,2,13,5,9,7,0,11,8,12,6,4] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step350269 : Forces 13 101 14 [1,2,0,5,9,7,13,11,8,12,6,4] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step256079 : Forces 13 101 13 [1,2,0,5,9,7,0,11,8,12,6,4] [] Required := by
  refine splitGap ?_ step350267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350268⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168648 : Forces 13 101 12 [1,2,0,5,9,7,0,11,8,0,6,4] [] Required := by
  refine splitGap ?_ step256076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256077⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256078⟩, True.intro⟩, True.intro⟩, step256079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168649 : Forces 13 101 12 [1,2,0,5,9,7,0,0,8,11,6,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step102791 : Forces 13 101 11 [1,2,0,5,9,7,0,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step168645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168646⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168647⟩, step168648⟩, True.intro⟩, step168649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51746 : Forces 13 101 10 [1,2,0,5,9,7,0,0,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step102791
  decide +kernel

theorem step168650 : Forces 13 101 12 [1,2,0,5,0,7,9,0,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step168651 : Forces 13 101 12 [1,2,11,5,0,7,9,0,8,0,6,4] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step168652 : Forces 13 101 12 [1,2,0,5,11,7,9,0,8,0,6,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step256080 : Forces 13 101 13 [1,2,0,5,0,7,9,11,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step256081 : Forces 13 101 13 [1,2,12,5,0,7,9,11,8,0,6,4] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step256082 : Forces 13 101 13 [1,2,0,5,12,7,9,11,8,0,6,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step256083 : Forces 13 101 13 [1,2,0,5,0,7,9,11,8,12,6,4] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step168653 : Forces 13 101 12 [1,2,0,5,0,7,9,11,8,0,6,4] [] Required := by
  refine splitGap ?_ step256080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256081⟩, True.intro⟩, step256082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256084 : Forces 13 101 13 [1,2,0,5,0,7,9,0,8,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step256085 : Forces 13 101 13 [1,2,12,5,0,7,9,0,8,11,6,4] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step256086 : Forces 13 101 13 [1,2,0,5,12,7,9,0,8,11,6,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step256087 : Forces 13 101 13 [1,2,0,5,0,7,9,12,8,11,6,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step168654 : Forces 13 101 12 [1,2,0,5,0,7,9,0,8,11,6,4] [] Required := by
  refine splitGap ?_ step256084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256085⟩, True.intro⟩, step256086⟩, True.intro⟩, True.intro⟩, step256087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102792 : Forces 13 101 11 [1,2,0,5,0,7,9,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step168650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168651⟩, True.intro⟩, step168652⟩, True.intro⟩, True.intro⟩, step168653⟩, True.intro⟩, step168654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51747 : Forces 13 101 10 [1,2,0,5,0,7,9,0,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step102792
  decide +kernel

theorem step168655 : Forces 13 101 12 [1,2,0,5,0,7,0,9,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step168656 : Forces 13 101 12 [1,2,11,5,0,7,0,9,8,0,6,4] [] Required := by
  refine priced 10001 [(833,p 0xc98a48a520992730f18a40a51852882942),(834,p 0xc96a49320e61a3148)] ?_
  decide +kernel

theorem step256088 : Forces 13 101 13 [1,2,0,5,11,7,0,9,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step256089 : Forces 13 101 13 [1,2,12,5,11,7,0,9,8,0,6,4] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step350270 : Forces 13 101 14 [1,2,0,5,11,7,12,9,8,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step350271 : Forces 13 101 14 [1,2,13,5,11,7,12,9,8,0,6,4] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step350272 : Forces 13 101 14 [1,2,0,5,11,7,12,9,8,13,6,4] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step256090 : Forces 13 101 13 [1,2,0,5,11,7,12,9,8,0,6,4] [] Required := by
  refine splitGap ?_ step350270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256091 : Forces 13 101 13 [1,2,0,5,11,7,0,9,8,12,6,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step168657 : Forces 13 101 12 [1,2,0,5,11,7,0,9,8,0,6,4] [] Required := by
  refine splitGap ?_ step256088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256089⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256090⟩, True.intro⟩, True.intro⟩, step256091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256092 : Forces 13 101 13 [1,2,0,5,0,7,11,9,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step256093 : Forces 13 101 13 [1,2,12,5,0,7,11,9,8,0,6,4] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step256094 : Forces 13 101 13 [1,2,0,5,12,7,11,9,8,0,6,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step256095 : Forces 13 101 13 [1,2,0,5,0,7,11,9,8,12,6,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step168658 : Forces 13 101 12 [1,2,0,5,0,7,11,9,8,0,6,4] [] Required := by
  refine splitGap ?_ step256092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256093⟩, True.intro⟩, step256094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168659 : Forces 13 101 12 [1,2,0,5,0,7,0,9,8,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step102793 : Forces 13 101 11 [1,2,0,5,0,7,0,9,8,0,6,4] [] Required := by
  refine splitGap ?_ step168655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168656⟩, True.intro⟩, step168657⟩, True.intro⟩, step168658⟩, True.intro⟩, True.intro⟩, step168659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51748 : Forces 13 101 10 [1,2,0,5,0,7,0,9,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step102793
  decide +kernel

theorem step168660 : Forces 13 101 12 [1,2,0,5,0,7,0,0,8,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step168661 : Forces 13 101 12 [1,2,11,5,0,7,0,0,8,9,6,4] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step168662 : Forces 13 101 12 [1,2,0,5,11,7,0,0,8,9,6,4] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step256096 : Forces 13 101 13 [1,2,0,5,0,7,11,0,8,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step256097 : Forces 13 101 13 [1,2,12,5,0,7,11,0,8,9,6,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step256098 : Forces 13 101 13 [1,2,0,5,12,7,11,0,8,9,6,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step256099 : Forces 13 101 13 [1,2,0,5,0,7,11,12,8,9,6,4] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step168663 : Forces 13 101 12 [1,2,0,5,0,7,11,0,8,9,6,4] [] Required := by
  refine splitGap ?_ step256096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256097⟩, True.intro⟩, step256098⟩, True.intro⟩, True.intro⟩, step256099⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168664 : Forces 13 101 12 [1,2,0,5,0,7,0,11,8,9,6,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step102794 : Forces 13 101 11 [1,2,0,5,0,7,0,0,8,9,6,4] [] Required := by
  refine splitGap ?_ step168660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168661⟩, True.intro⟩, step168662⟩, True.intro⟩, step168663⟩, step168664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51749 : Forces 13 101 10 [1,2,0,5,0,7,0,0,8,9,6,4] [] Required := by
  refine advance 10 12 ?_ step102794
  decide +kernel

theorem step23178 : Forces 13 101 9 [1,2,0,5,0,7,0,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step51744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51745⟩, True.intro⟩, step51746⟩, True.intro⟩, step51747⟩, step51748⟩, True.intro⟩, step51749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51750 : Forces 13 101 10 [1,2,0,5,0,7,0,0,0,8,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step51751 : Forces 13 101 10 [1,2,9,5,0,7,0,0,0,8,6,4] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step51752 : Forces 13 101 10 [1,2,0,5,9,7,0,0,0,8,6,4] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step168665 : Forces 13 101 12 [1,2,0,5,0,7,9,0,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step168666 : Forces 13 101 12 [1,2,11,5,0,7,9,0,0,8,6,4] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step168667 : Forces 13 101 12 [1,2,0,5,11,7,9,0,0,8,6,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step256100 : Forces 13 101 13 [1,2,0,5,0,7,9,11,0,8,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step256101 : Forces 13 101 13 [1,2,12,5,0,7,9,11,0,8,6,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step350273 : Forces 13 101 14 [1,2,0,5,12,7,9,11,0,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350274 : Forces 13 101 14 [1,2,13,5,12,7,9,11,0,8,6,4] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step350275 : Forces 13 101 14 [1,2,0,5,12,7,9,11,13,8,6,4] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step256102 : Forces 13 101 13 [1,2,0,5,12,7,9,11,0,8,6,4] [] Required := by
  refine splitGap ?_ step350273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350274⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256103 : Forces 13 101 13 [1,2,0,5,0,7,9,11,12,8,6,4] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step168668 : Forces 13 101 12 [1,2,0,5,0,7,9,11,0,8,6,4] [] Required := by
  refine splitGap ?_ step256100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256101⟩, True.intro⟩, step256102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256104 : Forces 13 101 13 [1,2,0,5,0,7,9,0,11,8,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step256105 : Forces 13 101 13 [1,2,12,5,0,7,9,0,11,8,6,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step256106 : Forces 13 101 13 [1,2,0,5,12,7,9,0,11,8,6,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step350276 : Forces 13 101 14 [1,2,0,5,0,7,9,12,11,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step350277 : Forces 13 101 14 [1,2,13,5,0,7,9,12,11,8,6,4] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step350278 : Forces 13 101 14 [1,2,0,5,13,7,9,12,11,8,6,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step256107 : Forces 13 101 13 [1,2,0,5,0,7,9,12,11,8,6,4] [] Required := by
  refine splitGap ?_ step350276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350277⟩, True.intro⟩, step350278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168669 : Forces 13 101 12 [1,2,0,5,0,7,9,0,11,8,6,4] [] Required := by
  refine splitGap ?_ step256104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256105⟩, True.intro⟩, step256106⟩, True.intro⟩, True.intro⟩, step256107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102795 : Forces 13 101 11 [1,2,0,5,0,7,9,0,0,8,6,4] [] Required := by
  refine splitGap ?_ step168665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168666⟩, True.intro⟩, step168667⟩, True.intro⟩, True.intro⟩, step168668⟩, step168669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51753 : Forces 13 101 10 [1,2,0,5,0,7,9,0,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step102795
  decide +kernel

theorem step168670 : Forces 13 101 12 [1,2,0,5,0,7,0,9,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step168671 : Forces 13 101 12 [1,2,11,5,0,7,0,9,0,8,6,4] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step168672 : Forces 13 101 12 [1,2,0,5,11,7,0,9,0,8,6,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step168673 : Forces 13 101 12 [1,2,0,5,0,7,11,9,0,8,6,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step256108 : Forces 13 101 13 [1,2,0,5,0,7,0,9,11,8,6,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step256109 : Forces 13 101 13 [1,2,12,5,0,7,0,9,11,8,6,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step256110 : Forces 13 101 13 [1,2,0,5,12,7,0,9,11,8,6,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step256111 : Forces 13 101 13 [1,2,0,5,0,7,12,9,11,8,6,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step168674 : Forces 13 101 12 [1,2,0,5,0,7,0,9,11,8,6,4] [] Required := by
  refine splitGap ?_ step256108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256109⟩, True.intro⟩, step256110⟩, True.intro⟩, step256111⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102796 : Forces 13 101 11 [1,2,0,5,0,7,0,9,0,8,6,4] [] Required := by
  refine splitGap ?_ step168670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168671⟩, True.intro⟩, step168672⟩, True.intro⟩, step168673⟩, True.intro⟩, step168674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51754 : Forces 13 101 10 [1,2,0,5,0,7,0,9,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step102796
  decide +kernel

theorem step168675 : Forces 13 101 12 [1,2,0,5,0,7,0,0,9,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step168676 : Forces 13 101 12 [1,2,11,5,0,7,0,0,9,8,6,4] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step168677 : Forces 13 101 12 [1,2,0,5,11,7,0,0,9,8,6,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step168678 : Forces 13 101 12 [1,2,0,5,0,7,11,0,9,8,6,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step168679 : Forces 13 101 12 [1,2,0,5,0,7,0,11,9,8,6,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step102797 : Forces 13 101 11 [1,2,0,5,0,7,0,0,9,8,6,4] [] Required := by
  refine splitGap ?_ step168675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168676⟩, True.intro⟩, step168677⟩, True.intro⟩, step168678⟩, step168679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51755 : Forces 13 101 10 [1,2,0,5,0,7,0,0,9,8,6,4] [] Required := by
  refine advance 10 12 ?_ step102797
  decide +kernel

theorem step23179 : Forces 13 101 9 [1,2,0,5,0,7,0,0,0,8,6,4] [] Required := by
  refine splitGap ?_ step51750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51751⟩, True.intro⟩, step51752⟩, True.intro⟩, step51753⟩, step51754⟩, step51755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10720 : Forces 13 101 8 [1,2,0,5,0,7,0,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step23173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23174⟩, True.intro⟩, step23175⟩, True.intro⟩, step23176⟩, step23177⟩, step23178⟩, step23179⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
