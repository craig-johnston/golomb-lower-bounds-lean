import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step44675 : Forces 13 101 9 [2,1,0,7,0,5,0,0,0,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step44676 : Forces 13 101 9 [2,1,8,7,0,5,0,0,0,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x32cb299273111ca40a51852882942),(1,p 0x6594d320e61e3148),(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step44677 : Forces 13 101 9 [2,1,0,7,8,5,0,0,0,0,6,4] [] Required := by
  refine priced 10002 [(606,p 0x32cb2a92730839441c834618830c2),(152,p 0x32cb2992730839439c834618830c2),(151,p 0x32ca6890730739439c824418820c2),(606,p 0x2e9a239ce),(455,p 0x5494a439ce)] ?_
  decide +kernel

theorem step92039 : Forces 13 101 10 [2,1,0,7,0,5,8,0,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step92040 : Forces 13 101 10 [2,1,9,7,0,5,8,0,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step92041 : Forces 13 101 10 [2,1,0,7,9,5,8,0,0,0,6,4] [] Required := by
  refine priced 10003 [(556,p 0x196592907128308414420834618830c2),(555,p 0x6594c941c420c24418820c2),(556,p 0xba64210)] ?_
  decide +kernel

theorem step237123 : Forces 13 101 12 [2,1,0,7,0,5,8,9,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step237124 : Forces 13 101 12 [2,1,11,7,0,5,8,9,0,0,6,4] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a0314a),(3334,p 0x94a4294a)] ?_
  decide +kernel

theorem step332631 : Forces 13 101 13 [2,1,0,7,11,5,8,9,0,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step332632 : Forces 13 101 13 [2,1,12,7,11,5,8,9,0,0,6,4] [] Required := by
  refine collision 0 4 5 8 22 ?_
  decide +kernel

theorem step332633 : Forces 13 101 13 [2,1,0,7,11,5,8,9,12,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step332634 : Forces 13 101 13 [2,1,0,7,11,5,8,9,0,12,6,4] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step237125 : Forces 13 101 12 [2,1,0,7,11,5,8,9,0,0,6,4] [] Required := by
  refine splitGap ?_ step332631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332633⟩, step332634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332635 : Forces 13 101 13 [2,1,0,7,0,5,8,9,11,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332636 : Forces 13 101 13 [2,1,12,7,0,5,8,9,11,0,6,4] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step332637 : Forces 13 101 13 [2,1,0,7,12,5,8,9,11,0,6,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step332638 : Forces 13 101 13 [2,1,0,7,0,5,8,9,11,12,6,4] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step237126 : Forces 13 101 12 [2,1,0,7,0,5,8,9,11,0,6,4] [] Required := by
  refine splitGap ?_ step332635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332636⟩, True.intro⟩, step332637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237127 : Forces 13 101 12 [2,1,0,7,0,5,8,9,0,11,6,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step155382 : Forces 13 101 11 [2,1,0,7,0,5,8,9,0,0,6,4] [] Required := by
  refine splitGap ?_ step237123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237124⟩, True.intro⟩, step237125⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237126⟩, step237127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92042 : Forces 13 101 10 [2,1,0,7,0,5,8,9,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155382
  decide +kernel

theorem step237128 : Forces 13 101 12 [2,1,0,7,0,5,8,0,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step237129 : Forces 13 101 12 [2,1,11,7,0,5,8,0,9,0,6,4] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step237130 : Forces 13 101 12 [2,1,0,7,11,5,8,0,9,0,6,4] [] Required := by
  refine priced 4998 [(128,p 0xc98a49931071683094144a083c718838c2),(513,p 0x3262924c941c420c24418820c2),(128,p 0xa5284210)] ?_
  decide +kernel

theorem step332639 : Forces 13 101 13 [2,1,0,7,0,5,8,11,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332640 : Forces 13 101 13 [2,1,12,7,0,5,8,11,9,0,6,4] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step332641 : Forces 13 101 13 [2,1,0,7,12,5,8,11,9,0,6,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step332642 : Forces 13 101 13 [2,1,0,7,0,5,8,11,9,12,6,4] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step237131 : Forces 13 101 12 [2,1,0,7,0,5,8,11,9,0,6,4] [] Required := by
  refine splitGap ?_ step332639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332640⟩, True.intro⟩, step332641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237132 : Forces 13 101 12 [2,1,0,7,0,5,8,0,9,11,6,4] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step155383 : Forces 13 101 11 [2,1,0,7,0,5,8,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step237128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237129⟩, True.intro⟩, step237130⟩, True.intro⟩, True.intro⟩, step237131⟩, True.intro⟩, step237132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92043 : Forces 13 101 10 [2,1,0,7,0,5,8,0,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155383
  decide +kernel

theorem step237133 : Forces 13 101 12 [2,1,0,7,0,5,8,0,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step237134 : Forces 13 101 12 [2,1,11,7,0,5,8,0,0,9,6,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step332643 : Forces 13 101 13 [2,1,0,7,11,5,8,0,0,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step332644 : Forces 13 101 13 [2,1,12,7,11,5,8,0,0,9,6,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step428992 : Forces 13 101 15 [2,1,0,7,11,5,8,12,0,9,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step428993 : Forces 13 101 15 [2,1,14,7,11,5,8,12,0,9,6,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step428994 : Forces 13 101 15 [2,1,0,7,11,5,8,12,14,9,6,4] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step395760 : Forces 13 101 14 [2,1,0,7,11,5,8,12,0,9,6,4] [] Required := by
  refine splitGap ?_ step428992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332645 : Forces 13 101 13 [2,1,0,7,11,5,8,12,0,9,6,4] [] Required := by
  refine advance 5 7 ?_ step395760
  decide +kernel

theorem step332646 : Forces 13 101 13 [2,1,0,7,11,5,8,0,12,9,6,4] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step237135 : Forces 13 101 12 [2,1,0,7,11,5,8,0,0,9,6,4] [] Required := by
  refine splitGap ?_ step332643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332645⟩, step332646⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237136 : Forces 13 101 12 [2,1,0,7,0,5,8,11,0,9,6,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step237137 : Forces 13 101 12 [2,1,0,7,0,5,8,0,11,9,6,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step155384 : Forces 13 101 11 [2,1,0,7,0,5,8,0,0,9,6,4] [] Required := by
  refine splitGap ?_ step237133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237134⟩, True.intro⟩, step237135⟩, True.intro⟩, True.intro⟩, step237136⟩, step237137⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92044 : Forces 13 101 10 [2,1,0,7,0,5,8,0,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step155384
  decide +kernel

theorem step44678 : Forces 13 101 9 [2,1,0,7,0,5,8,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step92039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92040⟩, True.intro⟩, step92041⟩, True.intro⟩, True.intro⟩, step92042⟩, step92043⟩, step92044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92045 : Forces 13 101 10 [2,1,0,7,0,5,0,8,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step92046 : Forces 13 101 10 [2,1,9,7,0,5,0,8,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step92047 : Forces 13 101 10 [2,1,0,7,9,5,0,8,0,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0x1964c4a0b94730939441c834618830c2),(555,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step237138 : Forces 13 101 12 [2,1,0,7,0,5,9,8,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step237139 : Forces 13 101 12 [2,1,11,7,0,5,9,8,0,0,6,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step237140 : Forces 13 101 12 [2,1,0,7,11,5,9,8,0,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0x659312816938a4984a4a34618830c2),(555,p 0x32c98940a49c4a4c34618830c2)] ?_
  decide +kernel

theorem step332647 : Forces 13 101 13 [2,1,0,7,0,5,9,8,11,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332648 : Forces 13 101 13 [2,1,12,7,0,5,9,8,11,0,6,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step332649 : Forces 13 101 13 [2,1,0,7,12,5,9,8,11,0,6,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step332650 : Forces 13 101 13 [2,1,0,7,0,5,9,8,11,12,6,4] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step237141 : Forces 13 101 12 [2,1,0,7,0,5,9,8,11,0,6,4] [] Required := by
  refine splitGap ?_ step332647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332648⟩, True.intro⟩, step332649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237142 : Forces 13 101 12 [2,1,0,7,0,5,9,8,0,11,6,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step155385 : Forces 13 101 11 [2,1,0,7,0,5,9,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step237138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237139⟩, True.intro⟩, step237140⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237141⟩, step237142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92048 : Forces 13 101 10 [2,1,0,7,0,5,9,8,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155385
  decide +kernel

theorem step237143 : Forces 13 101 12 [2,1,0,7,0,5,0,8,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step237144 : Forces 13 101 12 [2,1,11,7,0,5,0,8,9,0,6,4] [] Required := by
  refine priced 9998 [(769,p 0xc98a48b520992730f18a40a51852882942),(769,p 0xc96a49320e61a3148),(770,p 0x739c294a)] ?_
  decide +kernel

theorem step237145 : Forces 13 101 12 [2,1,0,7,11,5,0,8,9,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0xc98a48c520b94730939441c834618830c2),(555,p 0xc98a48c520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step332651 : Forces 13 101 13 [2,1,0,7,0,5,11,8,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332652 : Forces 13 101 13 [2,1,12,7,0,5,11,8,9,0,6,4] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step332653 : Forces 13 101 13 [2,1,0,7,12,5,11,8,9,0,6,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step332654 : Forces 13 101 13 [2,1,0,7,0,5,11,8,9,12,6,4] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step237146 : Forces 13 101 12 [2,1,0,7,0,5,11,8,9,0,6,4] [] Required := by
  refine splitGap ?_ step332651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332652⟩, True.intro⟩, step332653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237147 : Forces 13 101 12 [2,1,0,7,0,5,0,8,9,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step155386 : Forces 13 101 11 [2,1,0,7,0,5,0,8,9,0,6,4] [] Required := by
  refine splitGap ?_ step237143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237144⟩, True.intro⟩, step237145⟩, True.intro⟩, step237146⟩, True.intro⟩, True.intro⟩, step237147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92049 : Forces 13 101 10 [2,1,0,7,0,5,0,8,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155386
  decide +kernel

theorem step237148 : Forces 13 101 12 [2,1,0,7,0,5,0,8,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step237149 : Forces 13 101 12 [2,1,11,7,0,5,0,8,0,9,6,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step332655 : Forces 13 101 13 [2,1,0,7,11,5,0,8,0,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step332656 : Forces 13 101 13 [2,1,12,7,11,5,0,8,0,9,6,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step395761 : Forces 13 101 14 [2,1,0,7,11,5,12,8,0,9,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step395762 : Forces 13 101 14 [2,1,13,7,11,5,12,8,0,9,6,4] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step395763 : Forces 13 101 14 [2,1,0,7,11,5,12,8,13,9,6,4] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step332657 : Forces 13 101 13 [2,1,0,7,11,5,12,8,0,9,6,4] [] Required := by
  refine splitGap ?_ step395761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395763⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395764 : Forces 13 101 14 [2,1,0,7,11,5,0,8,12,9,6,4] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step395765 : Forces 13 101 14 [2,1,13,7,11,5,0,8,12,9,6,4] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step395766 : Forces 13 101 14 [2,1,0,7,11,5,13,8,12,9,6,4] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step332658 : Forces 13 101 13 [2,1,0,7,11,5,0,8,12,9,6,4] [] Required := by
  refine splitGap ?_ step395764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395765⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237150 : Forces 13 101 12 [2,1,0,7,11,5,0,8,0,9,6,4] [] Required := by
  refine splitGap ?_ step332655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332656⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332657⟩, True.intro⟩, step332658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237151 : Forces 13 101 12 [2,1,0,7,0,5,11,8,0,9,6,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step237152 : Forces 13 101 12 [2,1,0,7,0,5,0,8,11,9,6,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step155387 : Forces 13 101 11 [2,1,0,7,0,5,0,8,0,9,6,4] [] Required := by
  refine splitGap ?_ step237148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237149⟩, True.intro⟩, step237150⟩, True.intro⟩, step237151⟩, True.intro⟩, step237152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92050 : Forces 13 101 10 [2,1,0,7,0,5,0,8,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step155387
  decide +kernel

theorem step44679 : Forces 13 101 9 [2,1,0,7,0,5,0,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step92045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92046⟩, True.intro⟩, step92047⟩, True.intro⟩, step92048⟩, True.intro⟩, step92049⟩, step92050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92051 : Forces 13 101 10 [2,1,0,7,0,5,0,0,8,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step92052 : Forces 13 101 10 [2,1,9,7,0,5,0,0,8,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237153 : Forces 13 101 12 [2,1,0,7,9,5,0,0,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step237154 : Forces 13 101 12 [2,1,11,7,9,5,0,0,8,0,6,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step237155 : Forces 13 101 12 [2,1,0,7,9,5,11,0,8,0,6,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step237156 : Forces 13 101 12 [2,1,0,7,9,5,0,11,8,0,6,4] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520b92730939441c834618830c2),(416,p 0xc98a48c520a92730939439c834618830c2)] ?_
  decide +kernel

theorem step237157 : Forces 13 101 12 [2,1,0,7,9,5,0,0,8,11,6,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step155388 : Forces 13 101 11 [2,1,0,7,9,5,0,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step237153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237154⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237155⟩, step237156⟩, True.intro⟩, step237157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92053 : Forces 13 101 10 [2,1,0,7,9,5,0,0,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155388
  decide +kernel

theorem step237158 : Forces 13 101 12 [2,1,0,7,0,5,9,0,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step237159 : Forces 13 101 12 [2,1,11,7,0,5,9,0,8,0,6,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step332659 : Forces 13 101 13 [2,1,0,7,11,5,9,0,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step332660 : Forces 13 101 13 [2,1,12,7,11,5,9,0,8,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step332661 : Forces 13 101 13 [2,1,0,7,11,5,9,12,8,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step332662 : Forces 13 101 13 [2,1,0,7,11,5,9,0,8,12,6,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step237160 : Forces 13 101 12 [2,1,0,7,11,5,9,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step332659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332661⟩, True.intro⟩, step332662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332663 : Forces 13 101 13 [2,1,0,7,0,5,9,11,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332664 : Forces 13 101 13 [2,1,12,7,0,5,9,11,8,0,6,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step332665 : Forces 13 101 13 [2,1,0,7,12,5,9,11,8,0,6,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step332666 : Forces 13 101 13 [2,1,0,7,0,5,9,11,8,12,6,4] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step237161 : Forces 13 101 12 [2,1,0,7,0,5,9,11,8,0,6,4] [] Required := by
  refine splitGap ?_ step332663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332664⟩, True.intro⟩, step332665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237162 : Forces 13 101 12 [2,1,0,7,0,5,9,0,8,11,6,4] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step155389 : Forces 13 101 11 [2,1,0,7,0,5,9,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step237158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237159⟩, True.intro⟩, step237160⟩, True.intro⟩, True.intro⟩, step237161⟩, True.intro⟩, step237162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92054 : Forces 13 101 10 [2,1,0,7,0,5,9,0,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155389
  decide +kernel

theorem step237163 : Forces 13 101 12 [2,1,0,7,0,5,0,9,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step237164 : Forces 13 101 12 [2,1,11,7,0,5,0,9,8,0,6,4] [] Required := by
  refine priced 9998 [(769,p 0xc98a48b520992730f18a40a51852882942),(769,p 0xc96a49320e61a3148),(770,p 0x739c294a)] ?_
  decide +kernel

theorem step332667 : Forces 13 101 13 [2,1,0,7,11,5,0,9,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step332668 : Forces 13 101 13 [2,1,12,7,11,5,0,9,8,0,6,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step332669 : Forces 13 101 13 [2,1,0,7,11,5,12,9,8,0,6,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step332670 : Forces 13 101 13 [2,1,0,7,11,5,0,9,8,12,6,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step237165 : Forces 13 101 12 [2,1,0,7,11,5,0,9,8,0,6,4] [] Required := by
  refine splitGap ?_ step332667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332669⟩, True.intro⟩, True.intro⟩, step332670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332671 : Forces 13 101 13 [2,1,0,7,0,5,11,9,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332672 : Forces 13 101 13 [2,1,12,7,0,5,11,9,8,0,6,4] [] Required := by
  refine collision 1 4 6 8 20 ?_
  decide +kernel

theorem step332673 : Forces 13 101 13 [2,1,0,7,12,5,11,9,8,0,6,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step332674 : Forces 13 101 13 [2,1,0,7,0,5,11,9,8,12,6,4] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step237166 : Forces 13 101 12 [2,1,0,7,0,5,11,9,8,0,6,4] [] Required := by
  refine splitGap ?_ step332671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332672⟩, True.intro⟩, step332673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237167 : Forces 13 101 12 [2,1,0,7,0,5,0,9,8,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step155390 : Forces 13 101 11 [2,1,0,7,0,5,0,9,8,0,6,4] [] Required := by
  refine splitGap ?_ step237163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237164⟩, True.intro⟩, step237165⟩, True.intro⟩, step237166⟩, True.intro⟩, True.intro⟩, step237167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92055 : Forces 13 101 10 [2,1,0,7,0,5,0,9,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155390
  decide +kernel

theorem step92056 : Forces 13 101 10 [2,1,0,7,0,5,0,0,8,9,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x55320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step44680 : Forces 13 101 9 [2,1,0,7,0,5,0,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step92051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92052⟩, True.intro⟩, step92053⟩, True.intro⟩, step92054⟩, step92055⟩, True.intro⟩, step92056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92057 : Forces 13 101 10 [2,1,0,7,0,5,0,0,0,8,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step92058 : Forces 13 101 10 [2,1,9,7,0,5,0,0,0,8,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step92059 : Forces 13 101 10 [2,1,0,7,9,5,0,0,0,8,6,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step92060 : Forces 13 101 10 [2,1,0,7,0,5,9,0,0,8,6,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step237168 : Forces 13 101 12 [2,1,0,7,0,5,0,9,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step237169 : Forces 13 101 12 [2,1,11,7,0,5,0,9,0,8,6,4] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step237170 : Forces 13 101 12 [2,1,0,7,11,5,0,9,0,8,6,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step332675 : Forces 13 101 13 [2,1,0,7,0,5,11,9,0,8,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332676 : Forces 13 101 13 [2,1,12,7,0,5,11,9,0,8,6,4] [] Required := by
  refine collision 1 4 6 8 20 ?_
  decide +kernel

theorem step395767 : Forces 13 101 14 [2,1,0,7,12,5,11,9,0,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step395768 : Forces 13 101 14 [2,1,13,7,12,5,11,9,0,8,6,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step443217 : Forces 13 101 16 [2,1,0,7,12,5,11,9,13,8,6,4] [15] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step443218 : Forces 13 101 16 [2,1,15,7,12,5,11,9,13,8,6,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step428995 : Forces 13 101 15 [2,1,0,7,12,5,11,9,13,8,6,4] [] Required := by
  refine splitGap ?_ step443217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395769 : Forces 13 101 14 [2,1,0,7,12,5,11,9,13,8,6,4] [] Required := by
  refine advance 9 11 ?_ step428995
  decide +kernel

theorem step332677 : Forces 13 101 13 [2,1,0,7,12,5,11,9,0,8,6,4] [] Required := by
  refine splitGap ?_ step395767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395768⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332678 : Forces 13 101 13 [2,1,0,7,0,5,11,9,12,8,6,4] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step237171 : Forces 13 101 12 [2,1,0,7,0,5,11,9,0,8,6,4] [] Required := by
  refine splitGap ?_ step332675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332676⟩, True.intro⟩, step332677⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237172 : Forces 13 101 12 [2,1,0,7,0,5,0,9,11,8,6,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step155391 : Forces 13 101 11 [2,1,0,7,0,5,0,9,0,8,6,4] [] Required := by
  refine splitGap ?_ step237168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237169⟩, True.intro⟩, step237170⟩, True.intro⟩, step237171⟩, True.intro⟩, step237172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92061 : Forces 13 101 10 [2,1,0,7,0,5,0,9,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step155391
  decide +kernel

theorem step92062 : Forces 13 101 10 [2,1,0,7,0,5,0,0,9,8,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x55320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step44681 : Forces 13 101 9 [2,1,0,7,0,5,0,0,0,8,6,4] [] Required := by
  refine splitGap ?_ step92057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92058⟩, True.intro⟩, step92059⟩, True.intro⟩, step92060⟩, step92061⟩, step92062⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19842 : Forces 13 101 8 [2,1,0,7,0,5,0,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step44675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44676⟩, True.intro⟩, step44677⟩, True.intro⟩, step44678⟩, step44679⟩, step44680⟩, step44681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44682 : Forces 13 101 9 [2,1,0,0,7,5,0,0,0,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step44683 : Forces 13 101 9 [2,1,8,0,7,5,0,0,0,0,6,4] [] Required := by
  refine priced 9999 [(588,p 0x32cb2990730839468c41862083102),(883,p 0x174d13c73982108),(2058,p 0x154d13c73982108),(883,p 0xaa64210)] ?_
  decide +kernel

theorem step44684 : Forces 13 101 9 [2,1,0,8,7,5,0,0,0,0,6,4] [] Required := by
  refine priced 10002 [(606,p 0x32cb2a92730839441c834618830c2),(152,p 0x32cb2992730839439c834618830c2),(151,p 0x32ca6890730739439c824418820c2),(606,p 0x2e9a239ce),(455,p 0x5494a439ce)] ?_
  decide +kernel

theorem step92063 : Forces 13 101 10 [2,1,0,0,7,5,8,0,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step92064 : Forces 13 101 10 [2,1,9,0,7,5,8,0,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step92065 : Forces 13 101 10 [2,1,0,9,7,5,8,0,0,0,6,4] [] Required := by
  refine priced 9999 [(333,p 0x196592907128309414420834618830c2),(667,p 0xcb2a928388418420a2c518828c2),(1000,p 0xba64210)] ?_
  decide +kernel

theorem step92066 : Forces 13 101 10 [2,1,0,0,7,5,8,9,0,0,6,4] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e252612929134618830c2),(555,p 0x32a92940b1c318818c2),(556,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step237173 : Forces 13 101 12 [2,1,0,0,7,5,8,0,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step237174 : Forces 13 101 12 [2,1,11,0,7,5,8,0,9,0,6,4] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step237175 : Forces 13 101 12 [2,1,0,11,7,5,8,0,9,0,6,4] [] Required := by
  refine priced 9997 [(476,p 0xc98a4992907128309414420834618830c2),(476,p 0x64c524a928389418420a2c518828c2),(1905,p 0x5294)] ?_
  decide +kernel

theorem step237176 : Forces 13 101 12 [2,1,0,0,7,5,8,11,9,0,6,4] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step237177 : Forces 13 101 12 [2,1,0,0,7,5,8,0,9,11,6,4] [] Required := by
  refine collision 4 7 8 10 20 ?_
  decide +kernel

theorem step155392 : Forces 13 101 11 [2,1,0,0,7,5,8,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step237173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237174⟩, step237175⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237176⟩, True.intro⟩, step237177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92067 : Forces 13 101 10 [2,1,0,0,7,5,8,0,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155392
  decide +kernel

theorem step92068 : Forces 13 101 10 [2,1,0,0,7,5,8,0,0,9,6,4] [] Required := by
  refine priced 10000 [(1667,p 0x5d3210710830d1c318818c2),(1666,p 0x2a890838b1c318818c2)] ?_
  decide +kernel

theorem step44685 : Forces 13 101 9 [2,1,0,0,7,5,8,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step92063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92064⟩, step92065⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92066⟩, step92067⟩, step92068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92069 : Forces 13 101 10 [2,1,0,0,7,5,0,8,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step92070 : Forces 13 101 10 [2,1,9,0,7,5,0,8,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step92071 : Forces 13 101 10 [2,1,0,9,7,5,0,8,0,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0x1964c4a0b94730939441c834618830c2),(555,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step92072 : Forces 13 101 10 [2,1,0,0,7,5,9,8,0,0,6,4] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e252612929134618830c2),(555,p 0x32a92940b1c318818c2),(556,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step237178 : Forces 13 101 12 [2,1,0,0,7,5,0,8,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step237179 : Forces 13 101 12 [2,1,11,0,7,5,0,8,9,0,6,4] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step237180 : Forces 13 101 12 [2,1,0,11,7,5,0,8,9,0,6,4] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520b92730939441c834618830c2),(416,p 0xc98a48c520a92730939439c834618830c2)] ?_
  decide +kernel

theorem step395770 : Forces 13 101 14 [2,1,0,0,7,5,11,8,9,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step395771 : Forces 13 101 14 [2,1,13,0,7,5,11,8,9,0,6,4] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step395772 : Forces 13 101 14 [2,1,0,13,7,5,11,8,9,0,6,4] [] Required := by
  refine priced 10005 [(233,p 0x19314918a40c51c628c3c718838c2),(232,p 0x19314918a40c51c5a8c3c718838c2),(233,p 0x19314918a40c51c5a8c3c618830c2)] ?_
  decide +kernel

theorem step395773 : Forces 13 101 14 [2,1,0,0,7,5,11,8,9,13,6,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step332679 : Forces 13 101 13 [2,1,0,0,7,5,11,8,9,0,6,4] [] Required := by
  refine splitGap ?_ step395770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395771⟩, step395772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237181 : Forces 13 101 12 [2,1,0,0,7,5,11,8,9,0,6,4] [] Required := by
  refine advance 4 6 ?_ step332679
  decide +kernel

theorem step237182 : Forces 13 101 12 [2,1,0,0,7,5,0,8,9,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step155393 : Forces 13 101 11 [2,1,0,0,7,5,0,8,9,0,6,4] [] Required := by
  refine splitGap ?_ step237178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237179⟩, step237180⟩, True.intro⟩, True.intro⟩, step237181⟩, True.intro⟩, True.intro⟩, step237182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92073 : Forces 13 101 10 [2,1,0,0,7,5,0,8,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155393
  decide +kernel

theorem step237183 : Forces 13 101 12 [2,1,0,0,7,5,0,8,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step237184 : Forces 13 101 12 [2,1,11,0,7,5,0,8,0,9,6,4] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step395774 : Forces 13 101 14 [2,1,0,11,7,5,0,8,0,9,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step395775 : Forces 13 101 14 [2,1,13,11,7,5,0,8,0,9,6,4] [] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step395776 : Forces 13 101 14 [2,1,0,11,7,5,13,8,0,9,6,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step428996 : Forces 13 101 15 [2,1,0,11,7,5,0,8,13,9,6,4] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step428997 : Forces 13 101 15 [2,1,14,11,7,5,0,8,13,9,6,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step428998 : Forces 13 101 15 [2,1,0,11,7,5,14,8,13,9,6,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step395777 : Forces 13 101 14 [2,1,0,11,7,5,0,8,13,9,6,4] [] Required := by
  refine splitGap ?_ step428996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428997⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332680 : Forces 13 101 13 [2,1,0,11,7,5,0,8,0,9,6,4] [] Required := by
  refine splitGap ?_ step395774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395775⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395776⟩, True.intro⟩, step395777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237185 : Forces 13 101 12 [2,1,0,11,7,5,0,8,0,9,6,4] [] Required := by
  refine advance 4 6 ?_ step332680
  decide +kernel

theorem step237186 : Forces 13 101 12 [2,1,0,0,7,5,11,8,0,9,6,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step237187 : Forces 13 101 12 [2,1,0,0,7,5,0,8,11,9,6,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step155394 : Forces 13 101 11 [2,1,0,0,7,5,0,8,0,9,6,4] [] Required := by
  refine splitGap ?_ step237183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237184⟩, step237185⟩, True.intro⟩, True.intro⟩, step237186⟩, True.intro⟩, step237187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92074 : Forces 13 101 10 [2,1,0,0,7,5,0,8,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step155394
  decide +kernel

theorem step44686 : Forces 13 101 9 [2,1,0,0,7,5,0,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step92069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92070⟩, step92071⟩, True.intro⟩, True.intro⟩, step92072⟩, True.intro⟩, step92073⟩, step92074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92075 : Forces 13 101 10 [2,1,0,0,7,5,0,0,8,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step92076 : Forces 13 101 10 [2,1,9,0,7,5,0,0,8,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step92077 : Forces 13 101 10 [2,1,0,9,7,5,0,0,8,0,6,4] [] Required := by
  refine priced 9997 [(833,p 0x19314932a92730839439c834618830c2),(834,p 0x294a2239ce),(833,p 0xa52839ce)] ?_
  decide +kernel

theorem step237188 : Forces 13 101 12 [2,1,0,0,7,5,9,0,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step237189 : Forces 13 101 12 [2,1,11,0,7,5,9,0,8,0,6,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step395778 : Forces 13 101 14 [2,1,0,11,7,5,9,0,8,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step395779 : Forces 13 101 14 [2,1,13,11,7,5,9,0,8,0,6,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step395780 : Forces 13 101 14 [2,1,0,11,7,5,9,13,8,0,6,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step395781 : Forces 13 101 14 [2,1,0,11,7,5,9,0,8,13,6,4] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step332681 : Forces 13 101 13 [2,1,0,11,7,5,9,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step395778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395780⟩, True.intro⟩, step395781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237190 : Forces 13 101 12 [2,1,0,11,7,5,9,0,8,0,6,4] [] Required := by
  refine advance 4 6 ?_ step332681
  decide +kernel

theorem step395782 : Forces 13 101 14 [2,1,0,0,7,5,9,11,8,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step395783 : Forces 13 101 14 [2,1,13,0,7,5,9,11,8,0,6,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step395784 : Forces 13 101 14 [2,1,0,13,7,5,9,11,8,0,6,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step395785 : Forces 13 101 14 [2,1,0,0,7,5,9,11,8,13,6,4] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step332682 : Forces 13 101 13 [2,1,0,0,7,5,9,11,8,0,6,4] [] Required := by
  refine splitGap ?_ step395782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395783⟩, step395784⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237191 : Forces 13 101 12 [2,1,0,0,7,5,9,11,8,0,6,4] [] Required := by
  refine advance 4 6 ?_ step332682
  decide +kernel

theorem step237192 : Forces 13 101 12 [2,1,0,0,7,5,9,0,8,11,6,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step155395 : Forces 13 101 11 [2,1,0,0,7,5,9,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step237188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237189⟩, step237190⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237191⟩, True.intro⟩, step237192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92078 : Forces 13 101 10 [2,1,0,0,7,5,9,0,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155395
  decide +kernel

theorem step237193 : Forces 13 101 12 [2,1,0,0,7,5,0,9,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step237194 : Forces 13 101 12 [2,1,11,0,7,5,0,9,8,0,6,4] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step237195 : Forces 13 101 12 [2,1,0,11,7,5,0,9,8,0,6,4] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520b92730939441c834618830c2),(416,p 0xc98a48c520a92730939439c834618830c2)] ?_
  decide +kernel

theorem step395786 : Forces 13 101 14 [2,1,0,0,7,5,11,9,8,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step395787 : Forces 13 101 14 [2,1,13,0,7,5,11,9,8,0,6,4] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step395788 : Forces 13 101 14 [2,1,0,13,7,5,11,9,8,0,6,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step395789 : Forces 13 101 14 [2,1,0,0,7,5,11,9,8,13,6,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step332683 : Forces 13 101 13 [2,1,0,0,7,5,11,9,8,0,6,4] [] Required := by
  refine splitGap ?_ step395786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395787⟩, step395788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237196 : Forces 13 101 12 [2,1,0,0,7,5,11,9,8,0,6,4] [] Required := by
  refine advance 4 6 ?_ step332683
  decide +kernel

theorem step237197 : Forces 13 101 12 [2,1,0,0,7,5,0,9,8,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step155396 : Forces 13 101 11 [2,1,0,0,7,5,0,9,8,0,6,4] [] Required := by
  refine splitGap ?_ step237193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237194⟩, step237195⟩, True.intro⟩, True.intro⟩, step237196⟩, True.intro⟩, True.intro⟩, step237197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92079 : Forces 13 101 10 [2,1,0,0,7,5,0,9,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155396
  decide +kernel

theorem step92080 : Forces 13 101 10 [2,1,0,0,7,5,0,0,8,9,6,4] [] Required := by
  refine priced 10000 [(1667,p 0x5511ce60e728d1c318818c2),(1666,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step44687 : Forces 13 101 9 [2,1,0,0,7,5,0,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step92075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92076⟩, step92077⟩, True.intro⟩, True.intro⟩, step92078⟩, step92079⟩, True.intro⟩, step92080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92081 : Forces 13 101 10 [2,1,0,0,7,5,0,0,0,8,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step92082 : Forces 13 101 10 [2,1,9,0,7,5,0,0,0,8,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237198 : Forces 13 101 12 [2,1,0,9,7,5,0,0,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step237199 : Forces 13 101 12 [2,1,11,9,7,5,0,0,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step237200 : Forces 13 101 12 [2,1,0,9,7,5,11,0,0,8,6,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step237201 : Forces 13 101 12 [2,1,0,9,7,5,0,11,0,8,6,4] [] Required := by
  refine priced 9997 [(833,p 0x64c4a0a92730839441c834618830c2),(834,p 0x94a439ce)] ?_
  decide +kernel

theorem step237202 : Forces 13 101 12 [2,1,0,9,7,5,0,0,11,8,6,4] [] Required := by
  refine priced 10000 [(3333,p 0x99e39cc1c318818c2),(3334,p 0x2239ce)] ?_
  decide +kernel

theorem step155397 : Forces 13 101 11 [2,1,0,9,7,5,0,0,0,8,6,4] [] Required := by
  refine splitGap ?_ step237198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237199⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237200⟩, step237201⟩, step237202⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92083 : Forces 13 101 10 [2,1,0,9,7,5,0,0,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step155397
  decide +kernel

theorem step92084 : Forces 13 101 10 [2,1,0,0,7,5,9,0,0,8,6,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step237203 : Forces 13 101 12 [2,1,0,0,7,5,0,9,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step237204 : Forces 13 101 12 [2,1,11,0,7,5,0,9,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step237205 : Forces 13 101 12 [2,1,0,11,7,5,0,9,0,8,6,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step237206 : Forces 13 101 12 [2,1,0,0,7,5,11,9,0,8,6,4] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step395790 : Forces 13 101 14 [2,1,0,0,7,5,0,9,11,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step395791 : Forces 13 101 14 [2,1,13,0,7,5,0,9,11,8,6,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step395792 : Forces 13 101 14 [2,1,0,13,7,5,0,9,11,8,6,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step395793 : Forces 13 101 14 [2,1,0,0,7,5,13,9,11,8,6,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step332684 : Forces 13 101 13 [2,1,0,0,7,5,0,9,11,8,6,4] [] Required := by
  refine splitGap ?_ step395790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395791⟩, step395792⟩, True.intro⟩, True.intro⟩, step395793⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237207 : Forces 13 101 12 [2,1,0,0,7,5,0,9,11,8,6,4] [] Required := by
  refine advance 4 6 ?_ step332684
  decide +kernel

theorem step155398 : Forces 13 101 11 [2,1,0,0,7,5,0,9,0,8,6,4] [] Required := by
  refine splitGap ?_ step237203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237204⟩, step237205⟩, True.intro⟩, True.intro⟩, step237206⟩, True.intro⟩, step237207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92085 : Forces 13 101 10 [2,1,0,0,7,5,0,9,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step155398
  decide +kernel

theorem step92086 : Forces 13 101 10 [2,1,0,0,7,5,0,0,9,8,6,4] [] Required := by
  refine priced 10003 [(417,p 0x65524e610728f34618830c2),(833,p 0x5511ce60e728d1c318818c2),(417,p 0x4d11ce60e728d1c318818c2),(416,p 0x2678e730b1c318818c2)] ?_
  decide +kernel

theorem step44688 : Forces 13 101 9 [2,1,0,0,7,5,0,0,0,8,6,4] [] Required := by
  refine splitGap ?_ step92081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92082⟩, step92083⟩, True.intro⟩, True.intro⟩, step92084⟩, step92085⟩, step92086⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19843 : Forces 13 101 8 [2,1,0,0,7,5,0,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step44682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44683⟩, step44684⟩, True.intro⟩, True.intro⟩, step44685⟩, step44686⟩, step44687⟩, step44688⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
