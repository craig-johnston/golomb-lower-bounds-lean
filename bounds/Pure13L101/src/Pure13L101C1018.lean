import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step132262 : Forces 13 101 11 [1,3,0,0,0,8,0,9,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step208668 : Forces 13 101 12 [1,3,10,0,0,8,0,9,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step301079 : Forces 13 101 13 [1,3,10,11,0,8,0,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step446312 : Forces 13 101 17 [1,3,10,11,12,8,0,9,6,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step446313 : Forces 13 101 17 [1,3,10,11,12,8,16,9,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step446314 : Forces 13 101 17 [1,3,10,11,12,8,0,9,6,16,5,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step437910 : Forces 13 101 16 [1,3,10,11,12,8,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step446312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446313⟩, True.intro⟩, True.intro⟩, step446314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417259 : Forces 13 101 15 [1,3,10,11,12,8,0,9,6,0,5,2] [] Required := by
  refine advance 7 9 ?_ step437910
  decide +kernel

theorem step375829 : Forces 13 101 14 [1,3,10,11,12,8,0,9,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417259
  decide +kernel

theorem step301080 : Forces 13 101 13 [1,3,10,11,12,8,0,9,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375829
  decide +kernel

theorem step301081 : Forces 13 101 13 [1,3,10,11,0,8,12,9,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step301082 : Forces 13 101 13 [1,3,10,11,0,8,0,9,6,12,5,2] [] Required := by
  refine collision 0 4 8 12 25 ?_
  decide +kernel

theorem step208669 : Forces 13 101 12 [1,3,10,11,0,8,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step301079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301080⟩, True.intro⟩, step301081⟩, True.intro⟩, True.intro⟩, step301082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301083 : Forces 13 101 13 [1,3,10,0,11,8,0,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step446315 : Forces 13 101 17 [1,3,10,12,11,8,0,9,6,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step446316 : Forces 13 101 17 [1,3,10,12,11,8,16,9,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step446317 : Forces 13 101 17 [1,3,10,12,11,8,0,9,6,16,5,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step437911 : Forces 13 101 16 [1,3,10,12,11,8,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step446315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446316⟩, True.intro⟩, True.intro⟩, step446317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417260 : Forces 13 101 15 [1,3,10,12,11,8,0,9,6,0,5,2] [] Required := by
  refine advance 7 9 ?_ step437911
  decide +kernel

theorem step375830 : Forces 13 101 14 [1,3,10,12,11,8,0,9,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417260
  decide +kernel

theorem step301084 : Forces 13 101 13 [1,3,10,12,11,8,0,9,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375830
  decide +kernel

theorem step446318 : Forces 13 101 17 [1,3,10,0,11,8,12,9,6,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446319 : Forces 13 101 17 [1,3,10,16,11,8,12,9,6,0,5,2] [] Required := by
  refine collision 3 5 6 9 27 ?_
  decide +kernel

theorem step446320 : Forces 13 101 17 [1,3,10,0,11,8,12,9,6,16,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step437912 : Forces 13 101 16 [1,3,10,0,11,8,12,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step446318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446319⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417261 : Forces 13 101 15 [1,3,10,0,11,8,12,9,6,0,5,2] [] Required := by
  refine advance 7 9 ?_ step437912
  decide +kernel

theorem step375831 : Forces 13 101 14 [1,3,10,0,11,8,12,9,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417261
  decide +kernel

theorem step301085 : Forces 13 101 13 [1,3,10,0,11,8,12,9,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375831
  decide +kernel

theorem step301086 : Forces 13 101 13 [1,3,10,0,11,8,0,9,6,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208670 : Forces 13 101 12 [1,3,10,0,11,8,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step301083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301084⟩, True.intro⟩, True.intro⟩, step301085⟩, True.intro⟩, True.intro⟩, step301086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301087 : Forces 13 101 13 [1,3,10,0,0,8,11,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step301088 : Forces 13 101 13 [1,3,10,12,0,8,11,9,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step301089 : Forces 13 101 13 [1,3,10,0,12,8,11,9,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step301090 : Forces 13 101 13 [1,3,10,0,0,8,11,9,6,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step208671 : Forces 13 101 12 [1,3,10,0,0,8,11,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step301087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301088⟩, step301089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208672 : Forces 13 101 12 [1,3,10,0,0,8,0,9,6,11,5,2] [] Required := by
  refine priced 10001 [(1667,p 0x1120e61a58841842082102),(833,p 0x4483986922106)] ?_
  decide +kernel

theorem step132263 : Forces 13 101 11 [1,3,10,0,0,8,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step208668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step208669⟩, step208670⟩, True.intro⟩, step208671⟩, True.intro⟩, True.intro⟩, step208672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208673 : Forces 13 101 12 [1,3,0,10,0,8,0,9,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step208674 : Forces 13 101 12 [1,3,11,10,0,8,0,9,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step301091 : Forces 13 101 13 [1,3,0,10,11,8,0,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step301092 : Forces 13 101 13 [1,3,12,10,11,8,0,9,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step301093 : Forces 13 101 13 [1,3,0,10,11,8,12,9,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step301094 : Forces 13 101 13 [1,3,0,10,11,8,0,9,6,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208675 : Forces 13 101 12 [1,3,0,10,11,8,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step301091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301092⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301093⟩, True.intro⟩, True.intro⟩, step301094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301095 : Forces 13 101 13 [1,3,0,10,0,8,11,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step301096 : Forces 13 101 13 [1,3,12,10,0,8,11,9,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step301097 : Forces 13 101 13 [1,3,0,10,12,8,11,9,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step301098 : Forces 13 101 13 [1,3,0,10,0,8,11,9,6,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step208676 : Forces 13 101 12 [1,3,0,10,0,8,11,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step301095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301096⟩, True.intro⟩, step301097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208677 : Forces 13 101 12 [1,3,0,10,0,8,0,9,6,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step132264 : Forces 13 101 11 [1,3,0,10,0,8,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step208673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208674⟩, True.intro⟩, step208675⟩, True.intro⟩, step208676⟩, True.intro⟩, True.intro⟩, step208677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208678 : Forces 13 101 12 [1,3,0,0,10,8,0,9,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step208679 : Forces 13 101 12 [1,3,11,0,10,8,0,9,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step301099 : Forces 13 101 13 [1,3,0,11,10,8,0,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step301100 : Forces 13 101 13 [1,3,12,11,10,8,0,9,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step301101 : Forces 13 101 13 [1,3,0,11,10,8,12,9,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step301102 : Forces 13 101 13 [1,3,0,11,10,8,0,9,6,12,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step208680 : Forces 13 101 12 [1,3,0,11,10,8,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step301099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301100⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301101⟩, True.intro⟩, True.intro⟩, step301102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301103 : Forces 13 101 13 [1,3,0,0,10,8,11,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step301104 : Forces 13 101 13 [1,3,12,0,10,8,11,9,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step375832 : Forces 13 101 14 [1,3,0,12,10,8,11,9,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375833 : Forces 13 101 14 [1,3,13,12,10,8,11,9,6,0,5,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step375834 : Forces 13 101 14 [1,3,0,12,10,8,11,9,6,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step301105 : Forces 13 101 13 [1,3,0,12,10,8,11,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step375832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301106 : Forces 13 101 13 [1,3,0,0,10,8,11,9,6,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step208681 : Forces 13 101 12 [1,3,0,0,10,8,11,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step301103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301104⟩, step301105⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208682 : Forces 13 101 12 [1,3,0,0,10,8,0,9,6,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step132265 : Forces 13 101 11 [1,3,0,0,10,8,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step208678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208679⟩, step208680⟩, True.intro⟩, True.intro⟩, step208681⟩, True.intro⟩, True.intro⟩, step208682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208683 : Forces 13 101 12 [1,3,0,0,0,8,10,9,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step208684 : Forces 13 101 12 [1,3,11,0,0,8,10,9,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step301107 : Forces 13 101 13 [1,3,0,11,0,8,10,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step301108 : Forces 13 101 13 [1,3,12,11,0,8,10,9,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step375835 : Forces 13 101 14 [1,3,0,11,12,8,10,9,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375836 : Forces 13 101 14 [1,3,13,11,12,8,10,9,6,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step375837 : Forces 13 101 14 [1,3,0,11,12,8,10,9,6,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step301109 : Forces 13 101 13 [1,3,0,11,12,8,10,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step375835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301110 : Forces 13 101 13 [1,3,0,11,0,8,10,9,6,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step208685 : Forces 13 101 12 [1,3,0,11,0,8,10,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step301107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301108⟩, True.intro⟩, step301109⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208686 : Forces 13 101 12 [1,3,0,0,11,8,10,9,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step208687 : Forces 13 101 12 [1,3,0,0,0,8,10,9,6,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step132266 : Forces 13 101 11 [1,3,0,0,0,8,10,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step208683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208684⟩, step208685⟩, step208686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132267 : Forces 13 101 11 [1,3,0,0,0,8,0,9,6,10,5,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step72689 : Forces 13 101 10 [1,3,0,0,0,8,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step132262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132263⟩, step132264⟩, step132265⟩, True.intro⟩, step132266⟩, True.intro⟩, True.intro⟩, step132267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72690 : Forces 13 101 10 [1,3,0,0,0,8,0,0,6,9,5,2] [] Required := by
  refine priced 3 [(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step72691 : Forces 13 101 10 [1,3,0,0,0,0,8,0,6,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step132268 : Forces 13 101 11 [1,3,9,0,0,0,8,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step132269 : Forces 13 101 11 [1,3,9,10,0,0,8,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c79a2948),(3333,p 0x21081a294a),(1667,p 0x1a294a)] ?_
  decide +kernel

theorem step208688 : Forces 13 101 12 [1,3,9,0,10,0,8,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step208689 : Forces 13 101 12 [1,3,9,11,10,0,8,0,6,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e4473143188),(834,p 0xc98a49325071e318a),(2500,p 0x8420318c)] ?_
  decide +kernel

theorem step417262 : Forces 13 101 15 [1,3,9,0,10,11,8,0,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step437913 : Forces 13 101 16 [1,3,9,14,10,11,8,0,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step437914 : Forces 13 101 16 [1,3,9,14,10,11,8,15,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step437915 : Forces 13 101 16 [1,3,9,14,10,11,8,0,6,15,5,2] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step417263 : Forces 13 101 15 [1,3,9,14,10,11,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step437913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437914⟩, True.intro⟩, step437915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437916 : Forces 13 101 16 [1,3,9,0,10,11,8,14,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437917 : Forces 13 101 16 [1,3,9,15,10,11,8,14,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step437918 : Forces 13 101 16 [1,3,9,0,10,11,8,14,6,15,5,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step417264 : Forces 13 101 15 [1,3,9,0,10,11,8,14,6,0,5,2] [] Required := by
  refine splitGap ?_ step437916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417265 : Forces 13 101 15 [1,3,9,0,10,11,8,0,6,14,5,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step375838 : Forces 13 101 14 [1,3,9,0,10,11,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step417262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417263⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417264⟩, True.intro⟩, step417265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301111 : Forces 13 101 13 [1,3,9,0,10,11,8,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step375838
  decide +kernel

theorem step208690 : Forces 13 101 12 [1,3,9,0,10,11,8,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step301111
  decide +kernel

theorem step417266 : Forces 13 101 15 [1,3,9,0,10,0,8,11,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step437919 : Forces 13 101 16 [1,3,9,14,10,0,8,11,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step437920 : Forces 13 101 16 [1,3,9,14,10,15,8,11,6,0,5,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step437921 : Forces 13 101 16 [1,3,9,14,10,0,8,11,6,15,5,2] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step417267 : Forces 13 101 15 [1,3,9,14,10,0,8,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step437919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437920⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437922 : Forces 13 101 16 [1,3,9,0,10,14,8,11,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437923 : Forces 13 101 16 [1,3,9,15,10,14,8,11,6,0,5,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step437924 : Forces 13 101 16 [1,3,9,0,10,14,8,11,6,15,5,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step417268 : Forces 13 101 15 [1,3,9,0,10,14,8,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step437922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417269 : Forces 13 101 15 [1,3,9,0,10,0,8,11,6,14,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step375839 : Forces 13 101 14 [1,3,9,0,10,0,8,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step417266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417267⟩, True.intro⟩, step417268⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301112 : Forces 13 101 13 [1,3,9,0,10,0,8,11,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step375839
  decide +kernel

theorem step208691 : Forces 13 101 12 [1,3,9,0,10,0,8,11,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step301112
  decide +kernel

theorem step208692 : Forces 13 101 12 [1,3,9,0,10,0,8,0,6,11,5,2] [] Required := by
  refine priced 10002 [(312,p 0x2a4a0e3c731458a41842082102),(313,p 0x26420e3c731458a41842082102),(313,p 0x26420e3c631458a41842082102),(2187,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step132270 : Forces 13 101 11 [1,3,9,0,10,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step208688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step208689⟩, True.intro⟩, step208690⟩, True.intro⟩, step208691⟩, True.intro⟩, step208692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208693 : Forces 13 101 12 [1,3,9,0,0,10,8,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step417270 : Forces 13 101 15 [1,3,9,11,0,10,8,0,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step417271 : Forces 13 101 15 [1,3,9,11,14,10,8,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 6 24 ?_
  decide +kernel

theorem step417272 : Forces 13 101 15 [1,3,9,11,0,10,8,14,6,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step417273 : Forces 13 101 15 [1,3,9,11,0,10,8,0,6,14,5,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step375840 : Forces 13 101 14 [1,3,9,11,0,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step417270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417271⟩, True.intro⟩, True.intro⟩, step417272⟩, True.intro⟩, step417273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301113 : Forces 13 101 13 [1,3,9,11,0,10,8,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step375840
  decide +kernel

theorem step208694 : Forces 13 101 12 [1,3,9,11,0,10,8,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step301113
  decide +kernel

theorem step417274 : Forces 13 101 15 [1,3,9,0,11,10,8,0,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step437925 : Forces 13 101 16 [1,3,9,14,11,10,8,0,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step437926 : Forces 13 101 16 [1,3,9,14,11,10,8,15,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step437927 : Forces 13 101 16 [1,3,9,14,11,10,8,0,6,15,5,2] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step417275 : Forces 13 101 15 [1,3,9,14,11,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step437925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437926⟩, True.intro⟩, step437927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437928 : Forces 13 101 16 [1,3,9,0,11,10,8,14,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437929 : Forces 13 101 16 [1,3,9,15,11,10,8,14,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step437930 : Forces 13 101 16 [1,3,9,0,11,10,8,14,6,15,5,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step417276 : Forces 13 101 15 [1,3,9,0,11,10,8,14,6,0,5,2] [] Required := by
  refine splitGap ?_ step437928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417277 : Forces 13 101 15 [1,3,9,0,11,10,8,0,6,14,5,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step375841 : Forces 13 101 14 [1,3,9,0,11,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step417274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417275⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417276⟩, True.intro⟩, step417277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301114 : Forces 13 101 13 [1,3,9,0,11,10,8,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step375841
  decide +kernel

theorem step208695 : Forces 13 101 12 [1,3,9,0,11,10,8,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step301114
  decide +kernel

theorem step417278 : Forces 13 101 15 [1,3,9,0,0,10,8,11,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step437931 : Forces 13 101 16 [1,3,9,14,0,10,8,11,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step437932 : Forces 13 101 16 [1,3,9,14,15,10,8,11,6,0,5,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step437933 : Forces 13 101 16 [1,3,9,14,0,10,8,11,6,15,5,2] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step417279 : Forces 13 101 15 [1,3,9,14,0,10,8,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step437931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437934 : Forces 13 101 16 [1,3,9,0,14,10,8,11,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437935 : Forces 13 101 16 [1,3,9,15,14,10,8,11,6,0,5,2] [] Required := by
  refine collision 3 5 5 8 29 ?_
  decide +kernel

theorem step437936 : Forces 13 101 16 [1,3,9,0,14,10,8,11,6,15,5,2] [] Required := by
  refine collision 4 7 7 10 32 ?_
  decide +kernel

theorem step417280 : Forces 13 101 15 [1,3,9,0,14,10,8,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step437934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417281 : Forces 13 101 15 [1,3,9,0,0,10,8,11,6,14,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step375842 : Forces 13 101 14 [1,3,9,0,0,10,8,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step417278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417279⟩, step417280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301115 : Forces 13 101 13 [1,3,9,0,0,10,8,11,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step375842
  decide +kernel

theorem step208696 : Forces 13 101 12 [1,3,9,0,0,10,8,11,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step301115
  decide +kernel

theorem step208697 : Forces 13 101 12 [1,3,9,0,0,10,8,0,6,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step132271 : Forces 13 101 11 [1,3,9,0,0,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step208693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step208694⟩, step208695⟩, True.intro⟩, True.intro⟩, step208696⟩, True.intro⟩, step208697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132272 : Forces 13 101 11 [1,3,9,0,0,0,8,10,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xa5286962108)] ?_
  decide +kernel

theorem step132273 : Forces 13 101 11 [1,3,9,0,0,0,8,0,6,10,5,2] [] Required := by
  refine priced 10001 [(1667,p 0x4c941c79e58841842082102),(1666,p 0x84207962108),(1667,p 0x294a)] ?_
  decide +kernel

theorem step72692 : Forces 13 101 10 [1,3,9,0,0,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step132268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132269⟩, step132270⟩, step132271⟩, True.intro⟩, step132272⟩, True.intro⟩, step132273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132274 : Forces 13 101 11 [1,3,0,9,0,0,8,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step208698 : Forces 13 101 12 [1,3,10,9,0,0,8,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step301116 : Forces 13 101 13 [1,3,10,9,11,0,8,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step301117 : Forces 13 101 13 [1,3,10,9,11,12,8,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step301118 : Forces 13 101 13 [1,3,10,9,11,0,8,12,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step301119 : Forces 13 101 13 [1,3,10,9,11,0,8,0,6,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step208699 : Forces 13 101 12 [1,3,10,9,11,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step301116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301117⟩, True.intro⟩, step301118⟩, True.intro⟩, step301119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208700 : Forces 13 101 12 [1,3,10,9,0,11,8,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step208701 : Forces 13 101 12 [1,3,10,9,0,0,8,11,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step208702 : Forces 13 101 12 [1,3,10,9,0,0,8,0,6,11,5,2] [] Required := by
  refine collision 1 4 8 11 22 ?_
  decide +kernel

theorem step132275 : Forces 13 101 11 [1,3,10,9,0,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step208698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208699⟩, step208700⟩, True.intro⟩, step208701⟩, True.intro⟩, step208702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208703 : Forces 13 101 12 [1,3,0,9,10,0,8,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step301120 : Forces 13 101 13 [1,3,11,9,10,0,8,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step301121 : Forces 13 101 13 [1,3,11,9,10,12,8,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step301122 : Forces 13 101 13 [1,3,11,9,10,0,8,12,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step301123 : Forces 13 101 13 [1,3,11,9,10,0,8,0,6,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step208704 : Forces 13 101 12 [1,3,11,9,10,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step301120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301121⟩, True.intro⟩, step301122⟩, True.intro⟩, step301123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208705 : Forces 13 101 12 [1,3,0,9,10,11,8,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step208706 : Forces 13 101 12 [1,3,0,9,10,0,8,11,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step301124 : Forces 13 101 13 [1,3,0,9,10,0,8,0,6,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step301125 : Forces 13 101 13 [1,3,12,9,10,0,8,0,6,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step301126 : Forces 13 101 13 [1,3,0,9,10,12,8,0,6,11,5,2] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step301127 : Forces 13 101 13 [1,3,0,9,10,0,8,12,6,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step208707 : Forces 13 101 12 [1,3,0,9,10,0,8,0,6,11,5,2] [] Required := by
  refine splitGap ?_ step301124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301125⟩, True.intro⟩, True.intro⟩, step301126⟩, True.intro⟩, step301127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132276 : Forces 13 101 11 [1,3,0,9,10,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step208703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208704⟩, True.intro⟩, True.intro⟩, step208705⟩, True.intro⟩, step208706⟩, True.intro⟩, step208707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208708 : Forces 13 101 12 [1,3,0,9,0,10,8,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step301128 : Forces 13 101 13 [1,3,11,9,0,10,8,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step375843 : Forces 13 101 14 [1,3,11,9,12,10,8,0,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step375844 : Forces 13 101 14 [1,3,11,9,12,10,8,13,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step375845 : Forces 13 101 14 [1,3,11,9,12,10,8,0,6,13,5,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step301129 : Forces 13 101 13 [1,3,11,9,12,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step375843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375844⟩, True.intro⟩, step375845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301130 : Forces 13 101 13 [1,3,11,9,0,10,8,12,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step301131 : Forces 13 101 13 [1,3,11,9,0,10,8,0,6,12,5,2] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step208709 : Forces 13 101 12 [1,3,11,9,0,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step301128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301129⟩, True.intro⟩, True.intro⟩, step301130⟩, True.intro⟩, step301131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301132 : Forces 13 101 13 [1,3,0,9,11,10,8,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step301133 : Forces 13 101 13 [1,3,12,9,11,10,8,0,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step301134 : Forces 13 101 13 [1,3,0,9,11,10,8,12,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step301135 : Forces 13 101 13 [1,3,0,9,11,10,8,0,6,12,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step208710 : Forces 13 101 12 [1,3,0,9,11,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step301132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301134⟩, True.intro⟩, step301135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301136 : Forces 13 101 13 [1,3,0,9,0,10,8,11,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step301137 : Forces 13 101 13 [1,3,12,9,0,10,8,11,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step375846 : Forces 13 101 14 [1,3,0,9,12,10,8,11,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375847 : Forces 13 101 14 [1,3,13,9,12,10,8,11,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step375848 : Forces 13 101 14 [1,3,0,9,12,10,8,11,6,13,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step301138 : Forces 13 101 13 [1,3,0,9,12,10,8,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step375846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301139 : Forces 13 101 13 [1,3,0,9,0,10,8,11,6,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step208711 : Forces 13 101 12 [1,3,0,9,0,10,8,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step301136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301137⟩, True.intro⟩, step301138⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208712 : Forces 13 101 12 [1,3,0,9,0,10,8,0,6,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step132277 : Forces 13 101 11 [1,3,0,9,0,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step208708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208709⟩, True.intro⟩, step208710⟩, True.intro⟩, True.intro⟩, step208711⟩, True.intro⟩, step208712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208713 : Forces 13 101 12 [1,3,0,9,0,0,8,10,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step208714 : Forces 13 101 12 [1,3,11,9,0,0,8,10,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step301140 : Forces 13 101 13 [1,3,0,9,11,0,8,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step301141 : Forces 13 101 13 [1,3,12,9,11,0,8,10,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step301142 : Forces 13 101 13 [1,3,0,9,11,12,8,10,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step301143 : Forces 13 101 13 [1,3,0,9,11,0,8,10,6,12,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step208715 : Forces 13 101 12 [1,3,0,9,11,0,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step301140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301141⟩, True.intro⟩, True.intro⟩, step301142⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301144 : Forces 13 101 13 [1,3,0,9,0,11,8,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step301145 : Forces 13 101 13 [1,3,12,9,0,11,8,10,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step375849 : Forces 13 101 14 [1,3,0,9,12,11,8,10,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375850 : Forces 13 101 14 [1,3,13,9,12,11,8,10,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step375851 : Forces 13 101 14 [1,3,0,9,12,11,8,10,6,13,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step301146 : Forces 13 101 13 [1,3,0,9,12,11,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step375849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301147 : Forces 13 101 13 [1,3,0,9,0,11,8,10,6,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step208716 : Forces 13 101 12 [1,3,0,9,0,11,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step301144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301145⟩, True.intro⟩, step301146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208717 : Forces 13 101 12 [1,3,0,9,0,0,8,10,6,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step132278 : Forces 13 101 11 [1,3,0,9,0,0,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step208713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208714⟩, True.intro⟩, step208715⟩, step208716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208718 : Forces 13 101 12 [1,3,0,9,0,0,8,0,6,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step208719 : Forces 13 101 12 [1,3,11,9,0,0,8,0,6,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step301148 : Forces 13 101 13 [1,3,0,9,11,0,8,0,6,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step301149 : Forces 13 101 13 [1,3,12,9,11,0,8,0,6,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step301150 : Forces 13 101 13 [1,3,0,9,11,12,8,0,6,10,5,2] [] Required := by
  refine collision 4 6 8 12 23 ?_
  decide +kernel

theorem step301151 : Forces 13 101 13 [1,3,0,9,11,0,8,12,6,10,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step208720 : Forces 13 101 12 [1,3,0,9,11,0,8,0,6,10,5,2] [] Required := by
  refine splitGap ?_ step301148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301149⟩, True.intro⟩, True.intro⟩, step301150⟩, True.intro⟩, step301151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301152 : Forces 13 101 13 [1,3,0,9,0,11,8,0,6,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step301153 : Forces 13 101 13 [1,3,12,9,0,11,8,0,6,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step301154 : Forces 13 101 13 [1,3,0,9,12,11,8,0,6,10,5,2] [] Required := by
  refine collision 4 6 8 12 23 ?_
  decide +kernel

theorem step301155 : Forces 13 101 13 [1,3,0,9,0,11,8,12,6,10,5,2] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step208721 : Forces 13 101 12 [1,3,0,9,0,11,8,0,6,10,5,2] [] Required := by
  refine splitGap ?_ step301152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301153⟩, True.intro⟩, step301154⟩, True.intro⟩, True.intro⟩, step301155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208722 : Forces 13 101 12 [1,3,0,9,0,0,8,11,6,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step132279 : Forces 13 101 11 [1,3,0,9,0,0,8,0,6,10,5,2] [] Required := by
  refine splitGap ?_ step208718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208719⟩, True.intro⟩, step208720⟩, step208721⟩, True.intro⟩, step208722⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72693 : Forces 13 101 10 [1,3,0,9,0,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step132274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132275⟩, True.intro⟩, step132276⟩, step132277⟩, True.intro⟩, step132278⟩, True.intro⟩, step132279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132280 : Forces 13 101 11 [1,3,0,0,9,0,8,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step208723 : Forces 13 101 12 [1,3,10,0,9,0,8,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step301156 : Forces 13 101 13 [1,3,10,11,9,0,8,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step301157 : Forces 13 101 13 [1,3,10,11,9,12,8,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step301158 : Forces 13 101 13 [1,3,10,11,9,0,8,12,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step301159 : Forces 13 101 13 [1,3,10,11,9,0,8,0,6,12,5,2] [] Required := by
  refine collision 0 4 8 12 25 ?_
  decide +kernel

theorem step208724 : Forces 13 101 12 [1,3,10,11,9,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step301156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301157⟩, True.intro⟩, step301158⟩, True.intro⟩, step301159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301160 : Forces 13 101 13 [1,3,10,0,9,11,8,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step437937 : Forces 13 101 16 [1,3,10,12,9,11,8,0,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step437938 : Forces 13 101 16 [1,3,10,12,9,11,8,15,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step437939 : Forces 13 101 16 [1,3,10,12,9,11,8,0,6,15,5,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step417282 : Forces 13 101 15 [1,3,10,12,9,11,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step437937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437938⟩, True.intro⟩, step437939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375852 : Forces 13 101 14 [1,3,10,12,9,11,8,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417282
  decide +kernel

theorem step301161 : Forces 13 101 13 [1,3,10,12,9,11,8,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375852
  decide +kernel

theorem step301162 : Forces 13 101 13 [1,3,10,0,9,11,8,12,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step301163 : Forces 13 101 13 [1,3,10,0,9,11,8,0,6,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step208725 : Forces 13 101 12 [1,3,10,0,9,11,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step301160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301161⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301162⟩, True.intro⟩, step301163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301164 : Forces 13 101 13 [1,3,10,0,9,0,8,11,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step301165 : Forces 13 101 13 [1,3,10,12,9,0,8,11,6,0,5,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step437940 : Forces 13 101 16 [1,3,10,0,9,12,8,11,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437941 : Forces 13 101 16 [1,3,10,15,9,12,8,11,6,0,5,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step437942 : Forces 13 101 16 [1,3,10,0,9,12,8,11,6,15,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step417283 : Forces 13 101 15 [1,3,10,0,9,12,8,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step437940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375853 : Forces 13 101 14 [1,3,10,0,9,12,8,11,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417283
  decide +kernel

theorem step301166 : Forces 13 101 13 [1,3,10,0,9,12,8,11,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375853
  decide +kernel

theorem step301167 : Forces 13 101 13 [1,3,10,0,9,0,8,11,6,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step208726 : Forces 13 101 12 [1,3,10,0,9,0,8,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step301164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301165⟩, True.intro⟩, step301166⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208727 : Forces 13 101 12 [1,3,10,0,9,0,8,0,6,11,5,2] [] Required := by
  refine priced 10002 [(312,p 0x2a4a0e3c731458a41842082102),(313,p 0x26420e3c731458a41842082102),(313,p 0x26420e3c631458a41842082102),(2187,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step132281 : Forces 13 101 11 [1,3,10,0,9,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step208723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step208724⟩, True.intro⟩, step208725⟩, True.intro⟩, step208726⟩, True.intro⟩, step208727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208728 : Forces 13 101 12 [1,3,0,10,9,0,8,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step301168 : Forces 13 101 13 [1,3,11,10,9,0,8,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step301169 : Forces 13 101 13 [1,3,11,10,9,12,8,0,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step375854 : Forces 13 101 14 [1,3,11,10,9,0,8,12,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step375855 : Forces 13 101 14 [1,3,11,10,9,13,8,12,6,0,5,2] [] Required := by
  refine collision 1 5 5 8 33 ?_
  decide +kernel

theorem step375856 : Forces 13 101 14 [1,3,11,10,9,0,8,12,6,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step301170 : Forces 13 101 13 [1,3,11,10,9,0,8,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step375854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375855⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301171 : Forces 13 101 13 [1,3,11,10,9,0,8,0,6,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step208729 : Forces 13 101 12 [1,3,11,10,9,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step301168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301169⟩, True.intro⟩, step301170⟩, True.intro⟩, step301171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208730 : Forces 13 101 12 [1,3,0,10,9,11,8,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step208731 : Forces 13 101 12 [1,3,0,10,9,0,8,11,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step301172 : Forces 13 101 13 [1,3,0,10,9,0,8,0,6,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step301173 : Forces 13 101 13 [1,3,12,10,9,0,8,0,6,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step375857 : Forces 13 101 14 [1,3,0,10,9,12,8,0,6,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step375858 : Forces 13 101 14 [1,3,13,10,9,12,8,0,6,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step375859 : Forces 13 101 14 [1,3,0,10,9,12,8,13,6,11,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step301174 : Forces 13 101 13 [1,3,0,10,9,12,8,0,6,11,5,2] [] Required := by
  refine splitGap ?_ step375857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375859⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301175 : Forces 13 101 13 [1,3,0,10,9,0,8,12,6,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step208732 : Forces 13 101 12 [1,3,0,10,9,0,8,0,6,11,5,2] [] Required := by
  refine splitGap ?_ step301172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301173⟩, True.intro⟩, True.intro⟩, step301174⟩, True.intro⟩, step301175⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132282 : Forces 13 101 11 [1,3,0,10,9,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step208728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208729⟩, True.intro⟩, True.intro⟩, step208730⟩, True.intro⟩, step208731⟩, True.intro⟩, step208732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208733 : Forces 13 101 12 [1,3,0,0,9,10,8,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step301176 : Forces 13 101 13 [1,3,11,0,9,10,8,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step301177 : Forces 13 101 13 [1,3,11,12,9,10,8,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step301178 : Forces 13 101 13 [1,3,11,0,9,10,8,12,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step301179 : Forces 13 101 13 [1,3,11,0,9,10,8,0,6,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208734 : Forces 13 101 12 [1,3,11,0,9,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step301176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301177⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301178⟩, True.intro⟩, step301179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301180 : Forces 13 101 13 [1,3,0,11,9,10,8,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step301181 : Forces 13 101 13 [1,3,12,11,9,10,8,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step301182 : Forces 13 101 13 [1,3,0,11,9,10,8,12,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step301183 : Forces 13 101 13 [1,3,0,11,9,10,8,0,6,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208735 : Forces 13 101 12 [1,3,0,11,9,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step301180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301182⟩, True.intro⟩, step301183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208736 : Forces 13 101 12 [1,3,0,0,9,10,8,11,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step208737 : Forces 13 101 12 [1,3,0,0,9,10,8,0,6,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step132283 : Forces 13 101 11 [1,3,0,0,9,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step208733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208734⟩, step208735⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208736⟩, True.intro⟩, step208737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208738 : Forces 13 101 12 [1,3,0,0,9,0,8,10,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step301184 : Forces 13 101 13 [1,3,11,0,9,0,8,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step375860 : Forces 13 101 14 [1,3,11,12,9,0,8,10,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step375861 : Forces 13 101 14 [1,3,11,12,9,13,8,10,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step375862 : Forces 13 101 14 [1,3,11,12,9,0,8,10,6,13,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step301185 : Forces 13 101 13 [1,3,11,12,9,0,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step375860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375861⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375863 : Forces 13 101 14 [1,3,11,0,9,12,8,10,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step375864 : Forces 13 101 14 [1,3,11,13,9,12,8,10,6,0,5,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step375865 : Forces 13 101 14 [1,3,11,0,9,12,8,10,6,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step301186 : Forces 13 101 13 [1,3,11,0,9,12,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step375863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step375864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301187 : Forces 13 101 13 [1,3,11,0,9,0,8,10,6,12,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step208739 : Forces 13 101 12 [1,3,11,0,9,0,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step301184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301185⟩, True.intro⟩, step301186⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301188 : Forces 13 101 13 [1,3,0,11,9,0,8,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step301189 : Forces 13 101 13 [1,3,12,11,9,0,8,10,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step301190 : Forces 13 101 13 [1,3,0,11,9,12,8,10,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step301191 : Forces 13 101 13 [1,3,0,11,9,0,8,10,6,12,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step208740 : Forces 13 101 12 [1,3,0,11,9,0,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step301188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301189⟩, True.intro⟩, True.intro⟩, step301190⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301192 : Forces 13 101 13 [1,3,0,0,9,11,8,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step301193 : Forces 13 101 13 [1,3,12,0,9,11,8,10,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step375866 : Forces 13 101 14 [1,3,0,12,9,11,8,10,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375867 : Forces 13 101 14 [1,3,13,12,9,11,8,10,6,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step375868 : Forces 13 101 14 [1,3,0,12,9,11,8,10,6,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step301194 : Forces 13 101 13 [1,3,0,12,9,11,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step375866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375867⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301195 : Forces 13 101 13 [1,3,0,0,9,11,8,10,6,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step208741 : Forces 13 101 12 [1,3,0,0,9,11,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step301192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301193⟩, step301194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208742 : Forces 13 101 12 [1,3,0,0,9,0,8,10,6,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step132284 : Forces 13 101 11 [1,3,0,0,9,0,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step208738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208739⟩, step208740⟩, True.intro⟩, step208741⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208743 : Forces 13 101 12 [1,3,0,0,9,0,8,0,6,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step208744 : Forces 13 101 12 [1,3,11,0,9,0,8,0,6,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step301196 : Forces 13 101 13 [1,3,0,11,9,0,8,0,6,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step301197 : Forces 13 101 13 [1,3,12,11,9,0,8,0,6,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step301198 : Forces 13 101 13 [1,3,0,11,9,12,8,0,6,10,5,2] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step301199 : Forces 13 101 13 [1,3,0,11,9,0,8,12,6,10,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step208745 : Forces 13 101 12 [1,3,0,11,9,0,8,0,6,10,5,2] [] Required := by
  refine splitGap ?_ step301196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301197⟩, True.intro⟩, True.intro⟩, step301198⟩, True.intro⟩, step301199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208746 : Forces 13 101 12 [1,3,0,0,9,11,8,0,6,10,5,2] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step208747 : Forces 13 101 12 [1,3,0,0,9,0,8,11,6,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step132285 : Forces 13 101 11 [1,3,0,0,9,0,8,0,6,10,5,2] [] Required := by
  refine splitGap ?_ step208743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208744⟩, step208745⟩, True.intro⟩, step208746⟩, True.intro⟩, step208747⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72694 : Forces 13 101 10 [1,3,0,0,9,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step132280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132281⟩, step132282⟩, True.intro⟩, step132283⟩, True.intro⟩, step132284⟩, True.intro⟩, step132285⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
