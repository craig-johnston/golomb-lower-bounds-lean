import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step44094 : Forces 13 101 9 [2,1,0,0,7,6,0,0,0,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step44095 : Forces 13 101 9 [2,1,8,0,7,6,0,0,0,0,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step44096 : Forces 13 101 9 [2,1,0,8,7,6,0,0,0,0,4,5] [] Required := by
  refine priced 10002 [(606,p 0x32cb2a92730839441c834618830c2),(152,p 0x32cb2992730839439c834618830c2),(151,p 0x32ca6890730739439c824418820c2),(606,p 0x2e9a239ce),(455,p 0x5494a439ce)] ?_
  decide +kernel

theorem step154386 : Forces 13 101 11 [2,1,0,0,7,6,8,0,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step154387 : Forces 13 101 11 [2,1,10,0,7,6,8,0,0,0,4,5] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step235852 : Forces 13 101 12 [2,1,0,10,7,6,8,0,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step235853 : Forces 13 101 12 [2,1,11,10,7,6,8,0,0,0,4,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step235854 : Forces 13 101 12 [2,1,0,10,7,6,8,11,0,0,4,5] [] Required := by
  refine priced 10005 [(556,p 0x65931281693894984a4a34618830c2),(555,p 0xcaa4a501c318818c2),(556,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step331474 : Forces 13 101 13 [2,1,0,10,7,6,8,0,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331475 : Forces 13 101 13 [2,1,12,10,7,6,8,0,11,0,4,5] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step331476 : Forces 13 101 13 [2,1,0,10,7,6,8,12,11,0,4,5] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step331477 : Forces 13 101 13 [2,1,0,10,7,6,8,0,11,12,4,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step235855 : Forces 13 101 12 [2,1,0,10,7,6,8,0,11,0,4,5] [] Required := by
  refine splitGap ?_ step331474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331476⟩, True.intro⟩, step331477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235856 : Forces 13 101 12 [2,1,0,10,7,6,8,0,0,11,4,5] [] Required := by
  refine priced 10000 [(3333,p 0xaa2420e1c318818c2),(3334,p 0x264210)] ?_
  decide +kernel

theorem step154388 : Forces 13 101 11 [2,1,0,10,7,6,8,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step235852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235853⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235854⟩, step235855⟩, step235856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154389 : Forces 13 101 11 [2,1,0,0,7,6,8,10,0,0,4,5] [] Required := by
  refine priced 9999 [(476,p 0x1964c4a05a4e252612929134618830c2),(476,p 0x32a92940d1c318818c2),(953,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step235857 : Forces 13 101 12 [2,1,0,0,7,6,8,0,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step235858 : Forces 13 101 12 [2,1,11,0,7,6,8,0,10,0,4,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step331478 : Forces 13 101 13 [2,1,0,11,7,6,8,0,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331479 : Forces 13 101 13 [2,1,12,11,7,6,8,0,10,0,4,5] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step331480 : Forces 13 101 13 [2,1,0,11,7,6,8,12,10,0,4,5] [] Required := by
  refine priced 9997 [(833,p 0x64c524629034618830c2),(2500,p 0x5294)] ?_
  decide +kernel

theorem step331481 : Forces 13 101 13 [2,1,0,11,7,6,8,0,10,12,4,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step235859 : Forces 13 101 12 [2,1,0,11,7,6,8,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step331478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331479⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331480⟩, True.intro⟩, step331481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235860 : Forces 13 101 12 [2,1,0,0,7,6,8,11,10,0,4,5] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step235861 : Forces 13 101 12 [2,1,0,0,7,6,8,0,10,11,4,5] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step154390 : Forces 13 101 11 [2,1,0,0,7,6,8,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step235857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235858⟩, step235859⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235860⟩, True.intro⟩, step235861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154391 : Forces 13 101 11 [2,1,0,0,7,6,8,0,0,10,4,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step91183 : Forces 13 101 10 [2,1,0,0,7,6,8,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step154386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154387⟩, step154388⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154389⟩, step154390⟩, step154391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44097 : Forces 13 101 9 [2,1,0,0,7,6,8,0,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91183
  decide +kernel

theorem step154392 : Forces 13 101 11 [2,1,0,0,7,6,0,8,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step154393 : Forces 13 101 11 [2,1,10,0,7,6,0,8,0,0,4,5] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step154394 : Forces 13 101 11 [2,1,0,10,7,6,0,8,0,0,4,5] [] Required := by
  refine priced 9997 [(278,p 0x1964c4a0b94730939441c834618830c2),(555,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step235862 : Forces 13 101 12 [2,1,0,0,7,6,10,8,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step235863 : Forces 13 101 12 [2,1,11,0,7,6,10,8,0,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step235864 : Forces 13 101 12 [2,1,0,11,7,6,10,8,0,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step331482 : Forces 13 101 13 [2,1,0,0,7,6,10,8,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step331483 : Forces 13 101 13 [2,1,12,0,7,6,10,8,11,0,4,5] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step331484 : Forces 13 101 13 [2,1,0,12,7,6,10,8,11,0,4,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step331485 : Forces 13 101 13 [2,1,0,0,7,6,10,8,11,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step235865 : Forces 13 101 12 [2,1,0,0,7,6,10,8,11,0,4,5] [] Required := by
  refine splitGap ?_ step331482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331483⟩, step331484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235866 : Forces 13 101 12 [2,1,0,0,7,6,10,8,0,11,4,5] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step154395 : Forces 13 101 11 [2,1,0,0,7,6,10,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step235862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235863⟩, step235864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235865⟩, step235866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235867 : Forces 13 101 12 [2,1,0,0,7,6,0,8,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step235868 : Forces 13 101 12 [2,1,11,0,7,6,0,8,10,0,4,5] [] Required := by
  refine priced 16 [(1,p 0xc98a48c520a92730939478c41862083102),(3,p 0x16a50739c2108)] ?_
  decide +kernel

theorem step235869 : Forces 13 101 12 [2,1,0,11,7,6,0,8,10,0,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step331486 : Forces 13 101 13 [2,1,0,0,7,6,11,8,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step331487 : Forces 13 101 13 [2,1,12,0,7,6,11,8,10,0,4,5] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step331488 : Forces 13 101 13 [2,1,0,12,7,6,11,8,10,0,4,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step331489 : Forces 13 101 13 [2,1,0,0,7,6,11,8,10,12,4,5] [] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step235870 : Forces 13 101 12 [2,1,0,0,7,6,11,8,10,0,4,5] [] Required := by
  refine splitGap ?_ step331486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331487⟩, step331488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331490 : Forces 13 101 13 [2,1,0,0,7,6,0,8,10,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step331491 : Forces 13 101 13 [2,1,12,0,7,6,0,8,10,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step331492 : Forces 13 101 13 [2,1,0,12,7,6,0,8,10,11,4,5] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step331493 : Forces 13 101 13 [2,1,0,0,7,6,12,8,10,11,4,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step235871 : Forces 13 101 12 [2,1,0,0,7,6,0,8,10,11,4,5] [] Required := by
  refine splitGap ?_ step331490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331491⟩, step331492⟩, True.intro⟩, True.intro⟩, step331493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154396 : Forces 13 101 11 [2,1,0,0,7,6,0,8,10,0,4,5] [] Required := by
  refine splitGap ?_ step235867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235868⟩, step235869⟩, True.intro⟩, True.intro⟩, step235870⟩, True.intro⟩, True.intro⟩, step235871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235872 : Forces 13 101 12 [2,1,0,0,7,6,0,8,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step235873 : Forces 13 101 12 [2,1,11,0,7,6,0,8,0,10,4,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step331494 : Forces 13 101 13 [2,1,0,11,7,6,0,8,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step331495 : Forces 13 101 13 [2,1,12,11,7,6,0,8,0,10,4,5] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step331496 : Forces 13 101 13 [2,1,0,11,7,6,12,8,0,10,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step443137 : Forces 13 101 16 [2,1,0,11,7,6,0,8,12,10,4,5] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step443138 : Forces 13 101 16 [2,1,15,11,7,6,0,8,12,10,4,5] [] Required := by
  refine collision 2 4 8 11 26 ?_
  decide +kernel

theorem step443139 : Forces 13 101 16 [2,1,0,11,7,6,15,8,12,10,4,5] [] Required := by
  refine collision 3 7 7 12 39 ?_
  decide +kernel

theorem step428864 : Forces 13 101 15 [2,1,0,11,7,6,0,8,12,10,4,5] [] Required := by
  refine splitGap ?_ step443137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443138⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395490 : Forces 13 101 14 [2,1,0,11,7,6,0,8,12,10,4,5] [] Required := by
  refine advance 9 11 ?_ step428864
  decide +kernel

theorem step331497 : Forces 13 101 13 [2,1,0,11,7,6,0,8,12,10,4,5] [] Required := by
  refine advance 4 6 ?_ step395490
  decide +kernel

theorem step235874 : Forces 13 101 12 [2,1,0,11,7,6,0,8,0,10,4,5] [] Required := by
  refine splitGap ?_ step331494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331495⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331496⟩, True.intro⟩, step331497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235875 : Forces 13 101 12 [2,1,0,0,7,6,11,8,0,10,4,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step235876 : Forces 13 101 12 [2,1,0,0,7,6,0,8,11,10,4,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step154397 : Forces 13 101 11 [2,1,0,0,7,6,0,8,0,10,4,5] [] Required := by
  refine splitGap ?_ step235872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235873⟩, step235874⟩, True.intro⟩, True.intro⟩, step235875⟩, True.intro⟩, step235876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91184 : Forces 13 101 10 [2,1,0,0,7,6,0,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step154392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154393⟩, step154394⟩, True.intro⟩, True.intro⟩, step154395⟩, True.intro⟩, step154396⟩, step154397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44098 : Forces 13 101 9 [2,1,0,0,7,6,0,8,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91184
  decide +kernel

theorem step154398 : Forces 13 101 11 [2,1,0,0,7,6,0,0,8,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step154399 : Forces 13 101 11 [2,1,10,0,7,6,0,0,8,0,4,5] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step235877 : Forces 13 101 12 [2,1,0,10,7,6,0,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step235878 : Forces 13 101 12 [2,1,11,10,7,6,0,0,8,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step235879 : Forces 13 101 12 [2,1,0,10,7,6,11,0,8,0,4,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step235880 : Forces 13 101 12 [2,1,0,10,7,6,0,11,8,0,4,5] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520b92730939441c834618830c2),(416,p 0xc98a48c520a92730939439c834618830c2)] ?_
  decide +kernel

theorem step235881 : Forces 13 101 12 [2,1,0,10,7,6,0,0,8,11,4,5] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step154400 : Forces 13 101 11 [2,1,0,10,7,6,0,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step235877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235878⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235879⟩, step235880⟩, True.intro⟩, step235881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235882 : Forces 13 101 12 [2,1,0,0,7,6,10,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step235883 : Forces 13 101 12 [2,1,11,0,7,6,10,0,8,0,4,5] [] Required := by
  refine priced 16 [(1,p 0xc98a499290712830941478c41862083102),(3,p 0x16a5084202108)] ?_
  decide +kernel

theorem step331498 : Forces 13 101 13 [2,1,0,11,7,6,10,0,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331499 : Forces 13 101 13 [2,1,12,11,7,6,10,0,8,0,4,5] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step331500 : Forces 13 101 13 [2,1,0,11,7,6,10,12,8,0,4,5] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step331501 : Forces 13 101 13 [2,1,0,11,7,6,10,0,8,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step235884 : Forces 13 101 12 [2,1,0,11,7,6,10,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step331498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331500⟩, True.intro⟩, step331501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331502 : Forces 13 101 13 [2,1,0,0,7,6,10,11,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step331503 : Forces 13 101 13 [2,1,12,0,7,6,10,11,8,0,4,5] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step331504 : Forces 13 101 13 [2,1,0,12,7,6,10,11,8,0,4,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step331505 : Forces 13 101 13 [2,1,0,0,7,6,10,11,8,12,4,5] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step235885 : Forces 13 101 12 [2,1,0,0,7,6,10,11,8,0,4,5] [] Required := by
  refine splitGap ?_ step331502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331503⟩, step331504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235886 : Forces 13 101 12 [2,1,0,0,7,6,10,0,8,11,4,5] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step154401 : Forces 13 101 11 [2,1,0,0,7,6,10,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step235882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235883⟩, step235884⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235885⟩, True.intro⟩, step235886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235887 : Forces 13 101 12 [2,1,0,0,7,6,0,10,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step235888 : Forces 13 101 12 [2,1,11,0,7,6,0,10,8,0,4,5] [] Required := by
  refine priced 16 [(1,p 0xc98a48c520a92730939478c41862083102),(3,p 0x16a50739c2108)] ?_
  decide +kernel

theorem step235889 : Forces 13 101 12 [2,1,0,11,7,6,0,10,8,0,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step331506 : Forces 13 101 13 [2,1,0,0,7,6,11,10,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step331507 : Forces 13 101 13 [2,1,12,0,7,6,11,10,8,0,4,5] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step331508 : Forces 13 101 13 [2,1,0,12,7,6,11,10,8,0,4,5] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step331509 : Forces 13 101 13 [2,1,0,0,7,6,11,10,8,12,4,5] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step235890 : Forces 13 101 12 [2,1,0,0,7,6,11,10,8,0,4,5] [] Required := by
  refine splitGap ?_ step331506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331507⟩, step331508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331510 : Forces 13 101 13 [2,1,0,0,7,6,0,10,8,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step331511 : Forces 13 101 13 [2,1,12,0,7,6,0,10,8,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step331512 : Forces 13 101 13 [2,1,0,12,7,6,0,10,8,11,4,5] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step331513 : Forces 13 101 13 [2,1,0,0,7,6,12,10,8,11,4,5] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step235891 : Forces 13 101 12 [2,1,0,0,7,6,0,10,8,11,4,5] [] Required := by
  refine splitGap ?_ step331510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331511⟩, step331512⟩, True.intro⟩, True.intro⟩, step331513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154402 : Forces 13 101 11 [2,1,0,0,7,6,0,10,8,0,4,5] [] Required := by
  refine splitGap ?_ step235887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235888⟩, step235889⟩, True.intro⟩, True.intro⟩, step235890⟩, True.intro⟩, True.intro⟩, step235891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154403 : Forces 13 101 11 [2,1,0,0,7,6,0,0,8,10,4,5] [] Required := by
  refine priced 10000 [(1667,p 0x4d11ce60e728d1c318818c2),(1666,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step91185 : Forces 13 101 10 [2,1,0,0,7,6,0,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step154398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154399⟩, step154400⟩, True.intro⟩, True.intro⟩, step154401⟩, step154402⟩, True.intro⟩, step154403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44099 : Forces 13 101 9 [2,1,0,0,7,6,0,0,8,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91185
  decide +kernel

theorem step154404 : Forces 13 101 11 [2,1,0,0,7,6,0,0,0,8,4,5] [10] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step154405 : Forces 13 101 11 [2,1,10,0,7,6,0,0,0,8,4,5] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step154406 : Forces 13 101 11 [2,1,0,10,7,6,0,0,0,8,4,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step154407 : Forces 13 101 11 [2,1,0,0,7,6,10,0,0,8,4,5] [] Required := by
  refine priced 9 [(1,p 0x2e990838d1c318818c2),(1,p 0x2a890838d1c318818c2),(1,p 0x2a890838b1c318818c2),(1,p 0x4c84202108)] ?_
  decide +kernel

theorem step235892 : Forces 13 101 12 [2,1,0,0,7,6,0,10,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step235893 : Forces 13 101 12 [2,1,11,0,7,6,0,10,0,8,4,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step428865 : Forces 13 101 15 [2,1,0,11,7,6,0,10,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step428866 : Forces 13 101 15 [2,1,14,11,7,6,0,10,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step428867 : Forces 13 101 15 [2,1,0,11,7,6,14,10,0,8,4,5] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step428868 : Forces 13 101 15 [2,1,0,11,7,6,0,10,14,8,4,5] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step395491 : Forces 13 101 14 [2,1,0,11,7,6,0,10,0,8,4,5] [] Required := by
  refine splitGap ?_ step428865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428866⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428867⟩, True.intro⟩, step428868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331514 : Forces 13 101 13 [2,1,0,11,7,6,0,10,0,8,4,5] [] Required := by
  refine advance 4 6 ?_ step395491
  decide +kernel

theorem step235894 : Forces 13 101 12 [2,1,0,11,7,6,0,10,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step331514
  decide +kernel

theorem step235895 : Forces 13 101 12 [2,1,0,0,7,6,11,10,0,8,4,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step235896 : Forces 13 101 12 [2,1,0,0,7,6,0,10,11,8,4,5] [] Required := by
  refine priced 3 [(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step154408 : Forces 13 101 11 [2,1,0,0,7,6,0,10,0,8,4,5] [] Required := by
  refine splitGap ?_ step235892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235893⟩, step235894⟩, True.intro⟩, True.intro⟩, step235895⟩, True.intro⟩, step235896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154409 : Forces 13 101 11 [2,1,0,0,7,6,0,0,10,8,4,5] [] Required := by
  refine priced 3 [(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step91186 : Forces 13 101 10 [2,1,0,0,7,6,0,0,0,8,4,5] [] Required := by
  refine splitGap ?_ step154404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154405⟩, step154406⟩, True.intro⟩, True.intro⟩, step154407⟩, step154408⟩, step154409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44100 : Forces 13 101 9 [2,1,0,0,7,6,0,0,0,8,4,5] [] Required := by
  refine advance 10 12 ?_ step91186
  decide +kernel

theorem step19667 : Forces 13 101 8 [2,1,0,0,7,6,0,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step44094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44095⟩, step44096⟩, True.intro⟩, True.intro⟩, step44097⟩, step44098⟩, step44099⟩, step44100⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
