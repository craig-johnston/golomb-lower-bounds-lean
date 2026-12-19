import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22809 : Forces 13 101 9 [1,2,0,0,6,7,0,0,0,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step22810 : Forces 13 101 9 [1,2,8,0,6,7,0,0,0,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x55344739c2108)] ?_
  decide +kernel

theorem step22811 : Forces 13 101 9 [1,2,0,8,6,7,0,0,0,0,4,5] [] Required := by
  refine priced 10001 [(455,p 0x32cb2992730839439c834618830c2),(454,p 0x32caa990730839439c834518828c2),(455,p 0x2e9a239ce),(1818,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step101534 : Forces 13 101 11 [1,2,0,0,6,7,8,0,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step101535 : Forces 13 101 11 [1,2,10,0,6,7,8,0,0,0,4,5] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step166801 : Forces 13 101 12 [1,2,0,10,6,7,8,0,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step166802 : Forces 13 101 12 [1,2,11,10,6,7,8,0,0,0,4,5] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step253901 : Forces 13 101 13 [1,2,0,10,6,7,8,11,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step253902 : Forces 13 101 13 [1,2,12,10,6,7,8,11,0,0,4,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step253903 : Forces 13 101 13 [1,2,0,10,6,7,8,11,12,0,4,5] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step253904 : Forces 13 101 13 [1,2,0,10,6,7,8,11,0,12,4,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step166803 : Forces 13 101 12 [1,2,0,10,6,7,8,11,0,0,4,5] [] Required := by
  refine splitGap ?_ step253901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253903⟩, step253904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253905 : Forces 13 101 13 [1,2,0,10,6,7,8,0,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step253906 : Forces 13 101 13 [1,2,12,10,6,7,8,0,11,0,4,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step253907 : Forces 13 101 13 [1,2,0,10,6,7,8,12,11,0,4,5] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step253908 : Forces 13 101 13 [1,2,0,10,6,7,8,0,11,12,4,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step166804 : Forces 13 101 12 [1,2,0,10,6,7,8,0,11,0,4,5] [] Required := by
  refine splitGap ?_ step253905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253907⟩, True.intro⟩, step253908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166805 : Forces 13 101 12 [1,2,0,10,6,7,8,0,0,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step101536 : Forces 13 101 11 [1,2,0,10,6,7,8,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step166801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166802⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166803⟩, step166804⟩, step166805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166806 : Forces 13 101 12 [1,2,0,0,6,7,8,10,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step166807 : Forces 13 101 12 [1,2,11,0,6,7,8,10,0,0,4,5] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step253909 : Forces 13 101 13 [1,2,0,11,6,7,8,10,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step253910 : Forces 13 101 13 [1,2,12,11,6,7,8,10,0,0,4,5] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step253911 : Forces 13 101 13 [1,2,0,11,6,7,8,10,12,0,4,5] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c5205a8e34618830c2),(834,p 0x5294)] ?_
  decide +kernel

theorem step253912 : Forces 13 101 13 [1,2,0,11,6,7,8,10,0,12,4,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step166808 : Forces 13 101 12 [1,2,0,11,6,7,8,10,0,0,4,5] [] Required := by
  refine splitGap ?_ step253909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253911⟩, step253912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166809 : Forces 13 101 12 [1,2,0,0,6,7,8,10,11,0,4,5] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step166810 : Forces 13 101 12 [1,2,0,0,6,7,8,10,0,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step101537 : Forces 13 101 11 [1,2,0,0,6,7,8,10,0,0,4,5] [] Required := by
  refine splitGap ?_ step166806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166807⟩, step166808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166809⟩, step166810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166811 : Forces 13 101 12 [1,2,0,0,6,7,8,0,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step166812 : Forces 13 101 12 [1,2,11,0,6,7,8,0,10,0,4,5] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step253913 : Forces 13 101 13 [1,2,0,11,6,7,8,0,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step253914 : Forces 13 101 13 [1,2,12,11,6,7,8,0,10,0,4,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step404180 : Forces 13 101 15 [1,2,0,11,6,7,8,12,10,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404181 : Forces 13 101 15 [1,2,14,11,6,7,8,12,10,0,4,5] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step404182 : Forces 13 101 15 [1,2,0,11,6,7,8,12,10,14,4,5] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step349567 : Forces 13 101 14 [1,2,0,11,6,7,8,12,10,0,4,5] [] Required := by
  refine splitGap ?_ step404180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253915 : Forces 13 101 13 [1,2,0,11,6,7,8,12,10,0,4,5] [] Required := by
  refine advance 4 6 ?_ step349567
  decide +kernel

theorem step253916 : Forces 13 101 13 [1,2,0,11,6,7,8,0,10,12,4,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step166813 : Forces 13 101 12 [1,2,0,11,6,7,8,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step253913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253915⟩, True.intro⟩, step253916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166814 : Forces 13 101 12 [1,2,0,0,6,7,8,11,10,0,4,5] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step166815 : Forces 13 101 12 [1,2,0,0,6,7,8,0,10,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step101538 : Forces 13 101 11 [1,2,0,0,6,7,8,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step166811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166812⟩, step166813⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166814⟩, True.intro⟩, step166815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101539 : Forces 13 101 11 [1,2,0,0,6,7,8,0,0,10,4,5] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(3334,p 0x4c84202108)] ?_
  decide +kernel

theorem step51254 : Forces 13 101 10 [1,2,0,0,6,7,8,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step101534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101535⟩, step101536⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101537⟩, step101538⟩, step101539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22812 : Forces 13 101 9 [1,2,0,0,6,7,8,0,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51254
  decide +kernel

theorem step101540 : Forces 13 101 11 [1,2,0,0,6,7,0,8,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step101541 : Forces 13 101 11 [1,2,10,0,6,7,0,8,0,0,4,5] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step166816 : Forces 13 101 12 [1,2,0,10,6,7,0,8,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step166817 : Forces 13 101 12 [1,2,11,10,6,7,0,8,0,0,4,5] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step166818 : Forces 13 101 12 [1,2,0,10,6,7,11,8,0,0,4,5] [] Required := by
  refine priced 12 [(1,p 0x65931281493894984a4a34618830c2)] ?_
  decide +kernel

theorem step166819 : Forces 13 101 12 [1,2,0,10,6,7,0,8,11,0,4,5] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step253917 : Forces 13 101 13 [1,2,0,10,6,7,0,8,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step253918 : Forces 13 101 13 [1,2,12,10,6,7,0,8,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step253919 : Forces 13 101 13 [1,2,0,10,6,7,12,8,0,11,4,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step253920 : Forces 13 101 13 [1,2,0,10,6,7,0,8,12,11,4,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step166820 : Forces 13 101 12 [1,2,0,10,6,7,0,8,0,11,4,5] [] Required := by
  refine splitGap ?_ step253917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253918⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253919⟩, True.intro⟩, step253920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101542 : Forces 13 101 11 [1,2,0,10,6,7,0,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step166816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166818⟩, True.intro⟩, step166819⟩, step166820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166821 : Forces 13 101 12 [1,2,0,0,6,7,10,8,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step166822 : Forces 13 101 12 [1,2,11,0,6,7,10,8,0,0,4,5] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step166823 : Forces 13 101 12 [1,2,0,11,6,7,10,8,0,0,4,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step253921 : Forces 13 101 13 [1,2,0,0,6,7,10,8,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step253922 : Forces 13 101 13 [1,2,12,0,6,7,10,8,11,0,4,5] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step253923 : Forces 13 101 13 [1,2,0,12,6,7,10,8,11,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step253924 : Forces 13 101 13 [1,2,0,0,6,7,10,8,11,12,4,5] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step166824 : Forces 13 101 12 [1,2,0,0,6,7,10,8,11,0,4,5] [] Required := by
  refine splitGap ?_ step253921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253922⟩, step253923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253925 : Forces 13 101 13 [1,2,0,0,6,7,10,8,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step253926 : Forces 13 101 13 [1,2,12,0,6,7,10,8,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step253927 : Forces 13 101 13 [1,2,0,12,6,7,10,8,0,11,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step253928 : Forces 13 101 13 [1,2,0,0,6,7,10,8,12,11,4,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step166825 : Forces 13 101 12 [1,2,0,0,6,7,10,8,0,11,4,5] [] Required := by
  refine splitGap ?_ step253925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253926⟩, step253927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101543 : Forces 13 101 11 [1,2,0,0,6,7,10,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step166821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166822⟩, step166823⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166824⟩, step166825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166826 : Forces 13 101 12 [1,2,0,0,6,7,0,8,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step166827 : Forces 13 101 12 [1,2,11,0,6,7,0,8,10,0,4,5] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step253929 : Forces 13 101 13 [1,2,0,11,6,7,0,8,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step253930 : Forces 13 101 13 [1,2,12,11,6,7,0,8,10,0,4,5] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step253931 : Forces 13 101 13 [1,2,0,11,6,7,12,8,10,0,4,5] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c5205a8e34618830c2),(834,p 0x5294)] ?_
  decide +kernel

theorem step404183 : Forces 13 101 15 [1,2,0,11,6,7,0,8,10,12,4,5] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step404184 : Forces 13 101 15 [1,2,14,11,6,7,0,8,10,12,4,5] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step404185 : Forces 13 101 15 [1,2,0,11,6,7,14,8,10,12,4,5] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step349568 : Forces 13 101 14 [1,2,0,11,6,7,0,8,10,12,4,5] [] Required := by
  refine splitGap ?_ step404183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404184⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253932 : Forces 13 101 13 [1,2,0,11,6,7,0,8,10,12,4,5] [] Required := by
  refine advance 4 6 ?_ step349568
  decide +kernel

theorem step166828 : Forces 13 101 12 [1,2,0,11,6,7,0,8,10,0,4,5] [] Required := by
  refine splitGap ?_ step253929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253930⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253931⟩, True.intro⟩, True.intro⟩, step253932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166829 : Forces 13 101 12 [1,2,0,0,6,7,11,8,10,0,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step253933 : Forces 13 101 13 [1,2,0,0,6,7,0,8,10,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step253934 : Forces 13 101 13 [1,2,12,0,6,7,0,8,10,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step253935 : Forces 13 101 13 [1,2,0,12,6,7,0,8,10,11,4,5] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step253936 : Forces 13 101 13 [1,2,0,0,6,7,12,8,10,11,4,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step166830 : Forces 13 101 12 [1,2,0,0,6,7,0,8,10,11,4,5] [] Required := by
  refine splitGap ?_ step253933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253934⟩, step253935⟩, True.intro⟩, True.intro⟩, step253936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101544 : Forces 13 101 11 [1,2,0,0,6,7,0,8,10,0,4,5] [] Required := by
  refine splitGap ?_ step166826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166827⟩, step166828⟩, True.intro⟩, True.intro⟩, step166829⟩, True.intro⟩, True.intro⟩, step166830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166831 : Forces 13 101 12 [1,2,0,0,6,7,0,8,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step166832 : Forces 13 101 12 [1,2,11,0,6,7,0,8,0,10,4,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step253937 : Forces 13 101 13 [1,2,0,11,6,7,0,8,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step253938 : Forces 13 101 13 [1,2,12,11,6,7,0,8,0,10,4,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step253939 : Forces 13 101 13 [1,2,0,11,6,7,12,8,0,10,4,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step432287 : Forces 13 101 16 [1,2,0,11,6,7,0,8,12,10,4,5] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step432288 : Forces 13 101 16 [1,2,15,11,6,7,0,8,12,10,4,5] [] Required := by
  refine collision 2 4 8 11 26 ?_
  decide +kernel

theorem step432289 : Forces 13 101 16 [1,2,0,11,6,7,15,8,12,10,4,5] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step404186 : Forces 13 101 15 [1,2,0,11,6,7,0,8,12,10,4,5] [] Required := by
  refine splitGap ?_ step432287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432288⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349569 : Forces 13 101 14 [1,2,0,11,6,7,0,8,12,10,4,5] [] Required := by
  refine advance 9 11 ?_ step404186
  decide +kernel

theorem step253940 : Forces 13 101 13 [1,2,0,11,6,7,0,8,12,10,4,5] [] Required := by
  refine advance 4 6 ?_ step349569
  decide +kernel

theorem step166833 : Forces 13 101 12 [1,2,0,11,6,7,0,8,0,10,4,5] [] Required := by
  refine splitGap ?_ step253937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253938⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253939⟩, True.intro⟩, step253940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166834 : Forces 13 101 12 [1,2,0,0,6,7,11,8,0,10,4,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step166835 : Forces 13 101 12 [1,2,0,0,6,7,0,8,11,10,4,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step101545 : Forces 13 101 11 [1,2,0,0,6,7,0,8,0,10,4,5] [] Required := by
  refine splitGap ?_ step166831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166832⟩, step166833⟩, True.intro⟩, True.intro⟩, step166834⟩, True.intro⟩, step166835⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51255 : Forces 13 101 10 [1,2,0,0,6,7,0,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step101540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101541⟩, step101542⟩, True.intro⟩, True.intro⟩, step101543⟩, True.intro⟩, step101544⟩, step101545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22813 : Forces 13 101 9 [1,2,0,0,6,7,0,8,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51255
  decide +kernel

theorem step101546 : Forces 13 101 11 [1,2,0,0,6,7,0,0,8,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step101547 : Forces 13 101 11 [1,2,10,0,6,7,0,0,8,0,4,5] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step166836 : Forces 13 101 12 [1,2,0,10,6,7,0,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step166837 : Forces 13 101 12 [1,2,11,10,6,7,0,0,8,0,4,5] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step253941 : Forces 13 101 13 [1,2,0,10,6,7,11,0,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step253942 : Forces 13 101 13 [1,2,12,10,6,7,11,0,8,0,4,5] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step253943 : Forces 13 101 13 [1,2,0,10,6,7,11,12,8,0,4,5] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step253944 : Forces 13 101 13 [1,2,0,10,6,7,11,0,8,12,4,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step166838 : Forces 13 101 12 [1,2,0,10,6,7,11,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step253941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253942⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253943⟩, True.intro⟩, step253944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253945 : Forces 13 101 13 [1,2,0,10,6,7,0,11,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step253946 : Forces 13 101 13 [1,2,12,10,6,7,0,11,8,0,4,5] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step253947 : Forces 13 101 13 [1,2,0,10,6,7,12,11,8,0,4,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step253948 : Forces 13 101 13 [1,2,0,10,6,7,0,11,8,12,4,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step166839 : Forces 13 101 12 [1,2,0,10,6,7,0,11,8,0,4,5] [] Required := by
  refine splitGap ?_ step253945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253946⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253947⟩, True.intro⟩, True.intro⟩, step253948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166840 : Forces 13 101 12 [1,2,0,10,6,7,0,0,8,11,4,5] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step101548 : Forces 13 101 11 [1,2,0,10,6,7,0,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step166836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166838⟩, step166839⟩, True.intro⟩, step166840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166841 : Forces 13 101 12 [1,2,0,0,6,7,10,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step166842 : Forces 13 101 12 [1,2,11,0,6,7,10,0,8,0,4,5] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step166843 : Forces 13 101 12 [1,2,0,11,6,7,10,0,8,0,4,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step253949 : Forces 13 101 13 [1,2,0,0,6,7,10,11,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step444553 : Forces 13 101 17 [1,2,12,0,6,7,10,11,8,0,4,5] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444554 : Forces 13 101 17 [1,2,12,16,6,7,10,11,8,0,4,5] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step444555 : Forces 13 101 17 [1,2,12,0,6,7,10,11,8,16,4,5] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step432290 : Forces 13 101 16 [1,2,12,0,6,7,10,11,8,0,4,5] [] Required := by
  refine splitGap ?_ step444553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404187 : Forces 13 101 15 [1,2,12,0,6,7,10,11,8,0,4,5] [] Required := by
  refine advance 0 3 ?_ step432290
  decide +kernel

theorem step349570 : Forces 13 101 14 [1,2,12,0,6,7,10,11,8,0,4,5] [] Required := by
  refine advance 1 3 ?_ step404187
  decide +kernel

theorem step253950 : Forces 13 101 13 [1,2,12,0,6,7,10,11,8,0,4,5] [] Required := by
  refine advance 4 6 ?_ step349570
  decide +kernel

theorem step404188 : Forces 13 101 15 [1,2,0,12,6,7,10,11,8,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404189 : Forces 13 101 15 [1,2,14,12,6,7,10,11,8,0,4,5] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step404190 : Forces 13 101 15 [1,2,0,12,6,7,10,11,8,14,4,5] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step349571 : Forces 13 101 14 [1,2,0,12,6,7,10,11,8,0,4,5] [] Required := by
  refine splitGap ?_ step404188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253951 : Forces 13 101 13 [1,2,0,12,6,7,10,11,8,0,4,5] [] Required := by
  refine advance 4 6 ?_ step349571
  decide +kernel

theorem step253952 : Forces 13 101 13 [1,2,0,0,6,7,10,11,8,12,4,5] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step166844 : Forces 13 101 12 [1,2,0,0,6,7,10,11,8,0,4,5] [] Required := by
  refine splitGap ?_ step253949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253950⟩, step253951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166845 : Forces 13 101 12 [1,2,0,0,6,7,10,0,8,11,4,5] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step101549 : Forces 13 101 11 [1,2,0,0,6,7,10,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step166841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166842⟩, step166843⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166844⟩, True.intro⟩, step166845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166846 : Forces 13 101 12 [1,2,0,0,6,7,0,10,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step166847 : Forces 13 101 12 [1,2,11,0,6,7,0,10,8,0,4,5] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step253953 : Forces 13 101 13 [1,2,0,11,6,7,0,10,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step253954 : Forces 13 101 13 [1,2,12,11,6,7,0,10,8,0,4,5] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step253955 : Forces 13 101 13 [1,2,0,11,6,7,12,10,8,0,4,5] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c5205a8e34618830c2),(834,p 0x5294)] ?_
  decide +kernel

theorem step253956 : Forces 13 101 13 [1,2,0,11,6,7,0,10,8,12,4,5] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step166848 : Forces 13 101 12 [1,2,0,11,6,7,0,10,8,0,4,5] [] Required := by
  refine splitGap ?_ step253953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253954⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253955⟩, True.intro⟩, True.intro⟩, step253956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166849 : Forces 13 101 12 [1,2,0,0,6,7,11,10,8,0,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step253957 : Forces 13 101 13 [1,2,0,0,6,7,0,10,8,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step253958 : Forces 13 101 13 [1,2,12,0,6,7,0,10,8,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step253959 : Forces 13 101 13 [1,2,0,12,6,7,0,10,8,11,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step253960 : Forces 13 101 13 [1,2,0,0,6,7,12,10,8,11,4,5] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step166850 : Forces 13 101 12 [1,2,0,0,6,7,0,10,8,11,4,5] [] Required := by
  refine splitGap ?_ step253957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253958⟩, step253959⟩, True.intro⟩, True.intro⟩, step253960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101550 : Forces 13 101 11 [1,2,0,0,6,7,0,10,8,0,4,5] [] Required := by
  refine splitGap ?_ step166846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166847⟩, step166848⟩, True.intro⟩, True.intro⟩, step166849⟩, True.intro⟩, True.intro⟩, step166850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166851 : Forces 13 101 12 [1,2,0,0,6,7,0,0,8,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step166852 : Forces 13 101 12 [1,2,11,0,6,7,0,0,8,10,4,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step166853 : Forces 13 101 12 [1,2,0,11,6,7,0,0,8,10,4,5] [] Required := by
  refine priced 10000 [(3333,p 0x99e39cc1c318818c2),(3334,p 0x2239ce)] ?_
  decide +kernel

theorem step166854 : Forces 13 101 12 [1,2,0,0,6,7,11,0,8,10,4,5] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step166855 : Forces 13 101 12 [1,2,0,0,6,7,0,11,8,10,4,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step101551 : Forces 13 101 11 [1,2,0,0,6,7,0,0,8,10,4,5] [] Required := by
  refine splitGap ?_ step166851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166852⟩, step166853⟩, True.intro⟩, True.intro⟩, step166854⟩, step166855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51256 : Forces 13 101 10 [1,2,0,0,6,7,0,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step101546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101547⟩, step101548⟩, True.intro⟩, True.intro⟩, step101549⟩, step101550⟩, True.intro⟩, step101551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22814 : Forces 13 101 9 [1,2,0,0,6,7,0,0,8,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51256
  decide +kernel

theorem step101552 : Forces 13 101 11 [1,2,0,0,6,7,0,0,0,8,4,5] [10] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step101553 : Forces 13 101 11 [1,2,10,0,6,7,0,0,0,8,4,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step101554 : Forces 13 101 11 [1,2,0,10,6,7,0,0,0,8,4,5] [] Required := by
  refine priced 10000 [(3333,p 0x9a239ce1c318818c2),(6667,p 0x9a239ce)] ?_
  decide +kernel

theorem step101555 : Forces 13 101 11 [1,2,0,0,6,7,10,0,0,8,4,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step166856 : Forces 13 101 12 [1,2,0,0,6,7,0,10,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step166857 : Forces 13 101 12 [1,2,11,0,6,7,0,10,0,8,4,5] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step166858 : Forces 13 101 12 [1,2,0,11,6,7,0,10,0,8,4,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step166859 : Forces 13 101 12 [1,2,0,0,6,7,11,10,0,8,4,5] [] Required := by
  refine priced 10000 [(1111,p 0xb92940b1c318818c2),(2222,p 0x12948b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step166860 : Forces 13 101 12 [1,2,0,0,6,7,0,10,11,8,4,5] [] Required := by
  refine priced 10000 [(3333,p 0x88e730b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step101556 : Forces 13 101 11 [1,2,0,0,6,7,0,10,0,8,4,5] [] Required := by
  refine splitGap ?_ step166856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166857⟩, step166858⟩, True.intro⟩, True.intro⟩, step166859⟩, True.intro⟩, step166860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101557 : Forces 13 101 11 [1,2,0,0,6,7,0,0,10,8,4,5] [] Required := by
  refine priced 10000 [(1667,p 0x2688e730d1c318818c2),(1666,p 0x2678e730b1c318818c2),(1667,p 0x44739c2108)] ?_
  decide +kernel

theorem step51257 : Forces 13 101 10 [1,2,0,0,6,7,0,0,0,8,4,5] [] Required := by
  refine splitGap ?_ step101552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101553⟩, step101554⟩, True.intro⟩, True.intro⟩, step101555⟩, step101556⟩, step101557⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22815 : Forces 13 101 9 [1,2,0,0,6,7,0,0,0,8,4,5] [] Required := by
  refine advance 10 12 ?_ step51257
  decide +kernel

theorem step10632 : Forces 13 101 8 [1,2,0,0,6,7,0,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step22809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22810⟩, step22811⟩, True.intro⟩, True.intro⟩, step22812⟩, step22813⟩, step22814⟩, step22815⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
