import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step96941 : Forces 13 101 10 [3,1,0,8,0,6,0,0,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step96942 : Forces 13 101 10 [3,1,9,8,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step162210 : Forces 13 101 11 [3,1,0,8,9,6,0,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step162211 : Forces 13 101 11 [3,1,10,8,9,6,0,0,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step247732 : Forces 13 101 12 [3,1,0,8,9,6,10,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step247733 : Forces 13 101 12 [3,1,11,8,9,6,10,0,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step344298 : Forces 13 101 13 [3,1,0,8,9,6,10,11,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step344299 : Forces 13 101 13 [3,1,12,8,9,6,10,11,0,0,5,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step344300 : Forces 13 101 13 [3,1,0,8,9,6,10,11,12,0,5,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step344301 : Forces 13 101 13 [3,1,0,8,9,6,10,11,0,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step247734 : Forces 13 101 12 [3,1,0,8,9,6,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step344298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344300⟩, step344301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344302 : Forces 13 101 13 [3,1,0,8,9,6,10,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step344303 : Forces 13 101 13 [3,1,12,8,9,6,10,0,11,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step344304 : Forces 13 101 13 [3,1,0,8,9,6,10,12,11,0,5,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step344305 : Forces 13 101 13 [3,1,0,8,9,6,10,0,11,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step247735 : Forces 13 101 12 [3,1,0,8,9,6,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step344302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344304⟩, True.intro⟩, step344305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247736 : Forces 13 101 12 [3,1,0,8,9,6,10,0,0,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step162212 : Forces 13 101 11 [3,1,0,8,9,6,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step247732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247734⟩, step247735⟩, step247736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247737 : Forces 13 101 12 [3,1,0,8,9,6,0,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step247738 : Forces 13 101 12 [3,1,11,8,9,6,0,10,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step247739 : Forces 13 101 12 [3,1,0,8,9,6,11,10,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step344306 : Forces 13 101 13 [3,1,0,8,9,6,0,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step344307 : Forces 13 101 13 [3,1,12,8,9,6,0,10,11,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step401671 : Forces 13 101 14 [3,1,0,8,9,6,12,10,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401672 : Forces 13 101 14 [3,1,13,8,9,6,12,10,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step401673 : Forces 13 101 14 [3,1,0,8,9,6,12,10,11,13,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step344308 : Forces 13 101 13 [3,1,0,8,9,6,12,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step401671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344309 : Forces 13 101 13 [3,1,0,8,9,6,0,10,11,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step247740 : Forces 13 101 12 [3,1,0,8,9,6,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step344306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344307⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344308⟩, True.intro⟩, True.intro⟩, step344309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344310 : Forces 13 101 13 [3,1,0,8,9,6,0,10,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step344311 : Forces 13 101 13 [3,1,12,8,9,6,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step344312 : Forces 13 101 13 [3,1,0,8,9,6,12,10,0,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step344313 : Forces 13 101 13 [3,1,0,8,9,6,0,10,12,11,5,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step247741 : Forces 13 101 12 [3,1,0,8,9,6,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step344310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344311⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344312⟩, True.intro⟩, step344313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162213 : Forces 13 101 11 [3,1,0,8,9,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step247737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247738⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247739⟩, True.intro⟩, step247740⟩, step247741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247742 : Forces 13 101 12 [3,1,0,8,9,6,0,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step247743 : Forces 13 101 12 [3,1,11,8,9,6,0,0,10,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step247744 : Forces 13 101 12 [3,1,0,8,9,6,11,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step344314 : Forces 13 101 13 [3,1,0,8,9,6,0,11,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step344315 : Forces 13 101 13 [3,1,12,8,9,6,0,11,10,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step344316 : Forces 13 101 13 [3,1,0,8,9,6,12,11,10,0,5,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step344317 : Forces 13 101 13 [3,1,0,8,9,6,0,11,10,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step247745 : Forces 13 101 12 [3,1,0,8,9,6,0,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step344314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344315⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344316⟩, True.intro⟩, True.intro⟩, step344317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344318 : Forces 13 101 13 [3,1,0,8,9,6,0,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step344319 : Forces 13 101 13 [3,1,12,8,9,6,0,0,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step344320 : Forces 13 101 13 [3,1,0,8,9,6,12,0,10,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step401674 : Forces 13 101 14 [3,1,0,8,9,6,0,12,10,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step401675 : Forces 13 101 14 [3,1,13,8,9,6,0,12,10,11,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step401676 : Forces 13 101 14 [3,1,0,8,9,6,13,12,10,11,5,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step344321 : Forces 13 101 13 [3,1,0,8,9,6,0,12,10,11,5,2] [] Required := by
  refine splitGap ?_ step401674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401675⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247746 : Forces 13 101 12 [3,1,0,8,9,6,0,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step344318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344319⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344320⟩, step344321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162214 : Forces 13 101 11 [3,1,0,8,9,6,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step247742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247743⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247744⟩, step247745⟩, True.intro⟩, step247746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162215 : Forces 13 101 11 [3,1,0,8,9,6,0,0,0,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step96943 : Forces 13 101 10 [3,1,0,8,9,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step162210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162211⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162212⟩, step162213⟩, step162214⟩, step162215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162216 : Forces 13 101 11 [3,1,0,8,0,6,9,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step162217 : Forces 13 101 11 [3,1,10,8,0,6,9,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step247747 : Forces 13 101 12 [3,1,0,8,10,6,9,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step247748 : Forces 13 101 12 [3,1,11,8,10,6,9,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step344322 : Forces 13 101 13 [3,1,0,8,10,6,9,11,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step344323 : Forces 13 101 13 [3,1,12,8,10,6,9,11,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step401677 : Forces 13 101 14 [3,1,0,8,10,6,9,11,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401678 : Forces 13 101 14 [3,1,13,8,10,6,9,11,12,0,5,2] [] Required := by
  refine collision 1 5 6 9 32 ?_
  decide +kernel

theorem step401679 : Forces 13 101 14 [3,1,0,8,10,6,9,11,12,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step344324 : Forces 13 101 13 [3,1,0,8,10,6,9,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step401677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401680 : Forces 13 101 14 [3,1,0,8,10,6,9,11,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step401681 : Forces 13 101 14 [3,1,13,8,10,6,9,11,0,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step401682 : Forces 13 101 14 [3,1,0,8,10,6,9,11,13,12,5,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step344325 : Forces 13 101 13 [3,1,0,8,10,6,9,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step401680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247749 : Forces 13 101 12 [3,1,0,8,10,6,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step344322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344324⟩, step344325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344326 : Forces 13 101 13 [3,1,0,8,10,6,9,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step344327 : Forces 13 101 13 [3,1,12,8,10,6,9,0,11,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step401683 : Forces 13 101 14 [3,1,0,8,10,6,9,12,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401684 : Forces 13 101 14 [3,1,13,8,10,6,9,12,11,0,5,2] [] Required := by
  refine collision 1 5 6 9 32 ?_
  decide +kernel

theorem step401685 : Forces 13 101 14 [3,1,0,8,10,6,9,12,11,13,5,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step344328 : Forces 13 101 13 [3,1,0,8,10,6,9,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step401683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401686 : Forces 13 101 14 [3,1,0,8,10,6,9,0,11,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step401687 : Forces 13 101 14 [3,1,13,8,10,6,9,0,11,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step401688 : Forces 13 101 14 [3,1,0,8,10,6,9,13,11,12,5,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step344329 : Forces 13 101 13 [3,1,0,8,10,6,9,0,11,12,5,2] [] Required := by
  refine splitGap ?_ step401686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401687⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247750 : Forces 13 101 12 [3,1,0,8,10,6,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step344326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344328⟩, True.intro⟩, step344329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247751 : Forces 13 101 12 [3,1,0,8,10,6,9,0,0,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step162218 : Forces 13 101 11 [3,1,0,8,10,6,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step247747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247749⟩, step247750⟩, step247751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247752 : Forces 13 101 12 [3,1,0,8,0,6,9,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step247753 : Forces 13 101 12 [3,1,11,8,0,6,9,10,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step247754 : Forces 13 101 12 [3,1,0,8,11,6,9,10,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step344330 : Forces 13 101 13 [3,1,0,8,0,6,9,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step344331 : Forces 13 101 13 [3,1,12,8,0,6,9,10,11,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step401689 : Forces 13 101 14 [3,1,0,8,12,6,9,10,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401690 : Forces 13 101 14 [3,1,13,8,12,6,9,10,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step401691 : Forces 13 101 14 [3,1,0,8,12,6,9,10,11,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step344332 : Forces 13 101 13 [3,1,0,8,12,6,9,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step401689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401690⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344333 : Forces 13 101 13 [3,1,0,8,0,6,9,10,11,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247755 : Forces 13 101 12 [3,1,0,8,0,6,9,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step344330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344331⟩, True.intro⟩, step344332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344334 : Forces 13 101 13 [3,1,0,8,0,6,9,10,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step344335 : Forces 13 101 13 [3,1,12,8,0,6,9,10,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step344336 : Forces 13 101 13 [3,1,0,8,12,6,9,10,0,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step401692 : Forces 13 101 14 [3,1,0,8,0,6,9,10,12,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step401693 : Forces 13 101 14 [3,1,13,8,0,6,9,10,12,11,5,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step401694 : Forces 13 101 14 [3,1,0,8,13,6,9,10,12,11,5,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step344337 : Forces 13 101 13 [3,1,0,8,0,6,9,10,12,11,5,2] [] Required := by
  refine splitGap ?_ step401692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401693⟩, True.intro⟩, step401694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247756 : Forces 13 101 12 [3,1,0,8,0,6,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step344334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344335⟩, True.intro⟩, step344336⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344337⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162219 : Forces 13 101 11 [3,1,0,8,0,6,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step247752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247753⟩, True.intro⟩, step247754⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247755⟩, step247756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247757 : Forces 13 101 12 [3,1,0,8,0,6,9,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step247758 : Forces 13 101 12 [3,1,11,8,0,6,9,0,10,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step344338 : Forces 13 101 13 [3,1,0,8,11,6,9,0,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step344339 : Forces 13 101 13 [3,1,12,8,11,6,9,0,10,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step401695 : Forces 13 101 14 [3,1,0,8,11,6,9,12,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401696 : Forces 13 101 14 [3,1,13,8,11,6,9,12,10,0,5,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step431170 : Forces 13 101 15 [3,1,0,8,11,6,9,12,10,13,5,2] [14] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step431171 : Forces 13 101 15 [3,1,14,8,11,6,9,12,10,13,5,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step401697 : Forces 13 101 14 [3,1,0,8,11,6,9,12,10,13,5,2] [] Required := by
  refine splitGap ?_ step431170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431171⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344340 : Forces 13 101 13 [3,1,0,8,11,6,9,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step401695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344341 : Forces 13 101 13 [3,1,0,8,11,6,9,0,10,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step247759 : Forces 13 101 12 [3,1,0,8,11,6,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step344338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344340⟩, True.intro⟩, step344341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344342 : Forces 13 101 13 [3,1,0,8,0,6,9,11,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step344343 : Forces 13 101 13 [3,1,12,8,0,6,9,11,10,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step344344 : Forces 13 101 13 [3,1,0,8,12,6,9,11,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step401698 : Forces 13 101 14 [3,1,0,8,0,6,9,11,10,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step401699 : Forces 13 101 14 [3,1,13,8,0,6,9,11,10,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step401700 : Forces 13 101 14 [3,1,0,8,13,6,9,11,10,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step344345 : Forces 13 101 13 [3,1,0,8,0,6,9,11,10,12,5,2] [] Required := by
  refine splitGap ?_ step401698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401699⟩, True.intro⟩, step401700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247760 : Forces 13 101 12 [3,1,0,8,0,6,9,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step344342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344343⟩, True.intro⟩, step344344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344346 : Forces 13 101 13 [3,1,0,8,0,6,9,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step344347 : Forces 13 101 13 [3,1,12,8,0,6,9,0,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step344348 : Forces 13 101 13 [3,1,0,8,12,6,9,0,10,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step344349 : Forces 13 101 13 [3,1,0,8,0,6,9,12,10,11,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step247761 : Forces 13 101 12 [3,1,0,8,0,6,9,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step344346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344347⟩, True.intro⟩, step344348⟩, True.intro⟩, True.intro⟩, step344349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162220 : Forces 13 101 11 [3,1,0,8,0,6,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step247757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247758⟩, True.intro⟩, step247759⟩, True.intro⟩, True.intro⟩, step247760⟩, True.intro⟩, step247761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162221 : Forces 13 101 11 [3,1,0,8,0,6,9,0,0,10,5,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step96944 : Forces 13 101 10 [3,1,0,8,0,6,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step162216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162217⟩, True.intro⟩, step162218⟩, True.intro⟩, True.intro⟩, step162219⟩, step162220⟩, step162221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162222 : Forces 13 101 11 [3,1,0,8,0,6,0,9,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step162223 : Forces 13 101 11 [3,1,10,8,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step247762 : Forces 13 101 12 [3,1,0,8,10,6,0,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step247763 : Forces 13 101 12 [3,1,11,8,10,6,0,9,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step344350 : Forces 13 101 13 [3,1,0,8,10,6,11,9,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step344351 : Forces 13 101 13 [3,1,12,8,10,6,11,9,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step401701 : Forces 13 101 14 [3,1,0,8,10,6,11,9,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401702 : Forces 13 101 14 [3,1,13,8,10,6,11,9,12,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step401703 : Forces 13 101 14 [3,1,0,8,10,6,11,9,12,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step344352 : Forces 13 101 13 [3,1,0,8,10,6,11,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step401701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344353 : Forces 13 101 13 [3,1,0,8,10,6,11,9,0,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step247764 : Forces 13 101 12 [3,1,0,8,10,6,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step344350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344352⟩, step344353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344354 : Forces 13 101 13 [3,1,0,8,10,6,0,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step344355 : Forces 13 101 13 [3,1,12,8,10,6,0,9,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step344356 : Forces 13 101 13 [3,1,0,8,10,6,12,9,11,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step401704 : Forces 13 101 14 [3,1,0,8,10,6,0,9,11,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step401705 : Forces 13 101 14 [3,1,13,8,10,6,0,9,11,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step401706 : Forces 13 101 14 [3,1,0,8,10,6,13,9,11,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step344357 : Forces 13 101 13 [3,1,0,8,10,6,0,9,11,12,5,2] [] Required := by
  refine splitGap ?_ step401704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401705⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247765 : Forces 13 101 12 [3,1,0,8,10,6,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step344354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344355⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344356⟩, True.intro⟩, True.intro⟩, step344357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247766 : Forces 13 101 12 [3,1,0,8,10,6,0,9,0,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step162224 : Forces 13 101 11 [3,1,0,8,10,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step247762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247763⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247764⟩, True.intro⟩, step247765⟩, step247766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247767 : Forces 13 101 12 [3,1,0,8,0,6,10,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step247768 : Forces 13 101 12 [3,1,11,8,0,6,10,9,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step247769 : Forces 13 101 12 [3,1,0,8,11,6,10,9,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step344358 : Forces 13 101 13 [3,1,0,8,0,6,10,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step344359 : Forces 13 101 13 [3,1,12,8,0,6,10,9,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step344360 : Forces 13 101 13 [3,1,0,8,12,6,10,9,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step344361 : Forces 13 101 13 [3,1,0,8,0,6,10,9,11,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247770 : Forces 13 101 12 [3,1,0,8,0,6,10,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step344358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344359⟩, True.intro⟩, step344360⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247771 : Forces 13 101 12 [3,1,0,8,0,6,10,9,0,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step162225 : Forces 13 101 11 [3,1,0,8,0,6,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step247767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247768⟩, True.intro⟩, step247769⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247770⟩, step247771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247772 : Forces 13 101 12 [3,1,0,8,0,6,0,9,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step247773 : Forces 13 101 12 [3,1,11,8,0,6,0,9,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step247774 : Forces 13 101 12 [3,1,0,8,11,6,0,9,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step344362 : Forces 13 101 13 [3,1,0,8,0,6,11,9,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step344363 : Forces 13 101 13 [3,1,12,8,0,6,11,9,10,0,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step344364 : Forces 13 101 13 [3,1,0,8,12,6,11,9,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step344365 : Forces 13 101 13 [3,1,0,8,0,6,11,9,10,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step247775 : Forces 13 101 12 [3,1,0,8,0,6,11,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step344362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344363⟩, True.intro⟩, step344364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344366 : Forces 13 101 13 [3,1,0,8,0,6,0,9,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step344367 : Forces 13 101 13 [3,1,12,8,0,6,0,9,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step344368 : Forces 13 101 13 [3,1,0,8,12,6,0,9,10,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step344369 : Forces 13 101 13 [3,1,0,8,0,6,12,9,10,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step247776 : Forces 13 101 12 [3,1,0,8,0,6,0,9,10,11,5,2] [] Required := by
  refine splitGap ?_ step344366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344367⟩, True.intro⟩, step344368⟩, True.intro⟩, step344369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162226 : Forces 13 101 11 [3,1,0,8,0,6,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step247772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247773⟩, True.intro⟩, step247774⟩, True.intro⟩, step247775⟩, True.intro⟩, True.intro⟩, step247776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247777 : Forces 13 101 12 [3,1,0,8,0,6,0,9,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step247778 : Forces 13 101 12 [3,1,11,8,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step247779 : Forces 13 101 12 [3,1,0,8,11,6,0,9,0,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step247780 : Forces 13 101 12 [3,1,0,8,0,6,11,9,0,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step344370 : Forces 13 101 13 [3,1,0,8,0,6,0,9,11,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step344371 : Forces 13 101 13 [3,1,12,8,0,6,0,9,11,10,5,2] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step344372 : Forces 13 101 13 [3,1,0,8,12,6,0,9,11,10,5,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step344373 : Forces 13 101 13 [3,1,0,8,0,6,12,9,11,10,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step247781 : Forces 13 101 12 [3,1,0,8,0,6,0,9,11,10,5,2] [] Required := by
  refine splitGap ?_ step344370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344371⟩, True.intro⟩, step344372⟩, True.intro⟩, step344373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162227 : Forces 13 101 11 [3,1,0,8,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step247777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247778⟩, True.intro⟩, step247779⟩, True.intro⟩, step247780⟩, True.intro⟩, step247781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96945 : Forces 13 101 10 [3,1,0,8,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step162222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162223⟩, True.intro⟩, step162224⟩, True.intro⟩, step162225⟩, True.intro⟩, step162226⟩, step162227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162228 : Forces 13 101 11 [3,1,0,8,0,6,0,0,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step162229 : Forces 13 101 11 [3,1,10,8,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step247782 : Forces 13 101 12 [3,1,0,8,10,6,0,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step247783 : Forces 13 101 12 [3,1,11,8,10,6,0,0,9,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step344374 : Forces 13 101 13 [3,1,0,8,10,6,11,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step344375 : Forces 13 101 13 [3,1,12,8,10,6,11,0,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step401707 : Forces 13 101 14 [3,1,0,8,10,6,11,12,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401708 : Forces 13 101 14 [3,1,13,8,10,6,11,12,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step401709 : Forces 13 101 14 [3,1,0,8,10,6,11,12,9,13,5,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step344376 : Forces 13 101 13 [3,1,0,8,10,6,11,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step401707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344377 : Forces 13 101 13 [3,1,0,8,10,6,11,0,9,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step247784 : Forces 13 101 12 [3,1,0,8,10,6,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step344374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344376⟩, True.intro⟩, step344377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344378 : Forces 13 101 13 [3,1,0,8,10,6,0,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step344379 : Forces 13 101 13 [3,1,12,8,10,6,0,11,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step344380 : Forces 13 101 13 [3,1,0,8,10,6,12,11,9,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step401710 : Forces 13 101 14 [3,1,0,8,10,6,0,11,9,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step401711 : Forces 13 101 14 [3,1,13,8,10,6,0,11,9,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step401712 : Forces 13 101 14 [3,1,0,8,10,6,13,11,9,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step344381 : Forces 13 101 13 [3,1,0,8,10,6,0,11,9,12,5,2] [] Required := by
  refine splitGap ?_ step401710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401711⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247785 : Forces 13 101 12 [3,1,0,8,10,6,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step344378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344379⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344380⟩, True.intro⟩, True.intro⟩, step344381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247786 : Forces 13 101 12 [3,1,0,8,10,6,0,0,9,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step162230 : Forces 13 101 11 [3,1,0,8,10,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step247782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247783⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247784⟩, step247785⟩, True.intro⟩, step247786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247787 : Forces 13 101 12 [3,1,0,8,0,6,10,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step401713 : Forces 13 101 14 [3,1,11,8,0,6,10,0,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step401714 : Forces 13 101 14 [3,1,11,8,13,6,10,0,9,0,5,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step401715 : Forces 13 101 14 [3,1,11,8,0,6,10,13,9,0,5,2] [] Required := by
  refine collision 0 4 6 8 23 ?_
  decide +kernel

theorem step401716 : Forces 13 101 14 [3,1,11,8,0,6,10,0,9,13,5,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step344382 : Forces 13 101 13 [3,1,11,8,0,6,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step401713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401714⟩, True.intro⟩, True.intro⟩, step401715⟩, True.intro⟩, step401716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247788 : Forces 13 101 12 [3,1,11,8,0,6,10,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step344382
  decide +kernel

theorem step344383 : Forces 13 101 13 [3,1,0,8,11,6,10,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step344384 : Forces 13 101 13 [3,1,12,8,11,6,10,0,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step401717 : Forces 13 101 14 [3,1,0,8,11,6,10,12,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401718 : Forces 13 101 14 [3,1,13,8,11,6,10,12,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step401719 : Forces 13 101 14 [3,1,0,8,11,6,10,12,9,13,5,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step344385 : Forces 13 101 13 [3,1,0,8,11,6,10,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step401717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401718⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344386 : Forces 13 101 13 [3,1,0,8,11,6,10,0,9,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step247789 : Forces 13 101 12 [3,1,0,8,11,6,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step344383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344385⟩, True.intro⟩, step344386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344387 : Forces 13 101 13 [3,1,0,8,0,6,10,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step344388 : Forces 13 101 13 [3,1,12,8,0,6,10,11,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step344389 : Forces 13 101 13 [3,1,0,8,12,6,10,11,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step344390 : Forces 13 101 13 [3,1,0,8,0,6,10,11,9,12,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step247790 : Forces 13 101 12 [3,1,0,8,0,6,10,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step344387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344388⟩, True.intro⟩, step344389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247791 : Forces 13 101 12 [3,1,0,8,0,6,10,0,9,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step162231 : Forces 13 101 11 [3,1,0,8,0,6,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step247787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247788⟩, True.intro⟩, step247789⟩, True.intro⟩, True.intro⟩, step247790⟩, True.intro⟩, step247791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247792 : Forces 13 101 12 [3,1,0,8,0,6,0,10,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step247793 : Forces 13 101 12 [3,1,11,8,0,6,0,10,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step247794 : Forces 13 101 12 [3,1,0,8,11,6,0,10,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step344391 : Forces 13 101 13 [3,1,0,8,0,6,11,10,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step344392 : Forces 13 101 13 [3,1,12,8,0,6,11,10,9,0,5,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step401720 : Forces 13 101 14 [3,1,0,8,12,6,11,10,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401721 : Forces 13 101 14 [3,1,13,8,12,6,11,10,9,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step401722 : Forces 13 101 14 [3,1,0,8,12,6,11,10,9,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step344393 : Forces 13 101 13 [3,1,0,8,12,6,11,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step401720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344394 : Forces 13 101 13 [3,1,0,8,0,6,11,10,9,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step247795 : Forces 13 101 12 [3,1,0,8,0,6,11,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step344391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344392⟩, True.intro⟩, step344393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344395 : Forces 13 101 13 [3,1,0,8,0,6,0,10,9,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step344396 : Forces 13 101 13 [3,1,12,8,0,6,0,10,9,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step344397 : Forces 13 101 13 [3,1,0,8,12,6,0,10,9,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step344398 : Forces 13 101 13 [3,1,0,8,0,6,12,10,9,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step247796 : Forces 13 101 12 [3,1,0,8,0,6,0,10,9,11,5,2] [] Required := by
  refine splitGap ?_ step344395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344396⟩, True.intro⟩, step344397⟩, True.intro⟩, step344398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162232 : Forces 13 101 11 [3,1,0,8,0,6,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step247792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247793⟩, True.intro⟩, step247794⟩, True.intro⟩, step247795⟩, True.intro⟩, True.intro⟩, step247796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247797 : Forces 13 101 12 [3,1,0,8,0,6,0,0,9,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step247798 : Forces 13 101 12 [3,1,11,8,0,6,0,0,9,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step247799 : Forces 13 101 12 [3,1,0,8,11,6,0,0,9,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step247800 : Forces 13 101 12 [3,1,0,8,0,6,11,0,9,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step344399 : Forces 13 101 13 [3,1,0,8,0,6,0,11,9,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step344400 : Forces 13 101 13 [3,1,12,8,0,6,0,11,9,10,5,2] [] Required := by
  refine collision 0 4 8 11 24 ?_
  decide +kernel

theorem step344401 : Forces 13 101 13 [3,1,0,8,12,6,0,11,9,10,5,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step401723 : Forces 13 101 14 [3,1,0,8,0,6,12,11,9,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step401724 : Forces 13 101 14 [3,1,13,8,0,6,12,11,9,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step401725 : Forces 13 101 14 [3,1,0,8,13,6,12,11,9,10,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step344402 : Forces 13 101 13 [3,1,0,8,0,6,12,11,9,10,5,2] [] Required := by
  refine splitGap ?_ step401723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401724⟩, True.intro⟩, step401725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247801 : Forces 13 101 12 [3,1,0,8,0,6,0,11,9,10,5,2] [] Required := by
  refine splitGap ?_ step344399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344400⟩, True.intro⟩, step344401⟩, True.intro⟩, step344402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162233 : Forces 13 101 11 [3,1,0,8,0,6,0,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step247797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247798⟩, True.intro⟩, step247799⟩, True.intro⟩, step247800⟩, step247801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96946 : Forces 13 101 10 [3,1,0,8,0,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step162228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162229⟩, True.intro⟩, step162230⟩, True.intro⟩, step162231⟩, step162232⟩, True.intro⟩, step162233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162234 : Forces 13 101 11 [3,1,0,8,0,6,0,0,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step162235 : Forces 13 101 11 [3,1,10,8,0,6,0,0,0,9,5,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step162236 : Forces 13 101 11 [3,1,0,8,10,6,0,0,0,9,5,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step162237 : Forces 13 101 11 [3,1,0,8,0,6,10,0,0,9,5,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step247802 : Forces 13 101 12 [3,1,0,8,0,6,0,10,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step247803 : Forces 13 101 12 [3,1,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 25 [(1,p 0xc94941120e61a3148),(1,p 0xc9494111ce61a3148),(1,p 0xa9294111ce61a2948),(4,p 0x99294111ce61a2948),(1,p 0x264a50447398314a)] ?_
  decide +kernel

theorem step344403 : Forces 13 101 13 [3,1,0,8,11,6,0,10,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step344404 : Forces 13 101 13 [3,1,12,8,11,6,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step401726 : Forces 13 101 14 [3,1,0,8,11,6,12,10,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step401727 : Forces 13 101 14 [3,1,13,8,11,6,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step401728 : Forces 13 101 14 [3,1,0,8,11,6,12,10,13,9,5,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step344405 : Forces 13 101 13 [3,1,0,8,11,6,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step401726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401729 : Forces 13 101 14 [3,1,0,8,11,6,0,10,12,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step401730 : Forces 13 101 14 [3,1,13,8,11,6,0,10,12,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step401731 : Forces 13 101 14 [3,1,0,8,11,6,13,10,12,9,5,2] [] Required := by
  refine collision 3 7 7 12 38 ?_
  decide +kernel

theorem step344406 : Forces 13 101 13 [3,1,0,8,11,6,0,10,12,9,5,2] [] Required := by
  refine splitGap ?_ step401729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401730⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247804 : Forces 13 101 12 [3,1,0,8,11,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step344403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344405⟩, True.intro⟩, step344406⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344407 : Forces 13 101 13 [3,1,0,8,0,6,11,10,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step344408 : Forces 13 101 13 [3,1,12,8,0,6,11,10,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step401732 : Forces 13 101 14 [3,1,0,8,12,6,11,10,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step401733 : Forces 13 101 14 [3,1,13,8,12,6,11,10,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step401734 : Forces 13 101 14 [3,1,0,8,12,6,11,10,13,9,5,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step344409 : Forces 13 101 13 [3,1,0,8,12,6,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step401732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344410 : Forces 13 101 13 [3,1,0,8,0,6,11,10,12,9,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step247805 : Forces 13 101 12 [3,1,0,8,0,6,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step344407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344408⟩, True.intro⟩, step344409⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344410⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344411 : Forces 13 101 13 [3,1,0,8,0,6,0,10,11,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step344412 : Forces 13 101 13 [3,1,12,8,0,6,0,10,11,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step344413 : Forces 13 101 13 [3,1,0,8,12,6,0,10,11,9,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step401735 : Forces 13 101 14 [3,1,0,8,0,6,12,10,11,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step401736 : Forces 13 101 14 [3,1,13,8,0,6,12,10,11,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step401737 : Forces 13 101 14 [3,1,0,8,13,6,12,10,11,9,5,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step344414 : Forces 13 101 13 [3,1,0,8,0,6,12,10,11,9,5,2] [] Required := by
  refine splitGap ?_ step401735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401736⟩, True.intro⟩, step401737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247806 : Forces 13 101 12 [3,1,0,8,0,6,0,10,11,9,5,2] [] Required := by
  refine splitGap ?_ step344411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344412⟩, True.intro⟩, step344413⟩, True.intro⟩, step344414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162238 : Forces 13 101 11 [3,1,0,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step247802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247803⟩, True.intro⟩, step247804⟩, True.intro⟩, step247805⟩, True.intro⟩, step247806⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247807 : Forces 13 101 12 [3,1,0,8,0,6,0,0,10,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step247808 : Forces 13 101 12 [3,1,11,8,0,6,0,0,10,9,5,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step247809 : Forces 13 101 12 [3,1,0,8,11,6,0,0,10,9,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step344415 : Forces 13 101 13 [3,1,0,8,0,6,11,0,10,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step344416 : Forces 13 101 13 [3,1,12,8,0,6,11,0,10,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step344417 : Forces 13 101 13 [3,1,0,8,12,6,11,0,10,9,5,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step401738 : Forces 13 101 14 [3,1,0,8,0,6,11,12,10,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step401739 : Forces 13 101 14 [3,1,13,8,0,6,11,12,10,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step401740 : Forces 13 101 14 [3,1,0,8,13,6,11,12,10,9,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step344418 : Forces 13 101 13 [3,1,0,8,0,6,11,12,10,9,5,2] [] Required := by
  refine splitGap ?_ step401738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401739⟩, True.intro⟩, step401740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247810 : Forces 13 101 12 [3,1,0,8,0,6,11,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step344415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344416⟩, True.intro⟩, step344417⟩, True.intro⟩, True.intro⟩, step344418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344419 : Forces 13 101 13 [3,1,0,8,0,6,0,11,10,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step344420 : Forces 13 101 13 [3,1,12,8,0,6,0,11,10,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step344421 : Forces 13 101 13 [3,1,0,8,12,6,0,11,10,9,5,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step401741 : Forces 13 101 14 [3,1,0,8,0,6,12,11,10,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step401742 : Forces 13 101 14 [3,1,13,8,0,6,12,11,10,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step401743 : Forces 13 101 14 [3,1,0,8,13,6,12,11,10,9,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step344422 : Forces 13 101 13 [3,1,0,8,0,6,12,11,10,9,5,2] [] Required := by
  refine splitGap ?_ step401741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401742⟩, True.intro⟩, step401743⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247811 : Forces 13 101 12 [3,1,0,8,0,6,0,11,10,9,5,2] [] Required := by
  refine splitGap ?_ step344419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344420⟩, True.intro⟩, step344421⟩, True.intro⟩, step344422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162239 : Forces 13 101 11 [3,1,0,8,0,6,0,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step247807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247808⟩, True.intro⟩, step247809⟩, True.intro⟩, step247810⟩, step247811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96947 : Forces 13 101 10 [3,1,0,8,0,6,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step162234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162235⟩, True.intro⟩, step162236⟩, True.intro⟩, step162237⟩, step162238⟩, step162239⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47209 : Forces 13 101 9 [3,1,0,8,0,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step96941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96942⟩, True.intro⟩, step96943⟩, True.intro⟩, step96944⟩, step96945⟩, step96946⟩, step96947⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
