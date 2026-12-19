import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step67764 : Forces 13 101 10 [1,3,0,5,0,0,0,7,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step67765 : Forces 13 101 10 [1,3,9,5,0,0,0,7,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step123950 : Forces 13 101 11 [1,3,0,5,9,0,0,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step123951 : Forces 13 101 11 [1,3,10,5,9,0,0,7,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step197774 : Forces 13 101 12 [1,3,0,5,9,10,0,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step197775 : Forces 13 101 12 [1,3,11,5,9,10,0,7,0,0,6,2] [] Required := by
  refine collision 1 4 4 6 19 ?_
  decide +kernel

theorem step287223 : Forces 13 101 13 [1,3,0,5,9,10,11,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step287224 : Forces 13 101 13 [1,3,12,5,9,10,11,7,0,0,6,2] [] Required := by
  refine collision 0 4 5 7 21 ?_
  decide +kernel

theorem step287225 : Forces 13 101 13 [1,3,0,5,9,10,11,7,12,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step287226 : Forces 13 101 13 [1,3,0,5,9,10,11,7,0,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step197776 : Forces 13 101 12 [1,3,0,5,9,10,11,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step287223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287224⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287225⟩, step287226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287227 : Forces 13 101 13 [1,3,0,5,9,10,0,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step287228 : Forces 13 101 13 [1,3,12,5,9,10,0,7,11,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step287229 : Forces 13 101 13 [1,3,0,5,9,10,12,7,11,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step287230 : Forces 13 101 13 [1,3,0,5,9,10,0,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step197777 : Forces 13 101 12 [1,3,0,5,9,10,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step287227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287228⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287229⟩, True.intro⟩, True.intro⟩, step287230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197778 : Forces 13 101 12 [1,3,0,5,9,10,0,7,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step123952 : Forces 13 101 11 [1,3,0,5,9,10,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step197774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197775⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197776⟩, True.intro⟩, step197777⟩, step197778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197779 : Forces 13 101 12 [1,3,0,5,9,0,10,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step197780 : Forces 13 101 12 [1,3,11,5,9,0,10,7,0,0,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step287231 : Forces 13 101 13 [1,3,0,5,9,11,10,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step287232 : Forces 13 101 13 [1,3,12,5,9,11,10,7,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step367418 : Forces 13 101 14 [1,3,0,5,9,11,10,7,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367419 : Forces 13 101 14 [1,3,13,5,9,11,10,7,12,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step367420 : Forces 13 101 14 [1,3,0,5,9,11,10,7,12,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step287233 : Forces 13 101 13 [1,3,0,5,9,11,10,7,12,0,6,2] [] Required := by
  refine splitGap ?_ step367418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367419⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287234 : Forces 13 101 13 [1,3,0,5,9,11,10,7,0,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step197781 : Forces 13 101 12 [1,3,0,5,9,11,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step287231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287233⟩, step287234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287235 : Forces 13 101 13 [1,3,0,5,9,0,10,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step287236 : Forces 13 101 13 [1,3,12,5,9,0,10,7,11,0,6,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step367421 : Forces 13 101 14 [1,3,0,5,9,12,10,7,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367422 : Forces 13 101 14 [1,3,13,5,9,12,10,7,11,0,6,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step367423 : Forces 13 101 14 [1,3,0,5,9,12,10,7,11,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step287237 : Forces 13 101 13 [1,3,0,5,9,12,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step367421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287238 : Forces 13 101 13 [1,3,0,5,9,0,10,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step197782 : Forces 13 101 12 [1,3,0,5,9,0,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step287235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287236⟩, True.intro⟩, True.intro⟩, step287237⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197783 : Forces 13 101 12 [1,3,0,5,9,0,10,7,0,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step123953 : Forces 13 101 11 [1,3,0,5,9,0,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step197779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197780⟩, True.intro⟩, True.intro⟩, step197781⟩, True.intro⟩, True.intro⟩, step197782⟩, step197783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197784 : Forces 13 101 12 [1,3,0,5,9,0,0,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step197785 : Forces 13 101 12 [1,3,11,5,9,0,0,7,10,0,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step287239 : Forces 13 101 13 [1,3,0,5,9,11,0,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step287240 : Forces 13 101 13 [1,3,12,5,9,11,0,7,10,0,6,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step367424 : Forces 13 101 14 [1,3,0,5,9,11,12,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367425 : Forces 13 101 14 [1,3,13,5,9,11,12,7,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step367426 : Forces 13 101 14 [1,3,0,5,9,11,12,7,10,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step287241 : Forces 13 101 13 [1,3,0,5,9,11,12,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step367424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287242 : Forces 13 101 13 [1,3,0,5,9,11,0,7,10,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step197786 : Forces 13 101 12 [1,3,0,5,9,11,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step287239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287240⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287241⟩, True.intro⟩, True.intro⟩, step287242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287243 : Forces 13 101 13 [1,3,0,5,9,0,11,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step287244 : Forces 13 101 13 [1,3,12,5,9,0,11,7,10,0,6,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step367427 : Forces 13 101 14 [1,3,0,5,9,12,11,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367428 : Forces 13 101 14 [1,3,13,5,9,12,11,7,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step367429 : Forces 13 101 14 [1,3,0,5,9,12,11,7,10,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step287245 : Forces 13 101 13 [1,3,0,5,9,12,11,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step367427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287246 : Forces 13 101 13 [1,3,0,5,9,0,11,7,10,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step197787 : Forces 13 101 12 [1,3,0,5,9,0,11,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step287243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287244⟩, True.intro⟩, True.intro⟩, step287245⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197788 : Forces 13 101 12 [1,3,0,5,9,0,0,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step123954 : Forces 13 101 11 [1,3,0,5,9,0,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step197784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197785⟩, True.intro⟩, True.intro⟩, step197786⟩, step197787⟩, True.intro⟩, True.intro⟩, step197788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197789 : Forces 13 101 12 [1,3,0,5,9,0,0,7,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step197790 : Forces 13 101 12 [1,3,11,5,9,0,0,7,0,10,6,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step287247 : Forces 13 101 13 [1,3,0,5,9,11,0,7,0,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step287248 : Forces 13 101 13 [1,3,12,5,9,11,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step367430 : Forces 13 101 14 [1,3,0,5,9,11,12,7,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step367431 : Forces 13 101 14 [1,3,13,5,9,11,12,7,0,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step367432 : Forces 13 101 14 [1,3,0,5,9,11,12,7,13,10,6,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step287249 : Forces 13 101 13 [1,3,0,5,9,11,12,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step367430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367432⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367433 : Forces 13 101 14 [1,3,0,5,9,11,0,7,12,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step367434 : Forces 13 101 14 [1,3,13,5,9,11,0,7,12,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step367435 : Forces 13 101 14 [1,3,0,5,9,11,13,7,12,10,6,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step287250 : Forces 13 101 13 [1,3,0,5,9,11,0,7,12,10,6,2] [] Required := by
  refine splitGap ?_ step367433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367434⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197791 : Forces 13 101 12 [1,3,0,5,9,11,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step287247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287248⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287249⟩, True.intro⟩, step287250⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197792 : Forces 13 101 12 [1,3,0,5,9,0,11,7,0,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step197793 : Forces 13 101 12 [1,3,0,5,9,0,0,7,11,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step123955 : Forces 13 101 11 [1,3,0,5,9,0,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step197789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197790⟩, True.intro⟩, True.intro⟩, step197791⟩, step197792⟩, True.intro⟩, step197793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67766 : Forces 13 101 10 [1,3,0,5,9,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step123950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123951⟩, True.intro⟩, True.intro⟩, step123952⟩, step123953⟩, True.intro⟩, step123954⟩, step123955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123956 : Forces 13 101 11 [1,3,0,5,0,9,0,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step123957 : Forces 13 101 11 [1,3,10,5,0,9,0,7,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step197794 : Forces 13 101 12 [1,3,0,5,10,9,0,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step197795 : Forces 13 101 12 [1,3,11,5,10,9,0,7,0,0,6,2] [] Required := by
  refine collision 1 4 4 6 19 ?_
  decide +kernel

theorem step287251 : Forces 13 101 13 [1,3,0,5,10,9,11,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step287252 : Forces 13 101 13 [1,3,12,5,10,9,11,7,0,0,6,2] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step287253 : Forces 13 101 13 [1,3,0,5,10,9,11,7,12,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step287254 : Forces 13 101 13 [1,3,0,5,10,9,11,7,0,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step197796 : Forces 13 101 12 [1,3,0,5,10,9,11,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step287251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287252⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287253⟩, step287254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287255 : Forces 13 101 13 [1,3,0,5,10,9,0,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step287256 : Forces 13 101 13 [1,3,12,5,10,9,0,7,11,0,6,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step287257 : Forces 13 101 13 [1,3,0,5,10,9,12,7,11,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step287258 : Forces 13 101 13 [1,3,0,5,10,9,0,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step197797 : Forces 13 101 12 [1,3,0,5,10,9,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step287255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287256⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287257⟩, True.intro⟩, True.intro⟩, step287258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197798 : Forces 13 101 12 [1,3,0,5,10,9,0,7,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step123958 : Forces 13 101 11 [1,3,0,5,10,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step197794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197795⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197796⟩, True.intro⟩, step197797⟩, step197798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197799 : Forces 13 101 12 [1,3,0,5,0,9,10,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step197800 : Forces 13 101 12 [1,3,11,5,0,9,10,7,0,0,6,2] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step287259 : Forces 13 101 13 [1,3,0,5,11,9,10,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step287260 : Forces 13 101 13 [1,3,12,5,11,9,10,7,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step287261 : Forces 13 101 13 [1,3,0,5,11,9,10,7,12,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step287262 : Forces 13 101 13 [1,3,0,5,11,9,10,7,0,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step197801 : Forces 13 101 12 [1,3,0,5,11,9,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step287259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287261⟩, step287262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287263 : Forces 13 101 13 [1,3,0,5,0,9,10,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step287264 : Forces 13 101 13 [1,3,12,5,0,9,10,7,11,0,6,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step287265 : Forces 13 101 13 [1,3,0,5,12,9,10,7,11,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step287266 : Forces 13 101 13 [1,3,0,5,0,9,10,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step197802 : Forces 13 101 12 [1,3,0,5,0,9,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step287263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287264⟩, True.intro⟩, step287265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197803 : Forces 13 101 12 [1,3,0,5,0,9,10,7,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step123959 : Forces 13 101 11 [1,3,0,5,0,9,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step197799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197800⟩, True.intro⟩, step197801⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197802⟩, step197803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197804 : Forces 13 101 12 [1,3,0,5,0,9,0,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step197805 : Forces 13 101 12 [1,3,11,5,0,9,0,7,10,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step287267 : Forces 13 101 13 [1,3,0,5,11,9,0,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step287268 : Forces 13 101 13 [1,3,12,5,11,9,0,7,10,0,6,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step367436 : Forces 13 101 14 [1,3,0,5,11,9,12,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367437 : Forces 13 101 14 [1,3,13,5,11,9,12,7,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step367438 : Forces 13 101 14 [1,3,0,5,11,9,12,7,10,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step287269 : Forces 13 101 13 [1,3,0,5,11,9,12,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step367436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287270 : Forces 13 101 13 [1,3,0,5,11,9,0,7,10,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step197806 : Forces 13 101 12 [1,3,0,5,11,9,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step287267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287268⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287269⟩, True.intro⟩, True.intro⟩, step287270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287271 : Forces 13 101 13 [1,3,0,5,0,9,11,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step287272 : Forces 13 101 13 [1,3,12,5,0,9,11,7,10,0,6,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step287273 : Forces 13 101 13 [1,3,0,5,12,9,11,7,10,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step287274 : Forces 13 101 13 [1,3,0,5,0,9,11,7,10,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step197807 : Forces 13 101 12 [1,3,0,5,0,9,11,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step287271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287272⟩, True.intro⟩, step287273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197808 : Forces 13 101 12 [1,3,0,5,0,9,0,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step123960 : Forces 13 101 11 [1,3,0,5,0,9,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step197804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197805⟩, True.intro⟩, step197806⟩, True.intro⟩, step197807⟩, True.intro⟩, True.intro⟩, step197808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197809 : Forces 13 101 12 [1,3,0,5,0,9,0,7,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step197810 : Forces 13 101 12 [1,3,11,5,0,9,0,7,0,10,6,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step197811 : Forces 13 101 12 [1,3,0,5,11,9,0,7,0,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step197812 : Forces 13 101 12 [1,3,0,5,0,9,11,7,0,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step197813 : Forces 13 101 12 [1,3,0,5,0,9,0,7,11,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step123961 : Forces 13 101 11 [1,3,0,5,0,9,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step197809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197810⟩, True.intro⟩, step197811⟩, True.intro⟩, step197812⟩, True.intro⟩, step197813⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67767 : Forces 13 101 10 [1,3,0,5,0,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step123956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123957⟩, True.intro⟩, step123958⟩, True.intro⟩, step123959⟩, True.intro⟩, step123960⟩, step123961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123962 : Forces 13 101 11 [1,3,0,5,0,0,9,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step123963 : Forces 13 101 11 [1,3,10,5,0,0,9,7,0,0,6,2] [] Required := by
  refine priced 5 [(1,p 0x32992940949c89a2948),(1,p 0x5d325281a294a)] ?_
  decide +kernel

theorem step197814 : Forces 13 101 12 [1,3,0,5,10,0,9,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step197815 : Forces 13 101 12 [1,3,11,5,10,0,9,7,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step287275 : Forces 13 101 13 [1,3,0,5,10,11,9,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step287276 : Forces 13 101 13 [1,3,12,5,10,11,9,7,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step367439 : Forces 13 101 14 [1,3,0,5,10,11,9,7,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367440 : Forces 13 101 14 [1,3,13,5,10,11,9,7,12,0,6,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step367441 : Forces 13 101 14 [1,3,0,5,10,11,9,7,12,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step287277 : Forces 13 101 13 [1,3,0,5,10,11,9,7,12,0,6,2] [] Required := by
  refine splitGap ?_ step367439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287278 : Forces 13 101 13 [1,3,0,5,10,11,9,7,0,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step197816 : Forces 13 101 12 [1,3,0,5,10,11,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step287275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287277⟩, step287278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287279 : Forces 13 101 13 [1,3,0,5,10,0,9,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step287280 : Forces 13 101 13 [1,3,12,5,10,0,9,7,11,0,6,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step287281 : Forces 13 101 13 [1,3,0,5,10,12,9,7,11,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step287282 : Forces 13 101 13 [1,3,0,5,10,0,9,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step197817 : Forces 13 101 12 [1,3,0,5,10,0,9,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step287279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287280⟩, True.intro⟩, True.intro⟩, step287281⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287283 : Forces 13 101 13 [1,3,0,5,10,0,9,7,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step287284 : Forces 13 101 13 [1,3,12,5,10,0,9,7,0,11,6,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step367442 : Forces 13 101 14 [1,3,0,5,10,12,9,7,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step367443 : Forces 13 101 14 [1,3,13,5,10,12,9,7,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step367444 : Forces 13 101 14 [1,3,0,5,10,12,9,7,13,11,6,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step287285 : Forces 13 101 13 [1,3,0,5,10,12,9,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step367442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367444⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287286 : Forces 13 101 13 [1,3,0,5,10,0,9,7,12,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step197818 : Forces 13 101 12 [1,3,0,5,10,0,9,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step287283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287284⟩, True.intro⟩, True.intro⟩, step287285⟩, True.intro⟩, True.intro⟩, step287286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123964 : Forces 13 101 11 [1,3,0,5,10,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step197814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197815⟩, True.intro⟩, True.intro⟩, step197816⟩, True.intro⟩, True.intro⟩, step197817⟩, step197818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197819 : Forces 13 101 12 [1,3,0,5,0,10,9,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step197820 : Forces 13 101 12 [1,3,11,5,0,10,9,7,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step197821 : Forces 13 101 12 [1,3,0,5,11,10,9,7,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step287287 : Forces 13 101 13 [1,3,0,5,0,10,9,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step287288 : Forces 13 101 13 [1,3,12,5,0,10,9,7,11,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step287289 : Forces 13 101 13 [1,3,0,5,12,10,9,7,11,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step287290 : Forces 13 101 13 [1,3,0,5,0,10,9,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step197822 : Forces 13 101 12 [1,3,0,5,0,10,9,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step287287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287288⟩, True.intro⟩, step287289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197823 : Forces 13 101 12 [1,3,0,5,0,10,9,7,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step123965 : Forces 13 101 11 [1,3,0,5,0,10,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step197819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197820⟩, True.intro⟩, step197821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197822⟩, step197823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197824 : Forces 13 101 12 [1,3,0,5,0,0,9,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step197825 : Forces 13 101 12 [1,3,11,5,0,0,9,7,10,0,6,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step197826 : Forces 13 101 12 [1,3,0,5,11,0,9,7,10,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step287291 : Forces 13 101 13 [1,3,0,5,0,11,9,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step287292 : Forces 13 101 13 [1,3,12,5,0,11,9,7,10,0,6,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step287293 : Forces 13 101 13 [1,3,0,5,12,11,9,7,10,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step287294 : Forces 13 101 13 [1,3,0,5,0,11,9,7,10,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step197827 : Forces 13 101 12 [1,3,0,5,0,11,9,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step287291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287292⟩, True.intro⟩, step287293⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197828 : Forces 13 101 12 [1,3,0,5,0,0,9,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step123966 : Forces 13 101 11 [1,3,0,5,0,0,9,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step197824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197825⟩, True.intro⟩, step197826⟩, step197827⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123967 : Forces 13 101 11 [1,3,0,5,0,0,9,7,0,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step67768 : Forces 13 101 10 [1,3,0,5,0,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step123962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123963⟩, True.intro⟩, step123964⟩, step123965⟩, True.intro⟩, True.intro⟩, step123966⟩, step123967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123968 : Forces 13 101 11 [1,3,0,5,0,0,0,7,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step123969 : Forces 13 101 11 [1,3,10,5,0,0,0,7,9,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step197829 : Forces 13 101 12 [1,3,0,5,10,0,0,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step197830 : Forces 13 101 12 [1,3,11,5,10,0,0,7,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step287295 : Forces 13 101 13 [1,3,0,5,10,11,0,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step287296 : Forces 13 101 13 [1,3,12,5,10,11,0,7,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step367445 : Forces 13 101 14 [1,3,0,5,10,11,12,7,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367446 : Forces 13 101 14 [1,3,13,5,10,11,12,7,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step367447 : Forces 13 101 14 [1,3,0,5,10,11,12,7,9,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step287297 : Forces 13 101 13 [1,3,0,5,10,11,12,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step367445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287298 : Forces 13 101 13 [1,3,0,5,10,11,0,7,9,12,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step197831 : Forces 13 101 12 [1,3,0,5,10,11,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step287295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287296⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287297⟩, True.intro⟩, True.intro⟩, step287298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287299 : Forces 13 101 13 [1,3,0,5,10,0,11,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step287300 : Forces 13 101 13 [1,3,12,5,10,0,11,7,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step287301 : Forces 13 101 13 [1,3,0,5,10,12,11,7,9,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step287302 : Forces 13 101 13 [1,3,0,5,10,0,11,7,9,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step197832 : Forces 13 101 12 [1,3,0,5,10,0,11,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step287299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287300⟩, True.intro⟩, True.intro⟩, step287301⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287303 : Forces 13 101 13 [1,3,0,5,10,0,0,7,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step287304 : Forces 13 101 13 [1,3,12,5,10,0,0,7,9,11,6,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step287305 : Forces 13 101 13 [1,3,0,5,10,12,0,7,9,11,6,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step287306 : Forces 13 101 13 [1,3,0,5,10,0,12,7,9,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step197833 : Forces 13 101 12 [1,3,0,5,10,0,0,7,9,11,6,2] [] Required := by
  refine splitGap ?_ step287303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287304⟩, True.intro⟩, True.intro⟩, step287305⟩, step287306⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123970 : Forces 13 101 11 [1,3,0,5,10,0,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step197829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197830⟩, True.intro⟩, True.intro⟩, step197831⟩, step197832⟩, True.intro⟩, True.intro⟩, step197833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197834 : Forces 13 101 12 [1,3,0,5,0,10,0,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step197835 : Forces 13 101 12 [1,3,11,5,0,10,0,7,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step197836 : Forces 13 101 12 [1,3,0,5,11,10,0,7,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step287307 : Forces 13 101 13 [1,3,0,5,0,10,11,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step287308 : Forces 13 101 13 [1,3,12,5,0,10,11,7,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step287309 : Forces 13 101 13 [1,3,0,5,12,10,11,7,9,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step287310 : Forces 13 101 13 [1,3,0,5,0,10,11,7,9,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step197837 : Forces 13 101 12 [1,3,0,5,0,10,11,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step287307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287308⟩, True.intro⟩, step287309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287311 : Forces 13 101 13 [1,3,0,5,0,10,0,7,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step287312 : Forces 13 101 13 [1,3,12,5,0,10,0,7,9,11,6,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step287313 : Forces 13 101 13 [1,3,0,5,12,10,0,7,9,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step287314 : Forces 13 101 13 [1,3,0,5,0,10,12,7,9,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step197838 : Forces 13 101 12 [1,3,0,5,0,10,0,7,9,11,6,2] [] Required := by
  refine splitGap ?_ step287311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287312⟩, True.intro⟩, step287313⟩, True.intro⟩, step287314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123971 : Forces 13 101 11 [1,3,0,5,0,10,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step197834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197835⟩, True.intro⟩, step197836⟩, True.intro⟩, step197837⟩, True.intro⟩, True.intro⟩, step197838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197839 : Forces 13 101 12 [1,3,0,5,0,0,10,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step197840 : Forces 13 101 12 [1,3,11,5,0,0,10,7,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step197841 : Forces 13 101 12 [1,3,0,5,11,0,10,7,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step287315 : Forces 13 101 13 [1,3,0,5,0,11,10,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step287316 : Forces 13 101 13 [1,3,12,5,0,11,10,7,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step287317 : Forces 13 101 13 [1,3,0,5,12,11,10,7,9,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step287318 : Forces 13 101 13 [1,3,0,5,0,11,10,7,9,12,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step197842 : Forces 13 101 12 [1,3,0,5,0,11,10,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step287315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287316⟩, True.intro⟩, step287317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197843 : Forces 13 101 12 [1,3,0,5,0,0,10,7,9,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step123972 : Forces 13 101 11 [1,3,0,5,0,0,10,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step197839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197840⟩, True.intro⟩, step197841⟩, step197842⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123973 : Forces 13 101 11 [1,3,0,5,0,0,0,7,9,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step67769 : Forces 13 101 10 [1,3,0,5,0,0,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step123968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123969⟩, True.intro⟩, step123970⟩, step123971⟩, step123972⟩, True.intro⟩, True.intro⟩, step123973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123974 : Forces 13 101 11 [1,3,0,5,0,0,0,7,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step123975 : Forces 13 101 11 [1,3,10,5,0,0,0,7,0,9,6,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step123976 : Forces 13 101 11 [1,3,0,5,10,0,0,7,0,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step197844 : Forces 13 101 12 [1,3,0,5,0,10,0,7,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step197845 : Forces 13 101 12 [1,3,11,5,0,10,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step287319 : Forces 13 101 13 [1,3,0,5,11,10,0,7,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step287320 : Forces 13 101 13 [1,3,12,5,11,10,0,7,0,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step367448 : Forces 13 101 14 [1,3,0,5,11,10,12,7,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step367449 : Forces 13 101 14 [1,3,13,5,11,10,12,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step367450 : Forces 13 101 14 [1,3,0,5,11,10,12,7,13,9,6,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step287321 : Forces 13 101 13 [1,3,0,5,11,10,12,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step367448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367450⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287322 : Forces 13 101 13 [1,3,0,5,11,10,0,7,12,9,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step197846 : Forces 13 101 12 [1,3,0,5,11,10,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step287319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287320⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287321⟩, True.intro⟩, step287322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287323 : Forces 13 101 13 [1,3,0,5,0,10,11,7,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step287324 : Forces 13 101 13 [1,3,12,5,0,10,11,7,0,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step287325 : Forces 13 101 13 [1,3,0,5,12,10,11,7,0,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step287326 : Forces 13 101 13 [1,3,0,5,0,10,11,7,12,9,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step197847 : Forces 13 101 12 [1,3,0,5,0,10,11,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step287323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287324⟩, True.intro⟩, step287325⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287326⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287327 : Forces 13 101 13 [1,3,0,5,0,10,0,7,11,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step287328 : Forces 13 101 13 [1,3,12,5,0,10,0,7,11,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step287329 : Forces 13 101 13 [1,3,0,5,12,10,0,7,11,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step367451 : Forces 13 101 14 [1,3,0,5,0,10,12,7,11,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step367452 : Forces 13 101 14 [1,3,13,5,0,10,12,7,11,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step367453 : Forces 13 101 14 [1,3,0,5,13,10,12,7,11,9,6,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step287330 : Forces 13 101 13 [1,3,0,5,0,10,12,7,11,9,6,2] [] Required := by
  refine splitGap ?_ step367451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367452⟩, True.intro⟩, step367453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197848 : Forces 13 101 12 [1,3,0,5,0,10,0,7,11,9,6,2] [] Required := by
  refine splitGap ?_ step287327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287328⟩, True.intro⟩, step287329⟩, True.intro⟩, step287330⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123977 : Forces 13 101 11 [1,3,0,5,0,10,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step197844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197845⟩, True.intro⟩, step197846⟩, True.intro⟩, step197847⟩, True.intro⟩, step197848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123978 : Forces 13 101 11 [1,3,0,5,0,0,10,7,0,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step123979 : Forces 13 101 11 [1,3,0,5,0,0,0,7,10,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step67770 : Forces 13 101 10 [1,3,0,5,0,0,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step123974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123975⟩, True.intro⟩, step123976⟩, step123977⟩, step123978⟩, True.intro⟩, step123979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31908 : Forces 13 101 9 [1,3,0,5,0,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step67764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67765⟩, True.intro⟩, step67766⟩, step67767⟩, step67768⟩, True.intro⟩, step67769⟩, step67770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14384 : Forces 13 101 8 [1,3,0,5,0,0,0,7,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step31908
  decide +kernel

end Pure13L101
