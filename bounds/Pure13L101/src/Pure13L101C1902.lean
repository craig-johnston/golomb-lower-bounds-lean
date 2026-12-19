import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46102 : Forces 13 101 9 [3,1,0,0,5,0,0,6,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step46103 : Forces 13 101 9 [3,1,8,0,5,0,0,6,0,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step158818 : Forces 13 101 11 [3,1,0,8,5,0,0,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step158819 : Forces 13 101 11 [3,1,10,8,5,0,0,6,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step158820 : Forces 13 101 11 [3,1,0,8,5,10,0,6,0,0,7,2] [] Required := by
  refine priced 9997 [(417,p 0x1964c4a0b92730939441c834618830c2),(416,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step242567 : Forces 13 101 12 [3,1,0,8,5,0,10,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step242568 : Forces 13 101 12 [3,1,11,8,5,0,10,6,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step242569 : Forces 13 101 12 [3,1,0,8,5,11,10,6,0,0,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step242570 : Forces 13 101 12 [3,1,0,8,5,0,10,6,11,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step338339 : Forces 13 101 13 [3,1,0,8,5,0,10,6,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step338340 : Forces 13 101 13 [3,1,12,8,5,0,10,6,0,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step338341 : Forces 13 101 13 [3,1,0,8,5,12,10,6,0,11,7,2] [] Required := by
  refine priced 11 [(1,p 0xc98940a49c4a4c34618828c2)] ?_
  decide +kernel

theorem step338342 : Forces 13 101 13 [3,1,0,8,5,0,10,6,12,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step242571 : Forces 13 101 12 [3,1,0,8,5,0,10,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step338339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338340⟩, True.intro⟩, True.intro⟩, step338341⟩, True.intro⟩, True.intro⟩, step338342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158821 : Forces 13 101 11 [3,1,0,8,5,0,10,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step242567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242568⟩, True.intro⟩, True.intro⟩, step242569⟩, True.intro⟩, True.intro⟩, step242570⟩, step242571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158822 : Forces 13 101 11 [3,1,0,8,5,0,0,6,10,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step242572 : Forces 13 101 12 [3,1,0,8,5,0,0,6,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step242573 : Forces 13 101 12 [3,1,11,8,5,0,0,6,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step242574 : Forces 13 101 12 [3,1,0,8,5,11,0,6,0,10,7,2] [] Required := by
  refine priced 11 [(1,p 0x64c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step242575 : Forces 13 101 12 [3,1,0,8,5,0,11,6,0,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step242576 : Forces 13 101 12 [3,1,0,8,5,0,0,6,11,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step158823 : Forces 13 101 11 [3,1,0,8,5,0,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step242572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242573⟩, True.intro⟩, True.intro⟩, step242574⟩, step242575⟩, True.intro⟩, step242576⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94563 : Forces 13 101 10 [3,1,0,8,5,0,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step158818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158819⟩, True.intro⟩, True.intro⟩, step158820⟩, step158821⟩, True.intro⟩, step158822⟩, step158823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46104 : Forces 13 101 9 [3,1,0,8,5,0,0,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step94563
  decide +kernel

theorem step158824 : Forces 13 101 11 [3,1,0,0,5,8,0,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step158825 : Forces 13 101 11 [3,1,10,0,5,8,0,6,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step158826 : Forces 13 101 11 [3,1,0,10,5,8,0,6,0,0,7,2] [] Required := by
  refine priced 9997 [(417,p 0x1964c4a0b92730939441c834618830c2),(416,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step242577 : Forces 13 101 12 [3,1,0,0,5,8,10,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step242578 : Forces 13 101 12 [3,1,11,0,5,8,10,6,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x194c94a02908),(1,p 0x154c94a02908)] ?_
  decide +kernel

theorem step242579 : Forces 13 101 12 [3,1,0,11,5,8,10,6,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step338343 : Forces 13 101 13 [3,1,0,0,5,8,10,6,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step338344 : Forces 13 101 13 [3,1,12,0,5,8,10,6,11,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step338345 : Forces 13 101 13 [3,1,0,12,5,8,10,6,11,0,7,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step338346 : Forces 13 101 13 [3,1,0,0,5,8,10,6,11,12,7,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step242580 : Forces 13 101 12 [3,1,0,0,5,8,10,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step338343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338344⟩, step338345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242581 : Forces 13 101 12 [3,1,0,0,5,8,10,6,0,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step158827 : Forces 13 101 11 [3,1,0,0,5,8,10,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step242577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242578⟩, step242579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242580⟩, step242581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242582 : Forces 13 101 12 [3,1,0,0,5,8,0,6,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step242583 : Forces 13 101 12 [3,1,11,0,5,8,0,6,10,0,7,2] [] Required := by
  refine priced 9998 [(714,p 0xc98a48c520a92730939478c41862083102),(715,p 0x16a50739c2108),(1428,p 0xa52839ce)] ?_
  decide +kernel

theorem step242584 : Forces 13 101 12 [3,1,0,11,5,8,0,6,10,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step338347 : Forces 13 101 13 [3,1,0,0,5,8,11,6,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step338348 : Forces 13 101 13 [3,1,12,0,5,8,11,6,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step338349 : Forces 13 101 13 [3,1,0,12,5,8,11,6,10,0,7,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step338350 : Forces 13 101 13 [3,1,0,0,5,8,11,6,10,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step242585 : Forces 13 101 12 [3,1,0,0,5,8,11,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step338347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338348⟩, step338349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338351 : Forces 13 101 13 [3,1,0,0,5,8,0,6,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step338352 : Forces 13 101 13 [3,1,12,0,5,8,0,6,10,11,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step429840 : Forces 13 101 15 [3,1,0,12,5,8,0,6,10,11,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step429841 : Forces 13 101 15 [3,1,14,12,5,8,0,6,10,11,7,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step429842 : Forces 13 101 15 [3,1,0,12,5,8,14,6,10,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step397999 : Forces 13 101 14 [3,1,0,12,5,8,0,6,10,11,7,2] [] Required := by
  refine splitGap ?_ step429840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429841⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338353 : Forces 13 101 13 [3,1,0,12,5,8,0,6,10,11,7,2] [] Required := by
  refine advance 4 6 ?_ step397999
  decide +kernel

theorem step338354 : Forces 13 101 13 [3,1,0,0,5,8,12,6,10,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step242586 : Forces 13 101 12 [3,1,0,0,5,8,0,6,10,11,7,2] [] Required := by
  refine splitGap ?_ step338351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338352⟩, step338353⟩, True.intro⟩, True.intro⟩, step338354⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158828 : Forces 13 101 11 [3,1,0,0,5,8,0,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step242582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242583⟩, step242584⟩, True.intro⟩, True.intro⟩, step242585⟩, True.intro⟩, True.intro⟩, step242586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242587 : Forces 13 101 12 [3,1,0,0,5,8,0,6,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step242588 : Forces 13 101 12 [3,1,11,0,5,8,0,6,0,10,7,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step338355 : Forces 13 101 13 [3,1,0,11,5,8,0,6,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step338356 : Forces 13 101 13 [3,1,12,11,5,8,0,6,0,10,7,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step429843 : Forces 13 101 15 [3,1,0,11,5,8,12,6,0,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429844 : Forces 13 101 15 [3,1,14,11,5,8,12,6,0,10,7,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step429845 : Forces 13 101 15 [3,1,0,11,5,8,12,6,14,10,7,2] [] Required := by
  refine collision 4 8 8 11 31 ?_
  decide +kernel

theorem step398000 : Forces 13 101 14 [3,1,0,11,5,8,12,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step429843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429845⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338357 : Forces 13 101 13 [3,1,0,11,5,8,12,6,0,10,7,2] [] Required := by
  refine advance 4 6 ?_ step398000
  decide +kernel

theorem step429846 : Forces 13 101 15 [3,1,0,11,5,8,0,6,12,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step429847 : Forces 13 101 15 [3,1,14,11,5,8,0,6,12,10,7,2] [] Required := by
  refine collision 1 5 8 12 31 ?_
  decide +kernel

theorem step429848 : Forces 13 101 15 [3,1,0,11,5,8,14,6,12,10,7,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step398001 : Forces 13 101 14 [3,1,0,11,5,8,0,6,12,10,7,2] [] Required := by
  refine splitGap ?_ step429846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429847⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338358 : Forces 13 101 13 [3,1,0,11,5,8,0,6,12,10,7,2] [] Required := by
  refine advance 4 6 ?_ step398001
  decide +kernel

theorem step242589 : Forces 13 101 12 [3,1,0,11,5,8,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step338355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338356⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338357⟩, True.intro⟩, step338358⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242590 : Forces 13 101 12 [3,1,0,0,5,8,11,6,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step242591 : Forces 13 101 12 [3,1,0,0,5,8,0,6,11,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step158829 : Forces 13 101 11 [3,1,0,0,5,8,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step242587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242588⟩, step242589⟩, True.intro⟩, True.intro⟩, step242590⟩, True.intro⟩, step242591⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94564 : Forces 13 101 10 [3,1,0,0,5,8,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step158824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158825⟩, step158826⟩, True.intro⟩, True.intro⟩, step158827⟩, True.intro⟩, step158828⟩, step158829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46105 : Forces 13 101 9 [3,1,0,0,5,8,0,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step94564
  decide +kernel

theorem step158830 : Forces 13 101 11 [3,1,0,0,5,0,8,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step158831 : Forces 13 101 11 [3,1,10,0,5,0,8,6,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step242592 : Forces 13 101 12 [3,1,0,10,5,0,8,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step242593 : Forces 13 101 12 [3,1,11,10,5,0,8,6,0,0,7,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step338359 : Forces 13 101 13 [3,1,0,10,5,11,8,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step338360 : Forces 13 101 13 [3,1,12,10,5,11,8,6,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step338361 : Forces 13 101 13 [3,1,0,10,5,11,8,6,12,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step338362 : Forces 13 101 13 [3,1,0,10,5,11,8,6,0,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step242594 : Forces 13 101 12 [3,1,0,10,5,11,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step338359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338360⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338361⟩, step338362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242595 : Forces 13 101 12 [3,1,0,10,5,0,8,6,11,0,7,2] [] Required := by
  refine priced 10000 [(135,p 0xc98a48c520528e4c9314418834618828c2),(676,p 0xc98a48c520528e4c831439882c518828c2),(270,p 0x64c524529044831439882c518828c2)] ?_
  decide +kernel

theorem step338363 : Forces 13 101 13 [3,1,0,10,5,0,8,6,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step338364 : Forces 13 101 13 [3,1,12,10,5,0,8,6,0,11,7,2] [] Required := by
  refine priced 6 [(1,p 0x6494a04a4e4473143188)] ?_
  decide +kernel

theorem step338365 : Forces 13 101 13 [3,1,0,10,5,12,8,6,0,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step338366 : Forces 13 101 13 [3,1,0,10,5,0,8,6,12,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step242596 : Forces 13 101 12 [3,1,0,10,5,0,8,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step338363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338364⟩, True.intro⟩, True.intro⟩, step338365⟩, True.intro⟩, True.intro⟩, step338366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158832 : Forces 13 101 11 [3,1,0,10,5,0,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step242592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242593⟩, True.intro⟩, True.intro⟩, step242594⟩, True.intro⟩, True.intro⟩, step242595⟩, step242596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242597 : Forces 13 101 12 [3,1,0,0,5,10,8,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step242598 : Forces 13 101 12 [3,1,11,0,5,10,8,6,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step338367 : Forces 13 101 13 [3,1,0,11,5,10,8,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step338368 : Forces 13 101 13 [3,1,12,11,5,10,8,6,0,0,7,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step338369 : Forces 13 101 13 [3,1,0,11,5,10,8,6,12,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step398002 : Forces 13 101 14 [3,1,0,11,5,10,8,6,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step398003 : Forces 13 101 14 [3,1,13,11,5,10,8,6,0,12,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step398004 : Forces 13 101 14 [3,1,0,11,5,10,8,6,13,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step338370 : Forces 13 101 13 [3,1,0,11,5,10,8,6,0,12,7,2] [] Required := by
  refine splitGap ?_ step398002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398003⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398004⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242599 : Forces 13 101 12 [3,1,0,11,5,10,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step338367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338368⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338369⟩, step338370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338371 : Forces 13 101 13 [3,1,0,0,5,10,8,6,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step338372 : Forces 13 101 13 [3,1,12,0,5,10,8,6,11,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step338373 : Forces 13 101 13 [3,1,0,12,5,10,8,6,11,0,7,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step338374 : Forces 13 101 13 [3,1,0,0,5,10,8,6,11,12,7,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step242600 : Forces 13 101 12 [3,1,0,0,5,10,8,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step338371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338372⟩, step338373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242601 : Forces 13 101 12 [3,1,0,0,5,10,8,6,0,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step158833 : Forces 13 101 11 [3,1,0,0,5,10,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step242597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242598⟩, step242599⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242600⟩, step242601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242602 : Forces 13 101 12 [3,1,0,0,5,0,8,6,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step242603 : Forces 13 101 12 [3,1,11,0,5,0,8,6,10,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step242604 : Forces 13 101 12 [3,1,0,11,5,0,8,6,10,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step242605 : Forces 13 101 12 [3,1,0,0,5,11,8,6,10,0,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step242606 : Forces 13 101 12 [3,1,0,0,5,0,8,6,10,11,7,2] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step158834 : Forces 13 101 11 [3,1,0,0,5,0,8,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step242602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242603⟩, step242604⟩, True.intro⟩, step242605⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242607 : Forces 13 101 12 [3,1,0,0,5,0,8,6,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step398005 : Forces 13 101 14 [3,1,11,0,5,0,8,6,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step398006 : Forces 13 101 14 [3,1,11,13,5,0,8,6,0,10,7,2] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step398007 : Forces 13 101 14 [3,1,11,0,5,13,8,6,0,10,7,2] [] Required := by
  refine priced 2 [(1,p 0x94a42908),(1,p 0x4a52)] ?_
  decide +kernel

theorem step398008 : Forces 13 101 14 [3,1,11,0,5,0,8,6,13,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step338375 : Forces 13 101 13 [3,1,11,0,5,0,8,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step398005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step398006⟩, True.intro⟩, step398007⟩, True.intro⟩, True.intro⟩, step398008⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242608 : Forces 13 101 12 [3,1,11,0,5,0,8,6,0,10,7,2] [] Required := by
  refine advance 1 3 ?_ step338375
  decide +kernel

theorem step338376 : Forces 13 101 13 [3,1,0,11,5,0,8,6,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step338377 : Forces 13 101 13 [3,1,12,11,5,0,8,6,0,10,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step338378 : Forces 13 101 13 [3,1,0,11,5,12,8,6,0,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step338379 : Forces 13 101 13 [3,1,0,11,5,0,8,6,12,10,7,2] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step242609 : Forces 13 101 12 [3,1,0,11,5,0,8,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step338376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338377⟩, True.intro⟩, True.intro⟩, step338378⟩, True.intro⟩, True.intro⟩, step338379⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242610 : Forces 13 101 12 [3,1,0,0,5,11,8,6,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step242611 : Forces 13 101 12 [3,1,0,0,5,0,8,6,11,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step158835 : Forces 13 101 11 [3,1,0,0,5,0,8,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step242607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242608⟩, step242609⟩, True.intro⟩, step242610⟩, True.intro⟩, True.intro⟩, step242611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94565 : Forces 13 101 10 [3,1,0,0,5,0,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step158830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158831⟩, step158832⟩, True.intro⟩, step158833⟩, True.intro⟩, True.intro⟩, step158834⟩, step158835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46106 : Forces 13 101 9 [3,1,0,0,5,0,8,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step94565
  decide +kernel

theorem step158836 : Forces 13 101 11 [3,1,0,0,5,0,0,6,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step158837 : Forces 13 101 11 [3,1,10,0,5,0,0,6,8,0,7,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step158838 : Forces 13 101 11 [3,1,0,10,5,0,0,6,8,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step242612 : Forces 13 101 12 [3,1,0,0,5,10,0,6,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step242613 : Forces 13 101 12 [3,1,11,0,5,10,0,6,8,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step242614 : Forces 13 101 12 [3,1,0,11,5,10,0,6,8,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step338380 : Forces 13 101 13 [3,1,0,0,5,10,11,6,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step338381 : Forces 13 101 13 [3,1,12,0,5,10,11,6,8,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step338382 : Forces 13 101 13 [3,1,0,12,5,10,11,6,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step338383 : Forces 13 101 13 [3,1,0,0,5,10,11,6,8,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step242615 : Forces 13 101 12 [3,1,0,0,5,10,11,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step338380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338381⟩, step338382⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242616 : Forces 13 101 12 [3,1,0,0,5,10,0,6,8,11,7,2] [] Required := by
  refine priced 17 [(1,p 0x1524e610728d2c518828c2),(1,p 0x1324e610728d2c518820c2)] ?_
  decide +kernel

theorem step158839 : Forces 13 101 11 [3,1,0,0,5,10,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step242612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242613⟩, step242614⟩, True.intro⟩, True.intro⟩, step242615⟩, True.intro⟩, True.intro⟩, step242616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242617 : Forces 13 101 12 [3,1,0,0,5,0,10,6,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step242618 : Forces 13 101 12 [3,1,11,0,5,0,10,6,8,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step242619 : Forces 13 101 12 [3,1,0,11,5,0,10,6,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step242620 : Forces 13 101 12 [3,1,0,0,5,11,10,6,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step242621 : Forces 13 101 12 [3,1,0,0,5,0,10,6,8,11,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step158840 : Forces 13 101 11 [3,1,0,0,5,0,10,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step242617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242618⟩, step242619⟩, True.intro⟩, step242620⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158841 : Forces 13 101 11 [3,1,0,0,5,0,0,6,8,10,7,2] [] Required := by
  refine priced 9 [(1,p 0x2a990628d2c518828c2)] ?_
  decide +kernel

theorem step94566 : Forces 13 101 10 [3,1,0,0,5,0,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step158836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158837⟩, step158838⟩, True.intro⟩, step158839⟩, step158840⟩, True.intro⟩, True.intro⟩, step158841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46107 : Forces 13 101 9 [3,1,0,0,5,0,0,6,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step94566
  decide +kernel

theorem step158842 : Forces 13 101 11 [3,1,0,0,5,0,0,6,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step158843 : Forces 13 101 11 [3,1,10,0,5,0,0,6,0,8,7,2] [] Required := by
  refine priced 4 [(1,p 0xa9294113463142908),(1,p 0x1294913463142908)] ?_
  decide +kernel

theorem step158844 : Forces 13 101 11 [3,1,0,10,5,0,0,6,0,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step158845 : Forces 13 101 11 [3,1,0,0,5,10,0,6,0,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step242622 : Forces 13 101 12 [3,1,0,0,5,0,10,6,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step242623 : Forces 13 101 12 [3,1,11,0,5,0,10,6,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step242624 : Forces 13 101 12 [3,1,0,11,5,0,10,6,0,8,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step242625 : Forces 13 101 12 [3,1,0,0,5,11,10,6,0,8,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step242626 : Forces 13 101 12 [3,1,0,0,5,0,10,6,11,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step158846 : Forces 13 101 11 [3,1,0,0,5,0,10,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step242622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242623⟩, step242624⟩, True.intro⟩, step242625⟩, True.intro⟩, True.intro⟩, step242626⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158847 : Forces 13 101 11 [3,1,0,0,5,0,0,6,10,8,7,2] [] Required := by
  refine priced 9 [(1,p 0x2a990628d2c518828c2)] ?_
  decide +kernel

theorem step94567 : Forces 13 101 10 [3,1,0,0,5,0,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step158842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158843⟩, step158844⟩, True.intro⟩, step158845⟩, step158846⟩, True.intro⟩, step158847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46108 : Forces 13 101 9 [3,1,0,0,5,0,0,6,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step94567
  decide +kernel

theorem step20266 : Forces 13 101 8 [3,1,0,0,5,0,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step46102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46103⟩, step46104⟩, True.intro⟩, step46105⟩, step46106⟩, True.intro⟩, step46107⟩, step46108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20267 : Forces 13 101 8 [3,1,0,0,5,0,0,0,6,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca6990628f2c518828c2),(1,p 0x1964c5249a688e628d24418820c2),(1,p 0x64c5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step20268 : Forces 13 101 8 [3,1,7,0,5,0,0,0,6,0,0,2] [] Required := by
  refine priced 10 [(1,p 0xcb262925534c831468a41852082902),(1,p 0x32a94a4913c63182108),(1,p 0x64a52889e318c)] ?_
  decide +kernel

theorem step20269 : Forces 13 101 8 [3,1,0,7,5,0,0,0,6,0,0,2] [] Required := by
  refine priced 9999 [(833,p 0xcb262926534c831439882c518828c2),(278,p 0xcb2629255344731439882c518828c2),(556,p 0x19294a1e318c)] ?_
  decide +kernel

theorem step46109 : Forces 13 101 9 [3,1,0,0,5,7,0,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f2c518828c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0x19314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step46110 : Forces 13 101 9 [3,1,8,0,5,7,0,0,6,0,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step46111 : Forces 13 101 9 [3,1,0,8,5,7,0,0,6,0,0,2] [] Required := by
  refine priced 11 [(1,p 0x659314932a92730839439c834618828c2),(1,p 0x64a52839ce)] ?_
  decide +kernel

theorem step94568 : Forces 13 101 10 [3,1,0,0,5,7,8,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step94569 : Forces 13 101 10 [3,1,9,0,5,7,8,0,6,0,0,2] [] Required := by
  refine priced 9998 [(714,p 0x32c98a499290714830941478c41862083102),(715,p 0x32a94a4884202108),(714,p 0x325294)] ?_
  decide +kernel

theorem step94570 : Forces 13 101 10 [3,1,0,9,5,7,8,0,6,0,0,2] [] Required := by
  refine priced 10001 [(435,p 0x1964c524c9483894184a0a34618828c2),(217,p 0xcb2629254941c4a0c2c518820c2),(218,p 0xcb2629254941c4a0c24418820c2),(434,p 0x6593149264a0e24418818c2),(1305,p 0x5ad6)] ?_
  decide +kernel

theorem step94571 : Forces 13 101 10 [3,1,0,0,5,7,8,9,6,0,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step94572 : Forces 13 101 10 [3,1,0,0,5,7,8,0,6,9,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step158848 : Forces 13 101 11 [3,1,0,0,5,7,8,0,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step158849 : Forces 13 101 11 [3,1,10,0,5,7,8,0,6,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step158850 : Forces 13 101 11 [3,1,0,10,5,7,8,0,6,0,9,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step158851 : Forces 13 101 11 [3,1,0,0,5,7,8,10,6,0,9,2] [] Required := by
  refine priced 11 [(1,p 0x19314914a40f2c518820c2),(1,p 0xc94a48b1c318818c2)] ?_
  decide +kernel

theorem step158852 : Forces 13 101 11 [3,1,0,0,5,7,8,0,6,10,9,2] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step94573 : Forces 13 101 10 [3,1,0,0,5,7,8,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step158848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158849⟩, step158850⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158851⟩, True.intro⟩, step158852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46112 : Forces 13 101 9 [3,1,0,0,5,7,8,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step94568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94569⟩, step94570⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94571⟩, True.intro⟩, step94572⟩, step94573⟩, True.intro⟩
  decide +kernel

theorem step46113 : Forces 13 101 9 [3,1,0,0,5,7,0,8,6,0,0,2] [] Required := by
  refine priced 20 [(1,p 0x659314918a41524e612728d34618828c2),(1,p 0x659314918a41524e612728d2c518828c2)] ?_
  decide +kernel

theorem step94574 : Forces 13 101 10 [3,1,0,0,5,7,0,0,6,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step94575 : Forces 13 101 10 [3,1,9,0,5,7,0,0,6,8,0,2] [] Required := by
  refine priced 9999 [(588,p 0x3262d4316932a94730939478c41862083102),(98,p 0x3262d431692a990730739468c41862083102),(589,p 0xc96b5113c73982108),(588,p 0x325ad444739c2108),(588,p 0x316b2239ce)] ?_
  decide +kernel

theorem step94576 : Forces 13 101 10 [3,1,0,9,5,7,0,0,6,8,0,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step94577 : Forces 13 101 10 [3,1,0,0,5,7,9,0,6,8,0,2] [] Required := by
  refine priced 10005 [(556,p 0x3262d4316932520e290612828f34618830c2),(555,p 0xc98b50c5a4990838d1c318818c2),(556,p 0x19316a12840b1c318818c2)] ?_
  decide +kernel

theorem step94578 : Forces 13 101 10 [3,1,0,0,5,7,0,9,6,8,0,2] [] Required := by
  refine priced 9999 [(370,p 0x3262d4316918b41524e610728d34618828c2),(741,p 0x3262d4316918b41524e610728d2c518820c2)] ?_
  decide +kernel

theorem step94579 : Forces 13 101 10 [3,1,0,0,5,7,0,0,6,8,9,2] [] Required := by
  refine priced 10000 [(476,p 0x65524e612728f34618830c2),(476,p 0x5511ce60e728d1c318818c2),(477,p 0x4d11ce60e728d1c318818c2),(476,p 0x2678e730b1c318818c2)] ?_
  decide +kernel

theorem step46114 : Forces 13 101 9 [3,1,0,0,5,7,0,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step94574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94575⟩, step94576⟩, True.intro⟩, True.intro⟩, step94577⟩, step94578⟩, True.intro⟩, True.intro⟩, step94579⟩, True.intro⟩
  decide +kernel

theorem step94580 : Forces 13 101 10 [3,1,0,0,5,7,0,0,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step94581 : Forces 13 101 10 [3,1,9,0,5,7,0,0,6,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step94582 : Forces 13 101 10 [3,1,0,9,5,7,0,0,6,0,8,2] [] Required := by
  refine priced 10005 [(435,p 0x19314932a92730939439c834618830c2),(435,p 0x19314932a92730839439c834618828c2),(869,p 0xa52839ce)] ?_
  decide +kernel

theorem step242627 : Forces 13 101 12 [3,1,0,0,5,7,9,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step242628 : Forces 13 101 12 [3,1,11,0,5,7,9,0,6,0,8,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step242629 : Forces 13 101 12 [3,1,0,11,5,7,9,0,6,0,8,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step398009 : Forces 13 101 14 [3,1,0,0,5,7,9,11,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step398010 : Forces 13 101 14 [3,1,13,0,5,7,9,11,6,0,8,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step398011 : Forces 13 101 14 [3,1,0,13,5,7,9,11,6,0,8,2] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c34618830c2)] ?_
  decide +kernel

theorem step398012 : Forces 13 101 14 [3,1,0,0,5,7,9,11,6,13,8,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step338384 : Forces 13 101 13 [3,1,0,0,5,7,9,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step398009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398010⟩, step398011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242630 : Forces 13 101 12 [3,1,0,0,5,7,9,11,6,0,8,2] [] Required := by
  refine advance 4 6 ?_ step338384
  decide +kernel

theorem step242631 : Forces 13 101 12 [3,1,0,0,5,7,9,0,6,11,8,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step158853 : Forces 13 101 11 [3,1,0,0,5,7,9,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step242627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242628⟩, step242629⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242630⟩, True.intro⟩, step242631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94583 : Forces 13 101 10 [3,1,0,0,5,7,9,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step158853
  decide +kernel

theorem step242632 : Forces 13 101 12 [3,1,0,0,5,7,0,9,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step242633 : Forces 13 101 12 [3,1,11,0,5,7,0,9,6,0,8,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step242634 : Forces 13 101 12 [3,1,0,11,5,7,0,9,6,0,8,2] [] Required := by
  refine priced 9997 [(278,p 0xc98a48c520b94730939441c834618830c2),(555,p 0xc98a48c520a92730939439c834618830c2)] ?_
  decide +kernel

theorem step242635 : Forces 13 101 12 [3,1,0,0,5,7,11,9,6,0,8,2] [] Required := by
  refine priced 9998 [(238,p 0x326292314814a38f34618828c2),(714,p 0x326292314814a38f2c518828c2),(477,p 0x294a0e18c4)] ?_
  decide +kernel

theorem step398013 : Forces 13 101 14 [3,1,0,0,5,7,0,9,6,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step398014 : Forces 13 101 14 [3,1,13,0,5,7,0,9,6,11,8,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step398015 : Forces 13 101 14 [3,1,0,13,5,7,0,9,6,11,8,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step398016 : Forces 13 101 14 [3,1,0,0,5,7,13,9,6,11,8,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step338385 : Forces 13 101 13 [3,1,0,0,5,7,0,9,6,11,8,2] [] Required := by
  refine splitGap ?_ step398013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398014⟩, step398015⟩, True.intro⟩, True.intro⟩, step398016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242636 : Forces 13 101 12 [3,1,0,0,5,7,0,9,6,11,8,2] [] Required := by
  refine advance 4 6 ?_ step338385
  decide +kernel

theorem step158854 : Forces 13 101 11 [3,1,0,0,5,7,0,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step242632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242633⟩, step242634⟩, True.intro⟩, True.intro⟩, step242635⟩, True.intro⟩, True.intro⟩, step242636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94584 : Forces 13 101 10 [3,1,0,0,5,7,0,9,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step158854
  decide +kernel

theorem step94585 : Forces 13 101 10 [3,1,0,0,5,7,0,0,6,9,8,2] [] Required := by
  refine priced 9 [(1,p 0x5511ce60e728d1c318818c2),(1,p 0x54f1ce60e728d1c318818c2),(1,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step46115 : Forces 13 101 9 [3,1,0,0,5,7,0,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step94580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94581⟩, step94582⟩, True.intro⟩, True.intro⟩, step94583⟩, step94584⟩, True.intro⟩, step94585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20270 : Forces 13 101 8 [3,1,0,0,5,7,0,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step46109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46110⟩, step46111⟩, True.intro⟩, True.intro⟩, step46112⟩, step46113⟩, True.intro⟩, step46114⟩, step46115⟩, True.intro⟩
  decide +kernel

end Pure13L101
