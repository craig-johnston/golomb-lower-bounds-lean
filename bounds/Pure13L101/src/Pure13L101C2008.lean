import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step96948 : Forces 13 101 10 [3,1,0,0,8,6,0,0,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step96949 : Forces 13 101 10 [3,1,9,0,8,6,0,0,0,0,5,2] [] Required := by
  refine priced 10000 [(417,p 0x32caa992730839478c41862083102),(416,p 0x32caa890730739468c41862082902),(4167,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step162240 : Forces 13 101 11 [3,1,0,9,8,6,0,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step162241 : Forces 13 101 11 [3,1,10,9,8,6,0,0,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step247812 : Forces 13 101 12 [3,1,0,9,8,6,10,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step247813 : Forces 13 101 12 [3,1,11,9,8,6,10,0,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step344423 : Forces 13 101 13 [3,1,0,9,8,6,10,11,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step344424 : Forces 13 101 13 [3,1,12,9,8,6,10,11,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step344425 : Forces 13 101 13 [3,1,0,9,8,6,10,11,12,0,5,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step344426 : Forces 13 101 13 [3,1,0,9,8,6,10,11,0,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step247814 : Forces 13 101 12 [3,1,0,9,8,6,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step344423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344425⟩, step344426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344427 : Forces 13 101 13 [3,1,0,9,8,6,10,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step344428 : Forces 13 101 13 [3,1,12,9,8,6,10,0,11,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step344429 : Forces 13 101 13 [3,1,0,9,8,6,10,12,11,0,5,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step344430 : Forces 13 101 13 [3,1,0,9,8,6,10,0,11,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step247815 : Forces 13 101 12 [3,1,0,9,8,6,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step344427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344429⟩, True.intro⟩, step344430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247816 : Forces 13 101 12 [3,1,0,9,8,6,10,0,0,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step162242 : Forces 13 101 11 [3,1,0,9,8,6,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step247812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247814⟩, step247815⟩, step247816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247817 : Forces 13 101 12 [3,1,0,9,8,6,0,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step247818 : Forces 13 101 12 [3,1,11,9,8,6,0,10,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step247819 : Forces 13 101 12 [3,1,0,9,8,6,11,10,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step344431 : Forces 13 101 13 [3,1,0,9,8,6,0,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step344432 : Forces 13 101 13 [3,1,12,9,8,6,0,10,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step401744 : Forces 13 101 14 [3,1,0,9,8,6,12,10,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401745 : Forces 13 101 14 [3,1,13,9,8,6,12,10,11,0,5,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step401746 : Forces 13 101 14 [3,1,0,9,8,6,12,10,11,13,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step344433 : Forces 13 101 13 [3,1,0,9,8,6,12,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step401744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344434 : Forces 13 101 13 [3,1,0,9,8,6,0,10,11,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step247820 : Forces 13 101 12 [3,1,0,9,8,6,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step344431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344432⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344433⟩, True.intro⟩, True.intro⟩, step344434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344435 : Forces 13 101 13 [3,1,0,9,8,6,0,10,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step344436 : Forces 13 101 13 [3,1,12,9,8,6,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step344437 : Forces 13 101 13 [3,1,0,9,8,6,12,10,0,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step344438 : Forces 13 101 13 [3,1,0,9,8,6,0,10,12,11,5,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step247821 : Forces 13 101 12 [3,1,0,9,8,6,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step344435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344436⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344437⟩, True.intro⟩, step344438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162243 : Forces 13 101 11 [3,1,0,9,8,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step247817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247818⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247819⟩, True.intro⟩, step247820⟩, step247821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247822 : Forces 13 101 12 [3,1,0,9,8,6,0,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step247823 : Forces 13 101 12 [3,1,11,9,8,6,0,0,10,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step247824 : Forces 13 101 12 [3,1,0,9,8,6,11,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step344439 : Forces 13 101 13 [3,1,0,9,8,6,0,11,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step344440 : Forces 13 101 13 [3,1,12,9,8,6,0,11,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step344441 : Forces 13 101 13 [3,1,0,9,8,6,12,11,10,0,5,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step344442 : Forces 13 101 13 [3,1,0,9,8,6,0,11,10,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step247825 : Forces 13 101 12 [3,1,0,9,8,6,0,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step344439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344440⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344441⟩, True.intro⟩, True.intro⟩, step344442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344443 : Forces 13 101 13 [3,1,0,9,8,6,0,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step344444 : Forces 13 101 13 [3,1,12,9,8,6,0,0,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step344445 : Forces 13 101 13 [3,1,0,9,8,6,12,0,10,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step401747 : Forces 13 101 14 [3,1,0,9,8,6,0,12,10,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step401748 : Forces 13 101 14 [3,1,13,9,8,6,0,12,10,11,5,2] [] Required := by
  refine collision 0 4 8 11 26 ?_
  decide +kernel

theorem step444054 : Forces 13 101 16 [3,1,0,9,8,6,13,12,10,11,5,2] [15] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step444055 : Forces 13 101 16 [3,1,15,9,8,6,13,12,10,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step431172 : Forces 13 101 15 [3,1,0,9,8,6,13,12,10,11,5,2] [] Required := by
  refine splitGap ?_ step444054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401749 : Forces 13 101 14 [3,1,0,9,8,6,13,12,10,11,5,2] [] Required := by
  refine advance 4 6 ?_ step431172
  decide +kernel

theorem step344446 : Forces 13 101 13 [3,1,0,9,8,6,0,12,10,11,5,2] [] Required := by
  refine splitGap ?_ step401747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401748⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247826 : Forces 13 101 12 [3,1,0,9,8,6,0,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step344443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344444⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344445⟩, step344446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162244 : Forces 13 101 11 [3,1,0,9,8,6,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step247822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247823⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247824⟩, step247825⟩, True.intro⟩, step247826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162245 : Forces 13 101 11 [3,1,0,9,8,6,0,0,0,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step96950 : Forces 13 101 10 [3,1,0,9,8,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step162240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162241⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162242⟩, step162243⟩, step162244⟩, step162245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162246 : Forces 13 101 11 [3,1,0,0,8,6,9,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step162247 : Forces 13 101 11 [3,1,10,0,8,6,9,0,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step247827 : Forces 13 101 12 [3,1,0,10,8,6,9,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step247828 : Forces 13 101 12 [3,1,11,10,8,6,9,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step344447 : Forces 13 101 13 [3,1,0,10,8,6,9,11,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step344448 : Forces 13 101 13 [3,1,12,10,8,6,9,11,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step344449 : Forces 13 101 13 [3,1,0,10,8,6,9,11,12,0,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step401750 : Forces 13 101 14 [3,1,0,10,8,6,9,11,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step401751 : Forces 13 101 14 [3,1,13,10,8,6,9,11,0,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step401752 : Forces 13 101 14 [3,1,0,10,8,6,9,11,13,12,5,2] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step344450 : Forces 13 101 13 [3,1,0,10,8,6,9,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step401750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401752⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247829 : Forces 13 101 12 [3,1,0,10,8,6,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step344447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344448⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344449⟩, step344450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344451 : Forces 13 101 13 [3,1,0,10,8,6,9,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step344452 : Forces 13 101 13 [3,1,12,10,8,6,9,0,11,0,5,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step344453 : Forces 13 101 13 [3,1,0,10,8,6,9,12,11,0,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step344454 : Forces 13 101 13 [3,1,0,10,8,6,9,0,11,12,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step247830 : Forces 13 101 12 [3,1,0,10,8,6,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step344451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344453⟩, True.intro⟩, step344454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247831 : Forces 13 101 12 [3,1,0,10,8,6,9,0,0,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step162248 : Forces 13 101 11 [3,1,0,10,8,6,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step247827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247829⟩, step247830⟩, step247831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247832 : Forces 13 101 12 [3,1,0,0,8,6,9,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step247833 : Forces 13 101 12 [3,1,11,0,8,6,9,10,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step247834 : Forces 13 101 12 [3,1,0,11,8,6,9,10,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step344455 : Forces 13 101 13 [3,1,0,0,8,6,9,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step344456 : Forces 13 101 13 [3,1,12,0,8,6,9,10,11,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step401753 : Forces 13 101 14 [3,1,0,12,8,6,9,10,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401754 : Forces 13 101 14 [3,1,13,12,8,6,9,10,11,0,5,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step401755 : Forces 13 101 14 [3,1,0,12,8,6,9,10,11,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step344457 : Forces 13 101 13 [3,1,0,12,8,6,9,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step401753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344458 : Forces 13 101 13 [3,1,0,0,8,6,9,10,11,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247835 : Forces 13 101 12 [3,1,0,0,8,6,9,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step344455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344456⟩, step344457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344459 : Forces 13 101 13 [3,1,0,0,8,6,9,10,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step344460 : Forces 13 101 13 [3,1,12,0,8,6,9,10,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step401756 : Forces 13 101 14 [3,1,0,12,8,6,9,10,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step401757 : Forces 13 101 14 [3,1,13,12,8,6,9,10,0,11,5,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step401758 : Forces 13 101 14 [3,1,0,12,8,6,9,10,13,11,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step344461 : Forces 13 101 13 [3,1,0,12,8,6,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step401756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344462 : Forces 13 101 13 [3,1,0,0,8,6,9,10,12,11,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step247836 : Forces 13 101 12 [3,1,0,0,8,6,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step344459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344460⟩, step344461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344462⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162249 : Forces 13 101 11 [3,1,0,0,8,6,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step247832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247833⟩, step247834⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247835⟩, step247836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247837 : Forces 13 101 12 [3,1,0,0,8,6,9,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step247838 : Forces 13 101 12 [3,1,11,0,8,6,9,0,10,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step344463 : Forces 13 101 13 [3,1,0,11,8,6,9,0,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step344464 : Forces 13 101 13 [3,1,12,11,8,6,9,0,10,0,5,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step401759 : Forces 13 101 14 [3,1,0,11,8,6,9,12,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401760 : Forces 13 101 14 [3,1,13,11,8,6,9,12,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step401761 : Forces 13 101 14 [3,1,0,11,8,6,9,12,10,13,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step344465 : Forces 13 101 13 [3,1,0,11,8,6,9,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step401759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344466 : Forces 13 101 13 [3,1,0,11,8,6,9,0,10,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step247839 : Forces 13 101 12 [3,1,0,11,8,6,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step344463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344465⟩, True.intro⟩, step344466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344467 : Forces 13 101 13 [3,1,0,0,8,6,9,11,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step344468 : Forces 13 101 13 [3,1,12,0,8,6,9,11,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step344469 : Forces 13 101 13 [3,1,0,12,8,6,9,11,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step401762 : Forces 13 101 14 [3,1,0,0,8,6,9,11,10,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step401763 : Forces 13 101 14 [3,1,13,0,8,6,9,11,10,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step401764 : Forces 13 101 14 [3,1,0,13,8,6,9,11,10,12,5,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step344470 : Forces 13 101 13 [3,1,0,0,8,6,9,11,10,12,5,2] [] Required := by
  refine splitGap ?_ step401762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401763⟩, step401764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247840 : Forces 13 101 12 [3,1,0,0,8,6,9,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step344467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344468⟩, step344469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344471 : Forces 13 101 13 [3,1,0,0,8,6,9,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step344472 : Forces 13 101 13 [3,1,12,0,8,6,9,0,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step344473 : Forces 13 101 13 [3,1,0,12,8,6,9,0,10,11,5,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step344474 : Forces 13 101 13 [3,1,0,0,8,6,9,12,10,11,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step247841 : Forces 13 101 12 [3,1,0,0,8,6,9,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step344471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344472⟩, step344473⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344474⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162250 : Forces 13 101 11 [3,1,0,0,8,6,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step247837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247838⟩, step247839⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247840⟩, True.intro⟩, step247841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162251 : Forces 13 101 11 [3,1,0,0,8,6,9,0,0,10,5,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step96951 : Forces 13 101 10 [3,1,0,0,8,6,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step162246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162247⟩, step162248⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162249⟩, step162250⟩, step162251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162252 : Forces 13 101 11 [3,1,0,0,8,6,0,9,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step162253 : Forces 13 101 11 [3,1,10,0,8,6,0,9,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step247842 : Forces 13 101 12 [3,1,0,10,8,6,0,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step247843 : Forces 13 101 12 [3,1,11,10,8,6,0,9,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step344475 : Forces 13 101 13 [3,1,0,10,8,6,11,9,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step344476 : Forces 13 101 13 [3,1,12,10,8,6,11,9,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step401765 : Forces 13 101 14 [3,1,0,10,8,6,11,9,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401766 : Forces 13 101 14 [3,1,13,10,8,6,11,9,12,0,5,2] [] Required := by
  refine collision 1 5 6 9 32 ?_
  decide +kernel

theorem step401767 : Forces 13 101 14 [3,1,0,10,8,6,11,9,12,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step344477 : Forces 13 101 13 [3,1,0,10,8,6,11,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step401765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344478 : Forces 13 101 13 [3,1,0,10,8,6,11,9,0,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step247844 : Forces 13 101 12 [3,1,0,10,8,6,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step344475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344477⟩, step344478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344479 : Forces 13 101 13 [3,1,0,10,8,6,0,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step344480 : Forces 13 101 13 [3,1,12,10,8,6,0,9,11,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step344481 : Forces 13 101 13 [3,1,0,10,8,6,12,9,11,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step401768 : Forces 13 101 14 [3,1,0,10,8,6,0,9,11,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step401769 : Forces 13 101 14 [3,1,13,10,8,6,0,9,11,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step401770 : Forces 13 101 14 [3,1,0,10,8,6,13,9,11,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step344482 : Forces 13 101 13 [3,1,0,10,8,6,0,9,11,12,5,2] [] Required := by
  refine splitGap ?_ step401768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401769⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401770⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247845 : Forces 13 101 12 [3,1,0,10,8,6,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step344479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344480⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344481⟩, True.intro⟩, True.intro⟩, step344482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247846 : Forces 13 101 12 [3,1,0,10,8,6,0,9,0,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step162254 : Forces 13 101 11 [3,1,0,10,8,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step247842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247843⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247844⟩, True.intro⟩, step247845⟩, step247846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247847 : Forces 13 101 12 [3,1,0,0,8,6,10,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step247848 : Forces 13 101 12 [3,1,11,0,8,6,10,9,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step247849 : Forces 13 101 12 [3,1,0,11,8,6,10,9,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step344483 : Forces 13 101 13 [3,1,0,0,8,6,10,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step344484 : Forces 13 101 13 [3,1,12,0,8,6,10,9,11,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step344485 : Forces 13 101 13 [3,1,0,12,8,6,10,9,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step344486 : Forces 13 101 13 [3,1,0,0,8,6,10,9,11,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247850 : Forces 13 101 12 [3,1,0,0,8,6,10,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step344483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344484⟩, step344485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247851 : Forces 13 101 12 [3,1,0,0,8,6,10,9,0,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step162255 : Forces 13 101 11 [3,1,0,0,8,6,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step247847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247848⟩, step247849⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247850⟩, step247851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247852 : Forces 13 101 12 [3,1,0,0,8,6,0,9,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step247853 : Forces 13 101 12 [3,1,11,0,8,6,0,9,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step247854 : Forces 13 101 12 [3,1,0,11,8,6,0,9,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step344487 : Forces 13 101 13 [3,1,0,0,8,6,11,9,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step444056 : Forces 13 101 16 [3,1,12,0,8,6,11,9,10,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444057 : Forces 13 101 16 [3,1,12,15,8,6,11,9,10,0,5,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step444058 : Forces 13 101 16 [3,1,12,0,8,6,11,9,10,15,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step431173 : Forces 13 101 15 [3,1,12,0,8,6,11,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step444056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444057⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401771 : Forces 13 101 14 [3,1,12,0,8,6,11,9,10,0,5,2] [] Required := by
  refine advance 4 6 ?_ step431173
  decide +kernel

theorem step344488 : Forces 13 101 13 [3,1,12,0,8,6,11,9,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step401771
  decide +kernel

theorem step344489 : Forces 13 101 13 [3,1,0,12,8,6,11,9,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step344490 : Forces 13 101 13 [3,1,0,0,8,6,11,9,10,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step247855 : Forces 13 101 12 [3,1,0,0,8,6,11,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step344487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344488⟩, step344489⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344491 : Forces 13 101 13 [3,1,0,0,8,6,0,9,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step344492 : Forces 13 101 13 [3,1,12,0,8,6,0,9,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step344493 : Forces 13 101 13 [3,1,0,12,8,6,0,9,10,11,5,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step344494 : Forces 13 101 13 [3,1,0,0,8,6,12,9,10,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step247856 : Forces 13 101 12 [3,1,0,0,8,6,0,9,10,11,5,2] [] Required := by
  refine splitGap ?_ step344491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344492⟩, step344493⟩, True.intro⟩, True.intro⟩, step344494⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162256 : Forces 13 101 11 [3,1,0,0,8,6,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step247852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247853⟩, step247854⟩, True.intro⟩, True.intro⟩, step247855⟩, True.intro⟩, True.intro⟩, step247856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247857 : Forces 13 101 12 [3,1,0,0,8,6,0,9,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step247858 : Forces 13 101 12 [3,1,11,0,8,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step344495 : Forces 13 101 13 [3,1,0,11,8,6,0,9,0,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step344496 : Forces 13 101 13 [3,1,12,11,8,6,0,9,0,10,5,2] [] Required := by
  refine priced 3 [(1,p 0x1525282239cc)] ?_
  decide +kernel

theorem step401772 : Forces 13 101 14 [3,1,0,11,8,6,12,9,0,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step401773 : Forces 13 101 14 [3,1,13,11,8,6,12,9,0,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step401774 : Forces 13 101 14 [3,1,0,11,8,6,12,9,13,10,5,2] [] Required := by
  refine collision 3 7 7 11 37 ?_
  decide +kernel

theorem step344497 : Forces 13 101 13 [3,1,0,11,8,6,12,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step401772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401773⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401775 : Forces 13 101 14 [3,1,0,11,8,6,0,9,12,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step401776 : Forces 13 101 14 [3,1,13,11,8,6,0,9,12,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step401777 : Forces 13 101 14 [3,1,0,11,8,6,13,9,12,10,5,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step344498 : Forces 13 101 13 [3,1,0,11,8,6,0,9,12,10,5,2] [] Required := by
  refine splitGap ?_ step401775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401776⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247859 : Forces 13 101 12 [3,1,0,11,8,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step344495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344496⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344497⟩, True.intro⟩, step344498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247860 : Forces 13 101 12 [3,1,0,0,8,6,11,9,0,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step344499 : Forces 13 101 13 [3,1,0,0,8,6,0,9,11,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step344500 : Forces 13 101 13 [3,1,12,0,8,6,0,9,11,10,5,2] [] Required := by
  refine priced 2 [(1,p 0x3c73982908)] ?_
  decide +kernel

theorem step344501 : Forces 13 101 13 [3,1,0,12,8,6,0,9,11,10,5,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step344502 : Forces 13 101 13 [3,1,0,0,8,6,12,9,11,10,5,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step247861 : Forces 13 101 12 [3,1,0,0,8,6,0,9,11,10,5,2] [] Required := by
  refine splitGap ?_ step344499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344500⟩, step344501⟩, True.intro⟩, True.intro⟩, step344502⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162257 : Forces 13 101 11 [3,1,0,0,8,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step247857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247858⟩, step247859⟩, True.intro⟩, True.intro⟩, step247860⟩, True.intro⟩, step247861⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96952 : Forces 13 101 10 [3,1,0,0,8,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step162252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162253⟩, step162254⟩, True.intro⟩, True.intro⟩, step162255⟩, True.intro⟩, step162256⟩, step162257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162258 : Forces 13 101 11 [3,1,0,0,8,6,0,0,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step162259 : Forces 13 101 11 [3,1,10,0,8,6,0,0,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step247862 : Forces 13 101 12 [3,1,0,10,8,6,0,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step247863 : Forces 13 101 12 [3,1,11,10,8,6,0,0,9,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step344503 : Forces 13 101 13 [3,1,0,10,8,6,11,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step344504 : Forces 13 101 13 [3,1,12,10,8,6,11,0,9,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step401778 : Forces 13 101 14 [3,1,0,10,8,6,11,12,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401779 : Forces 13 101 14 [3,1,13,10,8,6,11,12,9,0,5,2] [] Required := by
  refine collision 1 5 6 9 32 ?_
  decide +kernel

theorem step401780 : Forces 13 101 14 [3,1,0,10,8,6,11,12,9,13,5,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step344505 : Forces 13 101 13 [3,1,0,10,8,6,11,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step401778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344506 : Forces 13 101 13 [3,1,0,10,8,6,11,0,9,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step247864 : Forces 13 101 12 [3,1,0,10,8,6,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step344503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344505⟩, True.intro⟩, step344506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344507 : Forces 13 101 13 [3,1,0,10,8,6,0,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step344508 : Forces 13 101 13 [3,1,12,10,8,6,0,11,9,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step344509 : Forces 13 101 13 [3,1,0,10,8,6,12,11,9,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step401781 : Forces 13 101 14 [3,1,0,10,8,6,0,11,9,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step401782 : Forces 13 101 14 [3,1,13,10,8,6,0,11,9,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step401783 : Forces 13 101 14 [3,1,0,10,8,6,13,11,9,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step344510 : Forces 13 101 13 [3,1,0,10,8,6,0,11,9,12,5,2] [] Required := by
  refine splitGap ?_ step401781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401782⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247865 : Forces 13 101 12 [3,1,0,10,8,6,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step344507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344508⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344509⟩, True.intro⟩, True.intro⟩, step344510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247866 : Forces 13 101 12 [3,1,0,10,8,6,0,0,9,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step162260 : Forces 13 101 11 [3,1,0,10,8,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step247862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247864⟩, step247865⟩, True.intro⟩, step247866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247867 : Forces 13 101 12 [3,1,0,0,8,6,10,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step247868 : Forces 13 101 12 [3,1,11,0,8,6,10,0,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step344511 : Forces 13 101 13 [3,1,0,11,8,6,10,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step344512 : Forces 13 101 13 [3,1,12,11,8,6,10,0,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step401784 : Forces 13 101 14 [3,1,0,11,8,6,10,12,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401785 : Forces 13 101 14 [3,1,13,11,8,6,10,12,9,0,5,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step401786 : Forces 13 101 14 [3,1,0,11,8,6,10,12,9,13,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step344513 : Forces 13 101 13 [3,1,0,11,8,6,10,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step401784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344514 : Forces 13 101 13 [3,1,0,11,8,6,10,0,9,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step247869 : Forces 13 101 12 [3,1,0,11,8,6,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step344511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344513⟩, True.intro⟩, step344514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344515 : Forces 13 101 13 [3,1,0,0,8,6,10,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step344516 : Forces 13 101 13 [3,1,12,0,8,6,10,11,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step344517 : Forces 13 101 13 [3,1,0,12,8,6,10,11,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step344518 : Forces 13 101 13 [3,1,0,0,8,6,10,11,9,12,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step247870 : Forces 13 101 12 [3,1,0,0,8,6,10,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step344515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344516⟩, step344517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247871 : Forces 13 101 12 [3,1,0,0,8,6,10,0,9,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step162261 : Forces 13 101 11 [3,1,0,0,8,6,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step247867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247868⟩, step247869⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247870⟩, True.intro⟩, step247871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247872 : Forces 13 101 12 [3,1,0,0,8,6,0,10,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step247873 : Forces 13 101 12 [3,1,11,0,8,6,0,10,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step247874 : Forces 13 101 12 [3,1,0,11,8,6,0,10,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step344519 : Forces 13 101 13 [3,1,0,0,8,6,11,10,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step444059 : Forces 13 101 16 [3,1,12,0,8,6,11,10,9,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444060 : Forces 13 101 16 [3,1,12,15,8,6,11,10,9,0,5,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step450876 : Forces 13 101 19 [3,1,12,0,8,6,11,10,9,15,5,2] [18] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step450877 : Forces 13 101 19 [3,1,12,18,8,6,11,10,9,15,5,2] [] Required := by
  refine collision 1 4 8 12 31 ?_
  decide +kernel

theorem step450486 : Forces 13 101 18 [3,1,12,0,8,6,11,10,9,15,5,2] [] Required := by
  refine splitGap ?_ step450876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450877⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step449091 : Forces 13 101 17 [3,1,12,0,8,6,11,10,9,15,5,2] [] Required := by
  refine advance 5 7 ?_ step450486
  decide +kernel

theorem step444061 : Forces 13 101 16 [3,1,12,0,8,6,11,10,9,15,5,2] [] Required := by
  refine advance 0 3 ?_ step449091
  decide +kernel

theorem step431174 : Forces 13 101 15 [3,1,12,0,8,6,11,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step444059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401787 : Forces 13 101 14 [3,1,12,0,8,6,11,10,9,0,5,2] [] Required := by
  refine advance 4 6 ?_ step431174
  decide +kernel

theorem step344520 : Forces 13 101 13 [3,1,12,0,8,6,11,10,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step401787
  decide +kernel

theorem step401788 : Forces 13 101 14 [3,1,0,12,8,6,11,10,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401789 : Forces 13 101 14 [3,1,13,12,8,6,11,10,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step401790 : Forces 13 101 14 [3,1,0,12,8,6,11,10,9,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step344521 : Forces 13 101 13 [3,1,0,12,8,6,11,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step401788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344522 : Forces 13 101 13 [3,1,0,0,8,6,11,10,9,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step247875 : Forces 13 101 12 [3,1,0,0,8,6,11,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step344519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344520⟩, step344521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344523 : Forces 13 101 13 [3,1,0,0,8,6,0,10,9,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step344524 : Forces 13 101 13 [3,1,12,0,8,6,0,10,9,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step344525 : Forces 13 101 13 [3,1,0,12,8,6,0,10,9,11,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step344526 : Forces 13 101 13 [3,1,0,0,8,6,12,10,9,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step247876 : Forces 13 101 12 [3,1,0,0,8,6,0,10,9,11,5,2] [] Required := by
  refine splitGap ?_ step344523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344524⟩, step344525⟩, True.intro⟩, True.intro⟩, step344526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162262 : Forces 13 101 11 [3,1,0,0,8,6,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step247872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247873⟩, step247874⟩, True.intro⟩, True.intro⟩, step247875⟩, True.intro⟩, True.intro⟩, step247876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247877 : Forces 13 101 12 [3,1,0,0,8,6,0,0,9,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step247878 : Forces 13 101 12 [3,1,11,0,8,6,0,0,9,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step247879 : Forces 13 101 12 [3,1,0,11,8,6,0,0,9,10,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step247880 : Forces 13 101 12 [3,1,0,0,8,6,11,0,9,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step344527 : Forces 13 101 13 [3,1,0,0,8,6,0,11,9,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step344528 : Forces 13 101 13 [3,1,12,0,8,6,0,11,9,10,5,2] [] Required := by
  refine priced 11 [(1,p 0x44739858841842082102),(2,p 0x4473982908),(1,p 0x3c73982908)] ?_
  decide +kernel

theorem step344529 : Forces 13 101 13 [3,1,0,12,8,6,0,11,9,10,5,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step344530 : Forces 13 101 13 [3,1,0,0,8,6,12,11,9,10,5,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step247881 : Forces 13 101 12 [3,1,0,0,8,6,0,11,9,10,5,2] [] Required := by
  refine splitGap ?_ step344527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344528⟩, step344529⟩, True.intro⟩, True.intro⟩, step344530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162263 : Forces 13 101 11 [3,1,0,0,8,6,0,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step247877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247878⟩, step247879⟩, True.intro⟩, True.intro⟩, step247880⟩, step247881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96953 : Forces 13 101 10 [3,1,0,0,8,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step162258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162259⟩, step162260⟩, True.intro⟩, True.intro⟩, step162261⟩, step162262⟩, True.intro⟩, step162263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96954 : Forces 13 101 10 [3,1,0,0,8,6,0,0,0,9,5,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step47210 : Forces 13 101 9 [3,1,0,0,8,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step96948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96949⟩, step96950⟩, True.intro⟩, True.intro⟩, step96951⟩, step96952⟩, step96953⟩, step96954⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
