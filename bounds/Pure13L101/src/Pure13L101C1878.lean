import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step93984 : Forces 13 101 10 [3,1,0,0,0,0,8,6,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step93985 : Forces 13 101 10 [3,1,9,0,0,0,8,6,0,0,2,5] [] Required := by
  refine priced 1 [(1,p 0x5494a46962108)] ?_
  decide +kernel

theorem step158043 : Forces 13 101 11 [3,1,0,9,0,0,8,6,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step158044 : Forces 13 101 11 [3,1,10,9,0,0,8,6,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step241348 : Forces 13 101 12 [3,1,0,9,10,0,8,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step241349 : Forces 13 101 12 [3,1,11,9,10,0,8,6,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step241350 : Forces 13 101 12 [3,1,0,9,10,11,8,6,0,0,2,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step241351 : Forces 13 101 12 [3,1,0,9,10,0,8,6,11,0,2,5] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step336861 : Forces 13 101 13 [3,1,0,9,10,0,8,6,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step336862 : Forces 13 101 13 [3,1,12,9,10,0,8,6,0,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step443444 : Forces 13 101 16 [3,1,0,9,10,12,8,6,0,11,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443445 : Forces 13 101 16 [3,1,15,9,10,12,8,6,0,11,2,5] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step443446 : Forces 13 101 16 [3,1,0,9,10,12,8,6,15,11,2,5] [] Required := by
  refine collision 5 8 8 10 26 ?_
  decide +kernel

theorem step429683 : Forces 13 101 15 [3,1,0,9,10,12,8,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step443444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397525 : Forces 13 101 14 [3,1,0,9,10,12,8,6,0,11,2,5] [] Required := by
  refine advance 6 8 ?_ step429683
  decide +kernel

theorem step336863 : Forces 13 101 13 [3,1,0,9,10,12,8,6,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step397525
  decide +kernel

theorem step336864 : Forces 13 101 13 [3,1,0,9,10,0,8,6,12,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step241352 : Forces 13 101 12 [3,1,0,9,10,0,8,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step336861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336862⟩, True.intro⟩, True.intro⟩, step336863⟩, True.intro⟩, True.intro⟩, step336864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158045 : Forces 13 101 11 [3,1,0,9,10,0,8,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step241348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241349⟩, True.intro⟩, True.intro⟩, step241350⟩, True.intro⟩, True.intro⟩, step241351⟩, step241352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241353 : Forces 13 101 12 [3,1,0,9,0,10,8,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step241354 : Forces 13 101 12 [3,1,11,9,0,10,8,6,0,0,2,5] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step336865 : Forces 13 101 13 [3,1,0,9,11,10,8,6,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336866 : Forces 13 101 13 [3,1,12,9,11,10,8,6,0,0,2,5] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step336867 : Forces 13 101 13 [3,1,0,9,11,10,8,6,12,0,2,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step336868 : Forces 13 101 13 [3,1,0,9,11,10,8,6,0,12,2,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step241355 : Forces 13 101 12 [3,1,0,9,11,10,8,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step336865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336867⟩, step336868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336869 : Forces 13 101 13 [3,1,0,9,0,10,8,6,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336870 : Forces 13 101 13 [3,1,12,9,0,10,8,6,11,0,2,5] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step397526 : Forces 13 101 14 [3,1,0,9,12,10,8,6,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397527 : Forces 13 101 14 [3,1,13,9,12,10,8,6,11,0,2,5] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step397528 : Forces 13 101 14 [3,1,0,9,12,10,8,6,11,13,2,5] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step336871 : Forces 13 101 13 [3,1,0,9,12,10,8,6,11,0,2,5] [] Required := by
  refine splitGap ?_ step397526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336872 : Forces 13 101 13 [3,1,0,9,0,10,8,6,11,12,2,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step241356 : Forces 13 101 12 [3,1,0,9,0,10,8,6,11,0,2,5] [] Required := by
  refine splitGap ?_ step336869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336870⟩, True.intro⟩, step336871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241357 : Forces 13 101 12 [3,1,0,9,0,10,8,6,0,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step158046 : Forces 13 101 11 [3,1,0,9,0,10,8,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step241353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241354⟩, True.intro⟩, step241355⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241356⟩, step241357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158047 : Forces 13 101 11 [3,1,0,9,0,0,8,6,10,0,2,5] [] Required := by
  refine priced 33 [(1,p 0x19314918a40a51c9a239482c518828c2),(2,p 0xc98a48c5209a239482c518828c2),(1,p 0x64b52489a294824418820c2)] ?_
  decide +kernel

theorem step241358 : Forces 13 101 12 [3,1,0,9,0,0,8,6,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step241359 : Forces 13 101 12 [3,1,11,9,0,0,8,6,0,10,2,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step241360 : Forces 13 101 12 [3,1,0,9,11,0,8,6,0,10,2,5] [] Required := by
  refine priced 10004 [(667,p 0x64c4a05a4e4c831439882c518828c2),(2000,p 0x4a5218c60e18c4),(2000,p 0x318c)] ?_
  decide +kernel

theorem step397529 : Forces 13 101 14 [3,1,0,9,0,11,8,6,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step397530 : Forces 13 101 14 [3,1,13,9,0,11,8,6,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step443447 : Forces 13 101 16 [3,1,0,9,13,11,8,6,0,10,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443448 : Forces 13 101 16 [3,1,15,9,13,11,8,6,0,10,2,5] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step443449 : Forces 13 101 16 [3,1,0,9,13,11,8,6,15,10,2,5] [] Required := by
  refine collision 4 7 8 12 32 ?_
  decide +kernel

theorem step429684 : Forces 13 101 15 [3,1,0,9,13,11,8,6,0,10,2,5] [] Required := by
  refine splitGap ?_ step443447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443448⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443449⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397531 : Forces 13 101 14 [3,1,0,9,13,11,8,6,0,10,2,5] [] Required := by
  refine advance 6 8 ?_ step429684
  decide +kernel

theorem step397532 : Forces 13 101 14 [3,1,0,9,0,11,8,6,13,10,2,5] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step336873 : Forces 13 101 13 [3,1,0,9,0,11,8,6,0,10,2,5] [] Required := by
  refine splitGap ?_ step397529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397530⟩, True.intro⟩, step397531⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241361 : Forces 13 101 12 [3,1,0,9,0,11,8,6,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step336873
  decide +kernel

theorem step241362 : Forces 13 101 12 [3,1,0,9,0,0,8,6,11,10,2,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step158048 : Forces 13 101 11 [3,1,0,9,0,0,8,6,0,10,2,5] [] Required := by
  refine splitGap ?_ step241358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241359⟩, True.intro⟩, step241360⟩, step241361⟩, True.intro⟩, True.intro⟩, step241362⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93986 : Forces 13 101 10 [3,1,0,9,0,0,8,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step158043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158044⟩, True.intro⟩, step158045⟩, step158046⟩, True.intro⟩, True.intro⟩, step158047⟩, step158048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158049 : Forces 13 101 11 [3,1,0,0,9,0,8,6,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step158050 : Forces 13 101 11 [3,1,10,0,9,0,8,6,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step241363 : Forces 13 101 12 [3,1,0,10,9,0,8,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step241364 : Forces 13 101 12 [3,1,11,10,9,0,8,6,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step241365 : Forces 13 101 12 [3,1,0,10,9,11,8,6,0,0,2,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step241366 : Forces 13 101 12 [3,1,0,10,9,0,8,6,11,0,2,5] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step336874 : Forces 13 101 13 [3,1,0,10,9,0,8,6,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step336875 : Forces 13 101 13 [3,1,12,10,9,0,8,6,0,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step443450 : Forces 13 101 16 [3,1,0,10,9,12,8,6,0,11,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443451 : Forces 13 101 16 [3,1,15,10,9,12,8,6,0,11,2,5] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step443452 : Forces 13 101 16 [3,1,0,10,9,12,8,6,15,11,2,5] [] Required := by
  refine collision 5 8 8 10 26 ?_
  decide +kernel

theorem step429685 : Forces 13 101 15 [3,1,0,10,9,12,8,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step443450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443451⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397533 : Forces 13 101 14 [3,1,0,10,9,12,8,6,0,11,2,5] [] Required := by
  refine advance 6 8 ?_ step429685
  decide +kernel

theorem step336876 : Forces 13 101 13 [3,1,0,10,9,12,8,6,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step397533
  decide +kernel

theorem step336877 : Forces 13 101 13 [3,1,0,10,9,0,8,6,12,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step241367 : Forces 13 101 12 [3,1,0,10,9,0,8,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step336874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336875⟩, True.intro⟩, True.intro⟩, step336876⟩, True.intro⟩, True.intro⟩, step336877⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158051 : Forces 13 101 11 [3,1,0,10,9,0,8,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step241363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241364⟩, True.intro⟩, True.intro⟩, step241365⟩, True.intro⟩, True.intro⟩, step241366⟩, step241367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241368 : Forces 13 101 12 [3,1,0,0,9,10,8,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step241369 : Forces 13 101 12 [3,1,11,0,9,10,8,6,0,0,2,5] [] Required := by
  refine priced 10002 [(1429,p 0x32992940949c58841842082102),(2857,p 0x174c94a02108)] ?_
  decide +kernel

theorem step336878 : Forces 13 101 13 [3,1,0,11,9,10,8,6,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336879 : Forces 13 101 13 [3,1,12,11,9,10,8,6,0,0,2,5] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step336880 : Forces 13 101 13 [3,1,0,11,9,10,8,6,12,0,2,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step336881 : Forces 13 101 13 [3,1,0,11,9,10,8,6,0,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step241370 : Forces 13 101 12 [3,1,0,11,9,10,8,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step336878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336880⟩, step336881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336882 : Forces 13 101 13 [3,1,0,0,9,10,8,6,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step336883 : Forces 13 101 13 [3,1,12,0,9,10,8,6,11,0,2,5] [] Required := by
  refine priced 10000 [(1111,p 0x64b52458841842082102),(2222,p 0xb5282108),(2223,p 0x2108)] ?_
  decide +kernel

theorem step336884 : Forces 13 101 13 [3,1,0,12,9,10,8,6,11,0,2,5] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34618828c2)] ?_
  decide +kernel

theorem step336885 : Forces 13 101 13 [3,1,0,0,9,10,8,6,11,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step241371 : Forces 13 101 12 [3,1,0,0,9,10,8,6,11,0,2,5] [] Required := by
  refine splitGap ?_ step336882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336883⟩, step336884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241372 : Forces 13 101 12 [3,1,0,0,9,10,8,6,0,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step158052 : Forces 13 101 11 [3,1,0,0,9,10,8,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step241368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241369⟩, step241370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241371⟩, step241372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158053 : Forces 13 101 11 [3,1,0,0,9,0,8,6,10,0,2,5] [] Required := by
  refine priced 10001 [(130,p 0x19314918a40b51c992629134618828c2),(779,p 0x19314918a40b51c992628f2c518828c2),(520,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step158054 : Forces 13 101 11 [3,1,0,0,9,0,8,6,0,10,2,5] [] Required := by
  refine priced 5002 [(278,p 0xc98940b49c990628f2c518828c2),(833,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step93987 : Forces 13 101 10 [3,1,0,0,9,0,8,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step158049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158050⟩, step158051⟩, True.intro⟩, step158052⟩, True.intro⟩, True.intro⟩, step158053⟩, step158054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158055 : Forces 13 101 11 [3,1,0,0,0,9,8,6,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step158056 : Forces 13 101 11 [3,1,10,0,0,9,8,6,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step241373 : Forces 13 101 12 [3,1,0,10,0,9,8,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step241374 : Forces 13 101 12 [3,1,11,10,0,9,8,6,0,0,2,5] [] Required := by
  refine priced 3 [(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step336886 : Forces 13 101 13 [3,1,0,10,11,9,8,6,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336887 : Forces 13 101 13 [3,1,12,10,11,9,8,6,0,0,2,5] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step336888 : Forces 13 101 13 [3,1,0,10,11,9,8,6,12,0,2,5] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34618828c2)] ?_
  decide +kernel

theorem step336889 : Forces 13 101 13 [3,1,0,10,11,9,8,6,0,12,2,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step241375 : Forces 13 101 12 [3,1,0,10,11,9,8,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step336886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336888⟩, step336889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241376 : Forces 13 101 12 [3,1,0,10,0,9,8,6,11,0,2,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step336890 : Forces 13 101 13 [3,1,0,10,0,9,8,6,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step336891 : Forces 13 101 13 [3,1,12,10,0,9,8,6,0,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step443453 : Forces 13 101 16 [3,1,0,10,12,9,8,6,0,11,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443454 : Forces 13 101 16 [3,1,15,10,12,9,8,6,0,11,2,5] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step443455 : Forces 13 101 16 [3,1,0,10,12,9,8,6,15,11,2,5] [] Required := by
  refine collision 3 7 7 12 39 ?_
  decide +kernel

theorem step429686 : Forces 13 101 15 [3,1,0,10,12,9,8,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step443453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443454⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443455⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397534 : Forces 13 101 14 [3,1,0,10,12,9,8,6,0,11,2,5] [] Required := by
  refine advance 6 8 ?_ step429686
  decide +kernel

theorem step336892 : Forces 13 101 13 [3,1,0,10,12,9,8,6,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step397534
  decide +kernel

theorem step336893 : Forces 13 101 13 [3,1,0,10,0,9,8,6,12,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step241377 : Forces 13 101 12 [3,1,0,10,0,9,8,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step336890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336891⟩, True.intro⟩, step336892⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336893⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158057 : Forces 13 101 11 [3,1,0,10,0,9,8,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step241373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241374⟩, True.intro⟩, step241375⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241376⟩, step241377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241378 : Forces 13 101 12 [3,1,0,0,10,9,8,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step241379 : Forces 13 101 12 [3,1,11,0,10,9,8,6,0,0,2,5] [] Required := by
  refine priced 10002 [(1429,p 0x32992940949c58841842082102),(2857,p 0x174c94a02108)] ?_
  decide +kernel

theorem step336894 : Forces 13 101 13 [3,1,0,11,10,9,8,6,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336895 : Forces 13 101 13 [3,1,12,11,10,9,8,6,0,0,2,5] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step336896 : Forces 13 101 13 [3,1,0,11,10,9,8,6,12,0,2,5] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34618828c2)] ?_
  decide +kernel

theorem step336897 : Forces 13 101 13 [3,1,0,11,10,9,8,6,0,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step241380 : Forces 13 101 12 [3,1,0,11,10,9,8,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step336894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336896⟩, step336897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241381 : Forces 13 101 12 [3,1,0,0,10,9,8,6,11,0,2,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step241382 : Forces 13 101 12 [3,1,0,0,10,9,8,6,0,11,2,5] [] Required := by
  refine priced 10004 [(556,p 0x3262502d2712930f2c518828c2),(1666,p 0x992940b1c318818c2),(1111,p 0x2108)] ?_
  decide +kernel

theorem step158058 : Forces 13 101 11 [3,1,0,0,10,9,8,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step241378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241379⟩, step241380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241381⟩, step241382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241383 : Forces 13 101 12 [3,1,0,0,0,9,8,6,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step241384 : Forces 13 101 12 [3,1,11,0,0,9,8,6,10,0,2,5] [] Required := by
  refine priced 8 [(1,p 0x1931491e68841842082102),(1,p 0x2d4a1a2108),(1,p 0x162108)] ?_
  decide +kernel

theorem step336898 : Forces 13 101 13 [3,1,0,11,0,9,8,6,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336899 : Forces 13 101 13 [3,1,12,11,0,9,8,6,10,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step336900 : Forces 13 101 13 [3,1,0,11,12,9,8,6,10,0,2,5] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step336901 : Forces 13 101 13 [3,1,0,11,0,9,8,6,10,12,2,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step241385 : Forces 13 101 12 [3,1,0,11,0,9,8,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step336898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336899⟩, True.intro⟩, step336900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336902 : Forces 13 101 13 [3,1,0,0,11,9,8,6,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step336903 : Forces 13 101 13 [3,1,12,0,11,9,8,6,10,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step336904 : Forces 13 101 13 [3,1,0,12,11,9,8,6,10,0,2,5] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step336905 : Forces 13 101 13 [3,1,0,0,11,9,8,6,10,12,2,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step241386 : Forces 13 101 12 [3,1,0,0,11,9,8,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step336902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336903⟩, step336904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241387 : Forces 13 101 12 [3,1,0,0,0,9,8,6,10,11,2,5] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step158059 : Forces 13 101 11 [3,1,0,0,0,9,8,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step241383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241384⟩, step241385⟩, step241386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158060 : Forces 13 101 11 [3,1,0,0,0,9,8,6,0,10,2,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step93988 : Forces 13 101 10 [3,1,0,0,0,9,8,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step158055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158056⟩, step158057⟩, step158058⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158059⟩, step158060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93989 : Forces 13 101 10 [3,1,0,0,0,0,8,6,9,0,2,5] [] Required := by
  refine priced 11 [(1,p 0x326292314816a39344f2c518828c2),(1,p 0x69648e18c4)] ?_
  decide +kernel

theorem step93990 : Forces 13 101 10 [3,1,0,0,0,0,8,6,0,9,2,5] [] Required := by
  refine priced 10001 [(323,p 0x19312818939344f2c518828c2),(322,p 0x19312814939144d24418820c2),(2581,p 0x94a469648e18c4),(2258,p 0x6962108)] ?_
  decide +kernel

theorem step45802 : Forces 13 101 9 [3,1,0,0,0,0,8,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step93984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93985⟩, step93986⟩, step93987⟩, step93988⟩, True.intro⟩, True.intro⟩, step93989⟩, step93990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45803 : Forces 13 101 9 [3,1,0,0,0,0,0,6,8,0,2,5] [] Required := by
  refine priced 8 [(1,p 0x64c5245a904d344d2c518820c2)] ?_
  decide +kernel

theorem step45804 : Forces 13 101 9 [3,1,0,0,0,0,0,6,0,8,2,5] [] Required := by
  refine priced 10 [(1,p 0x325a504d13cd24418820c2),(2,p 0x25291e69648e18c4),(2,p 0x1e6962108)] ?_
  decide +kernel

theorem step45805 : Forces 13 101 9 [3,1,0,0,0,0,0,0,6,0,2,5] [8] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f2c518828c2),(1,p 0xc98a4934d13cd24418820c2),(1,p 0x18a51344f34b1c318818c2)] ?_
  decide +kernel

theorem step45806 : Forces 13 101 9 [3,1,8,0,0,0,0,0,6,0,2,5] [] Required := by
  refine priced 10002 [(476,p 0x64c524ca689e68a41852082102),(953,p 0x64c5249a689e68841842082102),(1428,p 0x2279a294a)] ?_
  decide +kernel

theorem step45807 : Forces 13 101 9 [3,1,0,8,0,0,0,0,6,0,2,5] [] Required := by
  refine priced 10000 [(667,p 0x64c524ca69a239482c518828c2),(666,p 0x64c5249a689e314824418820c2)] ?_
  decide +kernel

theorem step93991 : Forces 13 101 10 [3,1,0,0,8,0,0,0,6,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step93992 : Forces 13 101 10 [3,1,9,0,8,0,0,0,6,0,2,5] [] Required := by
  refine priced 10 [(1,p 0x3262925d33c731468a41852082902),(1,p 0x5a9444f3463142108),(3,p 0x89e318c)] ?_
  decide +kernel

theorem step93993 : Forces 13 101 10 [3,1,0,9,8,0,0,0,6,0,2,5] [] Required := by
  refine priced 10000 [(741,p 0x3262926534c831439882c518828c2),(370,p 0x3262925d344731439882c518828c2),(185,p 0x2d4a1e318c)] ?_
  decide +kernel

theorem step158061 : Forces 13 101 11 [3,1,0,0,8,9,0,0,6,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step158062 : Forces 13 101 11 [3,1,10,0,8,9,0,0,6,0,2,5] [] Required := by
  refine priced 10 [(1,p 0x1931492e990730739468a41852082902),(1,p 0x5a944c739c2108),(1,p 0x2239ce),(2,p 0x39ce)] ?_
  decide +kernel

theorem step241388 : Forces 13 101 12 [3,1,0,10,8,9,0,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step241389 : Forces 13 101 12 [3,1,11,10,8,9,0,0,6,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step336906 : Forces 13 101 13 [3,1,0,10,8,9,11,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336907 : Forces 13 101 13 [3,1,12,10,8,9,11,0,6,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step336908 : Forces 13 101 13 [3,1,0,10,8,9,11,12,6,0,2,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step336909 : Forces 13 101 13 [3,1,0,10,8,9,11,0,6,12,2,5] [] Required := by
  refine collision 5 7 8 11 20 ?_
  decide +kernel

theorem step241390 : Forces 13 101 12 [3,1,0,10,8,9,11,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step336906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336908⟩, True.intro⟩, step336909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241391 : Forces 13 101 12 [3,1,0,10,8,9,0,11,6,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step241392 : Forces 13 101 12 [3,1,0,10,8,9,0,0,6,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step158063 : Forces 13 101 11 [3,1,0,10,8,9,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step241388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241389⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241390⟩, step241391⟩, True.intro⟩, step241392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241393 : Forces 13 101 12 [3,1,0,0,8,9,10,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step397535 : Forces 13 101 14 [3,1,11,0,8,9,10,0,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step397536 : Forces 13 101 14 [3,1,11,13,8,9,10,0,6,0,2,5] [] Required := by
  refine priced 10002 [(441,p 0x64c524c9283894184a0a),(147,p 0x32629264941c4a0c),(687,p 0x3262924c941c420c),(49,p 0x64c5244a10),(147,p 0x54a5244a10)] ?_
  decide +kernel

theorem step397537 : Forces 13 101 14 [3,1,11,0,8,9,10,13,6,0,2,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step397538 : Forces 13 101 14 [3,1,11,0,8,9,10,0,6,13,2,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step336910 : Forces 13 101 13 [3,1,11,0,8,9,10,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step397535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step397536⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397537⟩, True.intro⟩, step397538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241394 : Forces 13 101 12 [3,1,11,0,8,9,10,0,6,0,2,5] [] Required := by
  refine advance 1 3 ?_ step336910
  decide +kernel

theorem step241395 : Forces 13 101 12 [3,1,0,11,8,9,10,0,6,0,2,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step241396 : Forces 13 101 12 [3,1,0,0,8,9,10,11,6,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step241397 : Forces 13 101 12 [3,1,0,0,8,9,10,0,6,11,2,5] [] Required := by
  refine collision 5 7 8 11 19 ?_
  decide +kernel

theorem step158064 : Forces 13 101 11 [3,1,0,0,8,9,10,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step241393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241394⟩, step241395⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241396⟩, True.intro⟩, step241397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241398 : Forces 13 101 12 [3,1,0,0,8,9,0,10,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step241399 : Forces 13 101 12 [3,1,11,0,8,9,0,10,6,0,2,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839468a41852082902),(1,p 0x39ce)] ?_
  decide +kernel

theorem step241400 : Forces 13 101 12 [3,1,0,11,8,9,0,10,6,0,2,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step336911 : Forces 13 101 13 [3,1,0,0,8,9,11,10,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step336912 : Forces 13 101 13 [3,1,12,0,8,9,11,10,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step336913 : Forces 13 101 13 [3,1,0,12,8,9,11,10,6,0,2,5] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step336914 : Forces 13 101 13 [3,1,0,0,8,9,11,10,6,12,2,5] [] Required := by
  refine collision 5 7 8 11 20 ?_
  decide +kernel

theorem step241401 : Forces 13 101 12 [3,1,0,0,8,9,11,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step336911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336912⟩, step336913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241402 : Forces 13 101 12 [3,1,0,0,8,9,0,10,6,11,2,5] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step158065 : Forces 13 101 11 [3,1,0,0,8,9,0,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step241398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241399⟩, step241400⟩, True.intro⟩, True.intro⟩, step241401⟩, True.intro⟩, True.intro⟩, step241402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158066 : Forces 13 101 11 [3,1,0,0,8,9,0,0,6,10,2,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step93994 : Forces 13 101 10 [3,1,0,0,8,9,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step158061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158062⟩, step158063⟩, True.intro⟩, True.intro⟩, step158064⟩, step158065⟩, True.intro⟩, step158066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158067 : Forces 13 101 11 [3,1,0,0,8,0,9,0,6,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step158068 : Forces 13 101 11 [3,1,10,0,8,0,9,0,6,0,2,5] [] Required := by
  refine priced 10000 [(526,p 0x1931492a4a0e44731468a41852082902),(1053,p 0x193149264a0e44731458841842082102),(1579,p 0x8420318c)] ?_
  decide +kernel

theorem step241403 : Forces 13 101 12 [3,1,0,10,8,0,9,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step241404 : Forces 13 101 12 [3,1,11,10,8,0,9,0,6,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step336915 : Forces 13 101 13 [3,1,0,10,8,11,9,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336916 : Forces 13 101 13 [3,1,12,10,8,11,9,0,6,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step336917 : Forces 13 101 13 [3,1,0,10,8,11,9,12,6,0,2,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step336918 : Forces 13 101 13 [3,1,0,10,8,11,9,0,6,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step241405 : Forces 13 101 12 [3,1,0,10,8,11,9,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step336915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336917⟩, True.intro⟩, step336918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241406 : Forces 13 101 12 [3,1,0,10,8,0,9,11,6,0,2,5] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step241407 : Forces 13 101 12 [3,1,0,10,8,0,9,0,6,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step158069 : Forces 13 101 11 [3,1,0,10,8,0,9,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step241403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241404⟩, True.intro⟩, True.intro⟩, step241405⟩, True.intro⟩, step241406⟩, True.intro⟩, step241407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241408 : Forces 13 101 12 [3,1,0,0,8,10,9,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step397539 : Forces 13 101 14 [3,1,11,0,8,10,9,0,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step397540 : Forces 13 101 14 [3,1,11,13,8,10,9,0,6,0,2,5] [] Required := by
  refine priced 10000 [(667,p 0x64c524c928389418420a),(666,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step397541 : Forces 13 101 14 [3,1,11,0,8,10,9,13,6,0,2,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step397542 : Forces 13 101 14 [3,1,11,0,8,10,9,0,6,13,2,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step336919 : Forces 13 101 13 [3,1,11,0,8,10,9,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step397539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step397540⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397541⟩, True.intro⟩, step397542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241409 : Forces 13 101 12 [3,1,11,0,8,10,9,0,6,0,2,5] [] Required := by
  refine advance 1 3 ?_ step336919
  decide +kernel

theorem step241410 : Forces 13 101 12 [3,1,0,11,8,10,9,0,6,0,2,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step336920 : Forces 13 101 13 [3,1,0,0,8,10,9,11,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step429687 : Forces 13 101 15 [3,1,12,0,8,10,9,11,6,0,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step429688 : Forces 13 101 15 [3,1,12,14,8,10,9,11,6,0,2,5] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step429689 : Forces 13 101 15 [3,1,12,0,8,10,9,11,6,14,2,5] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step397543 : Forces 13 101 14 [3,1,12,0,8,10,9,11,6,0,2,5] [] Required := by
  refine splitGap ?_ step429687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336921 : Forces 13 101 13 [3,1,12,0,8,10,9,11,6,0,2,5] [] Required := by
  refine advance 1 3 ?_ step397543
  decide +kernel

theorem step336922 : Forces 13 101 13 [3,1,0,12,8,10,9,11,6,0,2,5] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step336923 : Forces 13 101 13 [3,1,0,0,8,10,9,11,6,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step241411 : Forces 13 101 12 [3,1,0,0,8,10,9,11,6,0,2,5] [] Required := by
  refine splitGap ?_ step336920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336921⟩, step336922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241412 : Forces 13 101 12 [3,1,0,0,8,10,9,0,6,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step158070 : Forces 13 101 11 [3,1,0,0,8,10,9,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step241408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241409⟩, step241410⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241411⟩, True.intro⟩, step241412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241413 : Forces 13 101 12 [3,1,0,0,8,0,9,10,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step241414 : Forces 13 101 12 [3,1,11,0,8,0,9,10,6,0,2,5] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step241415 : Forces 13 101 12 [3,1,0,11,8,0,9,10,6,0,2,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step241416 : Forces 13 101 12 [3,1,0,0,8,11,9,10,6,0,2,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step241417 : Forces 13 101 12 [3,1,0,0,8,0,9,10,6,11,2,5] [] Required := by
  refine collision 6 8 8 11 19 ?_
  decide +kernel

theorem step158071 : Forces 13 101 11 [3,1,0,0,8,0,9,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step241413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241414⟩, step241415⟩, True.intro⟩, step241416⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158072 : Forces 13 101 11 [3,1,0,0,8,0,9,0,6,10,2,5] [] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step93995 : Forces 13 101 10 [3,1,0,0,8,0,9,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step158067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158068⟩, step158069⟩, True.intro⟩, step158070⟩, True.intro⟩, step158071⟩, True.intro⟩, step158072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93996 : Forces 13 101 10 [3,1,0,0,8,0,0,9,6,0,2,5] [] Required := by
  refine priced 9 [(1,p 0x326292314826990628d2c518828c2)] ?_
  decide +kernel

theorem step93997 : Forces 13 101 10 [3,1,0,0,8,0,0,0,6,9,2,5] [] Required := by
  refine priced 18 [(1,p 0xca6990628f2c518828c2),(1,p 0x9a688e628d24418820c2),(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step45808 : Forces 13 101 9 [3,1,0,0,8,0,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step93991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93992⟩, step93993⟩, True.intro⟩, step93994⟩, step93995⟩, step93996⟩, True.intro⟩, step93997⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
