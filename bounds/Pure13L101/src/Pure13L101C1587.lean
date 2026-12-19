import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42340 : Forces 13 101 9 [1,0,0,6,4,0,7,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c99062873105962882),(1,p 0x6594c941c88e62863104922082),(1,p 0x329a6420e3c631438e1882)] ?_
  decide +kernel

theorem step228369 : Forces 13 101 12 [1,8,0,6,4,0,7,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step228370 : Forces 13 101 12 [1,8,11,6,4,0,7,0,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x32ca64a0e4473143188)] ?_
  decide +kernel

theorem step321860 : Forces 13 101 13 [1,8,0,6,4,11,7,0,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step321861 : Forces 13 101 13 [1,8,12,6,4,11,7,0,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step389487 : Forces 13 101 14 [1,8,0,6,4,11,7,12,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step389488 : Forces 13 101 14 [1,8,13,6,4,11,7,12,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step425653 : Forces 13 101 15 [1,8,0,6,4,11,7,12,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425654 : Forces 13 101 15 [1,8,14,6,4,11,7,12,13,0,3,2] [] Required := by
  refine collision 1 5 6 9 32 ?_
  decide +kernel

theorem step425655 : Forces 13 101 15 [1,8,0,6,4,11,7,12,13,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step389489 : Forces 13 101 14 [1,8,0,6,4,11,7,12,13,0,3,2] [] Required := by
  refine splitGap ?_ step425653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389490 : Forces 13 101 14 [1,8,0,6,4,11,7,12,0,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step321862 : Forces 13 101 13 [1,8,0,6,4,11,7,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step389487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389489⟩, step389490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389491 : Forces 13 101 14 [1,8,0,6,4,11,7,0,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step389492 : Forces 13 101 14 [1,8,13,6,4,11,7,0,12,0,3,2] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step425656 : Forces 13 101 15 [1,8,0,6,4,11,7,13,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425657 : Forces 13 101 15 [1,8,14,6,4,11,7,13,12,0,3,2] [] Required := by
  refine collision 1 5 6 9 32 ?_
  decide +kernel

theorem step425658 : Forces 13 101 15 [1,8,0,6,4,11,7,13,12,14,3,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step389493 : Forces 13 101 14 [1,8,0,6,4,11,7,13,12,0,3,2] [] Required := by
  refine splitGap ?_ step425656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389494 : Forces 13 101 14 [1,8,0,6,4,11,7,0,12,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step321863 : Forces 13 101 13 [1,8,0,6,4,11,7,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step389491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389492⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389493⟩, True.intro⟩, step389494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321864 : Forces 13 101 13 [1,8,0,6,4,11,7,0,0,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step228371 : Forces 13 101 12 [1,8,0,6,4,11,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step321860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321862⟩, step321863⟩, step321864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321865 : Forces 13 101 13 [1,8,0,6,4,0,7,11,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step321866 : Forces 13 101 13 [1,8,12,6,4,0,7,11,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step389495 : Forces 13 101 14 [1,8,0,6,4,12,7,11,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step389496 : Forces 13 101 14 [1,8,13,6,4,12,7,11,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step425659 : Forces 13 101 15 [1,8,0,6,4,12,7,11,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425660 : Forces 13 101 15 [1,8,14,6,4,12,7,11,13,0,3,2] [] Required := by
  refine collision 2 5 7 9 24 ?_
  decide +kernel

theorem step425661 : Forces 13 101 15 [1,8,0,6,4,12,7,11,13,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step389497 : Forces 13 101 14 [1,8,0,6,4,12,7,11,13,0,3,2] [] Required := by
  refine splitGap ?_ step425659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389498 : Forces 13 101 14 [1,8,0,6,4,12,7,11,0,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step321867 : Forces 13 101 13 [1,8,0,6,4,12,7,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step389495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389497⟩, step389498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389499 : Forces 13 101 14 [1,8,0,6,4,0,7,11,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step389500 : Forces 13 101 14 [1,8,13,6,4,0,7,11,12,0,3,2] [] Required := by
  refine collision 2 5 7 9 23 ?_
  decide +kernel

theorem step389501 : Forces 13 101 14 [1,8,0,6,4,13,7,11,12,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step389502 : Forces 13 101 14 [1,8,0,6,4,0,7,11,12,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step321868 : Forces 13 101 13 [1,8,0,6,4,0,7,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step389499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389500⟩, True.intro⟩, True.intro⟩, step389501⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389503 : Forces 13 101 14 [1,8,0,6,4,0,7,11,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step389504 : Forces 13 101 14 [1,8,13,6,4,0,7,11,0,12,3,2] [] Required := by
  refine priced 6 [(1,p 0x6494a04a4e4473143188)] ?_
  decide +kernel

theorem step389505 : Forces 13 101 14 [1,8,0,6,4,13,7,11,0,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step425662 : Forces 13 101 15 [1,8,0,6,4,0,7,11,13,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step425663 : Forces 13 101 15 [1,8,14,6,4,0,7,11,13,12,3,2] [] Required := by
  refine collision 1 4 8 11 28 ?_
  decide +kernel

theorem step425664 : Forces 13 101 15 [1,8,0,6,4,14,7,11,13,12,3,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step389506 : Forces 13 101 14 [1,8,0,6,4,0,7,11,13,12,3,2] [] Required := by
  refine splitGap ?_ step425662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425663⟩, True.intro⟩, True.intro⟩, step425664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321869 : Forces 13 101 13 [1,8,0,6,4,0,7,11,0,12,3,2] [] Required := by
  refine splitGap ?_ step389503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389504⟩, True.intro⟩, True.intro⟩, step389505⟩, True.intro⟩, True.intro⟩, step389506⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228372 : Forces 13 101 12 [1,8,0,6,4,0,7,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step321865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321866⟩, True.intro⟩, True.intro⟩, step321867⟩, True.intro⟩, True.intro⟩, step321868⟩, step321869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321870 : Forces 13 101 13 [1,8,0,6,4,0,7,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step321871 : Forces 13 101 13 [1,8,12,6,4,0,7,0,11,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step389507 : Forces 13 101 14 [1,8,0,6,4,12,7,0,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step389508 : Forces 13 101 14 [1,8,13,6,4,12,7,0,11,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step425665 : Forces 13 101 15 [1,8,0,6,4,12,7,13,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425666 : Forces 13 101 15 [1,8,14,6,4,12,7,13,11,0,3,2] [] Required := by
  refine collision 2 5 7 9 24 ?_
  decide +kernel

theorem step425667 : Forces 13 101 15 [1,8,0,6,4,12,7,13,11,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step389509 : Forces 13 101 14 [1,8,0,6,4,12,7,13,11,0,3,2] [] Required := by
  refine splitGap ?_ step425665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389510 : Forces 13 101 14 [1,8,0,6,4,12,7,0,11,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step321872 : Forces 13 101 13 [1,8,0,6,4,12,7,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step389507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389509⟩, True.intro⟩, step389510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389511 : Forces 13 101 14 [1,8,0,6,4,0,7,12,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step389512 : Forces 13 101 14 [1,8,13,6,4,0,7,12,11,0,3,2] [] Required := by
  refine collision 2 5 7 9 23 ?_
  decide +kernel

theorem step389513 : Forces 13 101 14 [1,8,0,6,4,13,7,12,11,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step425668 : Forces 13 101 15 [1,8,0,6,4,0,7,12,11,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step425669 : Forces 13 101 15 [1,8,14,6,4,0,7,12,11,13,3,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step425670 : Forces 13 101 15 [1,8,0,6,4,14,7,12,11,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step389514 : Forces 13 101 14 [1,8,0,6,4,0,7,12,11,13,3,2] [] Required := by
  refine splitGap ?_ step425668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425669⟩, True.intro⟩, True.intro⟩, step425670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321873 : Forces 13 101 13 [1,8,0,6,4,0,7,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step389511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389512⟩, True.intro⟩, True.intro⟩, step389513⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389515 : Forces 13 101 14 [1,8,0,6,4,0,7,0,11,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step389516 : Forces 13 101 14 [1,8,13,6,4,0,7,0,11,12,3,2] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step389517 : Forces 13 101 14 [1,8,0,6,4,13,7,0,11,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step425671 : Forces 13 101 15 [1,8,0,6,4,0,7,13,11,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step425672 : Forces 13 101 15 [1,8,14,6,4,0,7,13,11,12,3,2] [] Required := by
  refine collision 1 4 8 12 28 ?_
  decide +kernel

theorem step425673 : Forces 13 101 15 [1,8,0,6,4,14,7,13,11,12,3,2] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step389518 : Forces 13 101 14 [1,8,0,6,4,0,7,13,11,12,3,2] [] Required := by
  refine splitGap ?_ step425671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425672⟩, True.intro⟩, True.intro⟩, step425673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321874 : Forces 13 101 13 [1,8,0,6,4,0,7,0,11,12,3,2] [] Required := by
  refine splitGap ?_ step389515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389516⟩, True.intro⟩, True.intro⟩, step389517⟩, True.intro⟩, step389518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228373 : Forces 13 101 12 [1,8,0,6,4,0,7,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step321870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321871⟩, True.intro⟩, True.intro⟩, step321872⟩, True.intro⟩, step321873⟩, True.intro⟩, step321874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321875 : Forces 13 101 13 [1,8,0,6,4,0,7,0,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step321876 : Forces 13 101 13 [1,8,12,6,4,0,7,0,0,11,3,2] [] Required := by
  refine priced 6 [(1,p 0xca64a0e4473143188)] ?_
  decide +kernel

theorem step321877 : Forces 13 101 13 [1,8,0,6,4,12,7,0,0,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step389519 : Forces 13 101 14 [1,8,0,6,4,0,7,12,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step389520 : Forces 13 101 14 [1,8,13,6,4,0,7,12,0,11,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step442014 : Forces 13 101 16 [1,8,0,6,4,13,7,12,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step442015 : Forces 13 101 16 [1,8,15,6,4,13,7,12,0,11,3,2] [] Required := by
  refine collision 0 3 4 7 24 ?_
  decide +kernel

theorem step450835 : Forces 13 101 19 [1,8,0,6,4,13,7,12,15,11,3,2] [18] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450836 : Forces 13 101 19 [1,8,18,6,4,13,7,12,15,11,3,2] [] Required := by
  refine collision 1 3 8 10 26 ?_
  decide +kernel

theorem step450354 : Forces 13 101 18 [1,8,0,6,4,13,7,12,15,11,3,2] [] Required := by
  refine splitGap ?_ step450835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448565 : Forces 13 101 17 [1,8,0,6,4,13,7,12,15,11,3,2] [] Required := by
  refine advance 4 6 ?_ step450354
  decide +kernel

theorem step442016 : Forces 13 101 16 [1,8,0,6,4,13,7,12,15,11,3,2] [] Required := by
  refine advance 9 12 ?_ step448565
  decide +kernel

theorem step425674 : Forces 13 101 15 [1,8,0,6,4,13,7,12,0,11,3,2] [] Required := by
  refine splitGap ?_ step442014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389521 : Forces 13 101 14 [1,8,0,6,4,13,7,12,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step425674
  decide +kernel

theorem step442017 : Forces 13 101 16 [1,8,0,6,4,0,7,12,13,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step442018 : Forces 13 101 16 [1,8,15,6,4,0,7,12,13,11,3,2] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step442019 : Forces 13 101 16 [1,8,0,6,4,15,7,12,13,11,3,2] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step425675 : Forces 13 101 15 [1,8,0,6,4,0,7,12,13,11,3,2] [] Required := by
  refine splitGap ?_ step442017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442018⟩, True.intro⟩, True.intro⟩, step442019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389522 : Forces 13 101 14 [1,8,0,6,4,0,7,12,13,11,3,2] [] Required := by
  refine advance 9 11 ?_ step425675
  decide +kernel

theorem step321878 : Forces 13 101 13 [1,8,0,6,4,0,7,12,0,11,3,2] [] Required := by
  refine splitGap ?_ step389519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389520⟩, True.intro⟩, True.intro⟩, step389521⟩, True.intro⟩, True.intro⟩, step389522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389523 : Forces 13 101 14 [1,8,0,6,4,0,7,0,12,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step389524 : Forces 13 101 14 [1,8,13,6,4,0,7,0,12,11,3,2] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step389525 : Forces 13 101 14 [1,8,0,6,4,13,7,0,12,11,3,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step442020 : Forces 13 101 16 [1,8,0,6,4,0,7,13,12,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step442021 : Forces 13 101 16 [1,8,15,6,4,0,7,13,12,11,3,2] [] Required := by
  refine collision 1 3 8 10 23 ?_
  decide +kernel

theorem step442022 : Forces 13 101 16 [1,8,0,6,4,15,7,13,12,11,3,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step425676 : Forces 13 101 15 [1,8,0,6,4,0,7,13,12,11,3,2] [] Required := by
  refine splitGap ?_ step442020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442021⟩, True.intro⟩, True.intro⟩, step442022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389526 : Forces 13 101 14 [1,8,0,6,4,0,7,13,12,11,3,2] [] Required := by
  refine advance 9 11 ?_ step425676
  decide +kernel

theorem step321879 : Forces 13 101 13 [1,8,0,6,4,0,7,0,12,11,3,2] [] Required := by
  refine splitGap ?_ step389523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389524⟩, True.intro⟩, True.intro⟩, step389525⟩, True.intro⟩, step389526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228374 : Forces 13 101 12 [1,8,0,6,4,0,7,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step321875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321876⟩, True.intro⟩, True.intro⟩, step321877⟩, True.intro⟩, step321878⟩, step321879⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149746 : Forces 13 101 11 [1,8,0,6,4,0,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step228369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228370⟩, True.intro⟩, True.intro⟩, step228371⟩, True.intro⟩, step228372⟩, step228373⟩, step228374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87643 : Forces 13 101 10 [1,8,0,6,4,0,7,0,0,0,3,2] [] Required := by
  refine advance 3 5 ?_ step149746
  decide +kernel

theorem step42341 : Forces 13 101 9 [1,8,0,6,4,0,7,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87643
  decide +kernel

theorem step42342 : Forces 13 101 9 [1,0,8,6,4,0,7,0,0,0,3,2] [] Required := by
  refine priced 10002 [(490,p 0x32cb25a0e44831439881cc3162882),(686,p 0x32ca64a0e447314318818c3162882),(99,p 0xcae990838f18c5122082)] ?_
  decide +kernel

theorem step42343 : Forces 13 101 9 [1,0,0,6,4,8,7,0,0,0,3,2] [] Required := by
  refine priced 10001 [(255,p 0x32cb2620e290612828941079e3882),(63,p 0x32caa4a0e25061082884106962882),(733,p 0xcb299283884185922082),(414,p 0x65344841c38a1082),(605,p 0x55321080a1082)] ?_
  decide +kernel

theorem step42344 : Forces 13 101 9 [1,0,0,6,4,0,7,8,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x32c98940a49c89062883106962882),(1,p 0xa1082)] ?_
  decide +kernel

theorem step87644 : Forces 13 101 10 [1,0,0,6,4,0,7,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step87645 : Forces 13 101 10 [1,9,0,6,4,0,7,0,8,0,3,2] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step87646 : Forces 13 101 10 [1,0,9,6,4,0,7,0,8,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932520e4c8314398818c3162882),(1,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step87647 : Forces 13 101 10 [1,0,0,6,4,9,7,0,8,0,3,2] [] Required := by
  refine priced 5002 [(166,p 0x19314932620e290612828941079a3082),(379,p 0x64c52499283884185922082),(95,p 0x3262924c841c48a1082)] ?_
  decide +kernel

theorem step87648 : Forces 13 101 10 [1,0,0,6,4,0,7,9,8,0,3,2] [] Required := by
  refine priced 10000 [(909,p 0x19314918a40b51c99062883106962882),(455,p 0x48a1082)] ?_
  decide +kernel

theorem step87649 : Forces 13 101 10 [1,0,0,6,4,0,7,0,8,9,3,2] [] Required := by
  refine priced 10 [(1,p 0x5c941c78e62873105922082),(1,p 0x26420e3c631448a1082),(1,p 0x10840631838a1082)] ?_
  decide +kernel

theorem step42345 : Forces 13 101 9 [1,0,0,6,4,0,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step87644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87645⟩, step87646⟩, True.intro⟩, True.intro⟩, step87647⟩, True.intro⟩, step87648⟩, True.intro⟩, step87649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42346 : Forces 13 101 9 [1,0,0,6,4,0,7,0,0,8,3,2] [] Required := by
  refine priced 9998 [(571,p 0x1964b41c89062883106962882),(286,p 0x194c841c88e62873105922082),(143,p 0x194c841c78e628631058e1882),(1571,p 0x990840631838a1082)] ?_
  decide +kernel

theorem step19143 : Forces 13 101 8 [1,0,0,6,4,0,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step42340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42341⟩, step42342⟩, True.intro⟩, True.intro⟩, step42343⟩, True.intro⟩, step42344⟩, step42345⟩, step42346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42347 : Forces 13 101 9 [1,0,0,6,4,0,0,7,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282699062873105962882),(1,p 0x65925282688e62863104922082),(1,p 0x3299294113c631438e1882)] ?_
  decide +kernel

theorem step228375 : Forces 13 101 12 [1,8,0,6,4,0,0,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step228376 : Forces 13 101 12 [1,8,11,6,4,0,0,7,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x32c9294134473143188)] ?_
  decide +kernel

theorem step228377 : Forces 13 101 12 [1,8,0,6,4,11,0,7,0,0,3,2] [] Required := by
  refine priced 20 [(2,p 0x1964c4a0990730839441c834518828c2),(1,p 0x5c94a439ce)] ?_
  decide +kernel

theorem step321880 : Forces 13 101 13 [1,8,0,6,4,0,11,7,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step321881 : Forces 13 101 13 [1,8,12,6,4,0,11,7,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step321882 : Forces 13 101 13 [1,8,0,6,4,12,11,7,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1964c4a04a4e34518828c2),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step389527 : Forces 13 101 14 [1,8,0,6,4,0,11,7,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step389528 : Forces 13 101 14 [1,8,13,6,4,0,11,7,12,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step389529 : Forces 13 101 14 [1,8,0,6,4,13,11,7,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step389530 : Forces 13 101 14 [1,8,0,6,4,0,11,7,12,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step321883 : Forces 13 101 13 [1,8,0,6,4,0,11,7,12,0,3,2] [] Required := by
  refine splitGap ?_ step389527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389528⟩, True.intro⟩, True.intro⟩, step389529⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389531 : Forces 13 101 14 [1,8,0,6,4,0,11,7,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step389532 : Forces 13 101 14 [1,8,13,6,4,0,11,7,0,12,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98940949c89062873103186)] ?_
  decide +kernel

theorem step389533 : Forces 13 101 14 [1,8,0,6,4,13,11,7,0,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step425677 : Forces 13 101 15 [1,8,0,6,4,0,11,7,13,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step425678 : Forces 13 101 15 [1,8,14,6,4,0,11,7,13,12,3,2] [] Required := by
  refine collision 1 4 8 11 28 ?_
  decide +kernel

theorem step425679 : Forces 13 101 15 [1,8,0,6,4,14,11,7,13,12,3,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step389534 : Forces 13 101 14 [1,8,0,6,4,0,11,7,13,12,3,2] [] Required := by
  refine splitGap ?_ step425677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425678⟩, True.intro⟩, True.intro⟩, step425679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321884 : Forces 13 101 13 [1,8,0,6,4,0,11,7,0,12,3,2] [] Required := by
  refine splitGap ?_ step389531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389532⟩, True.intro⟩, True.intro⟩, step389533⟩, True.intro⟩, True.intro⟩, step389534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228378 : Forces 13 101 12 [1,8,0,6,4,0,11,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step321880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321881⟩, True.intro⟩, True.intro⟩, step321882⟩, True.intro⟩, True.intro⟩, step321883⟩, step321884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228379 : Forces 13 101 12 [1,8,0,6,4,0,0,7,11,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x19314918a4154c8314418834518828c2),(527,p 0x19314918a41344831439882c518828c2)] ?_
  decide +kernel

theorem step321885 : Forces 13 101 13 [1,8,0,6,4,0,0,7,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step321886 : Forces 13 101 13 [1,8,12,6,4,0,0,7,0,11,3,2] [] Required := by
  refine priced 9 [(1,p 0x192d282689062873103186)] ?_
  decide +kernel

theorem step321887 : Forces 13 101 13 [1,8,0,6,4,12,0,7,0,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step389535 : Forces 13 101 14 [1,8,0,6,4,0,12,7,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step389536 : Forces 13 101 14 [1,8,13,6,4,0,12,7,0,11,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step389537 : Forces 13 101 14 [1,8,0,6,4,13,12,7,0,11,3,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a04a4e34518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step389538 : Forces 13 101 14 [1,8,0,6,4,0,12,7,13,11,3,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step321888 : Forces 13 101 13 [1,8,0,6,4,0,12,7,0,11,3,2] [] Required := by
  refine splitGap ?_ step389535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389536⟩, True.intro⟩, True.intro⟩, step389537⟩, True.intro⟩, True.intro⟩, step389538⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321889 : Forces 13 101 13 [1,8,0,6,4,0,0,7,12,11,3,2] [] Required := by
  refine priced 10 [(1,p 0x13448314398834518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step228380 : Forces 13 101 12 [1,8,0,6,4,0,0,7,0,11,3,2] [] Required := by
  refine splitGap ?_ step321885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321886⟩, True.intro⟩, True.intro⟩, step321887⟩, step321888⟩, True.intro⟩, step321889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149747 : Forces 13 101 11 [1,8,0,6,4,0,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step228375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228376⟩, True.intro⟩, True.intro⟩, step228377⟩, step228378⟩, True.intro⟩, step228379⟩, step228380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87650 : Forces 13 101 10 [1,8,0,6,4,0,0,7,0,0,3,2] [] Required := by
  refine advance 3 5 ?_ step149747
  decide +kernel

theorem step42348 : Forces 13 101 9 [1,8,0,6,4,0,0,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87650
  decide +kernel

theorem step42349 : Forces 13 101 9 [1,0,8,6,4,0,0,7,0,0,3,2] [] Required := by
  refine priced 10001 [(64,p 0x32c9894174c8314418820c3162882),(385,p 0x32c989417448314398818c3162882),(64,p 0x32c989415448314398818c3162882),(705,p 0x32c929413447314318818c3162882),(64,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step42350 : Forces 13 101 9 [1,0,0,6,4,8,0,7,0,0,3,2] [] Required := by
  refine priced 10005 [(108,p 0x32c9894192ce612728939069a3082),(860,p 0x32c98941320e61072883906962882),(107,p 0xcaa4a5044739838a1082),(108,p 0x324a521ce70a1082)] ?_
  decide +kernel

theorem step42351 : Forces 13 101 9 [1,0,0,6,4,0,8,7,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x32c98940a49c89062883106962882),(1,p 0xa1082)] ?_
  decide +kernel

theorem step42352 : Forces 13 101 9 [1,0,0,6,4,0,0,7,8,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step42353 : Forces 13 101 9 [1,0,0,6,4,0,0,7,0,8,3,2] [] Required := by
  refine priced 9998 [(303,p 0x1931282a89062883106962882),(424,p 0x1931282689062883106962882),(91,p 0x1931282688e62863105962882),(121,p 0x1931282688e62863105922082),(91,p 0x1931282678c62863105922082),(425,p 0x4a5244631838a1082),(666,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step19144 : Forces 13 101 8 [1,0,0,6,4,0,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step42347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42348⟩, step42349⟩, True.intro⟩, True.intro⟩, step42350⟩, step42351⟩, True.intro⟩, step42352⟩, step42353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42354 : Forces 13 101 9 [1,0,0,6,4,0,0,0,7,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca699062873105962882),(1,p 0x64c5249a688e62863104922082),(1,p 0x62944d13c631438e1882)] ?_
  decide +kernel

theorem step228381 : Forces 13 101 12 [1,8,0,6,4,0,0,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step228382 : Forces 13 101 12 [1,8,11,6,4,0,0,0,7,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x3262926534c83143988),(666,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step321890 : Forces 13 101 13 [1,8,0,6,4,11,0,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step321891 : Forces 13 101 13 [1,8,12,6,4,11,0,0,7,0,3,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step389539 : Forces 13 101 14 [1,8,0,6,4,11,12,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step389540 : Forces 13 101 14 [1,8,13,6,4,11,12,0,7,0,3,2] [] Required := by
  refine collision 2 5 5 7 23 ?_
  decide +kernel

theorem step425680 : Forces 13 101 15 [1,8,0,6,4,11,12,13,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425681 : Forces 13 101 15 [1,8,14,6,4,11,12,13,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step425682 : Forces 13 101 15 [1,8,0,6,4,11,12,13,7,14,3,2] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step389541 : Forces 13 101 14 [1,8,0,6,4,11,12,13,7,0,3,2] [] Required := by
  refine splitGap ?_ step425680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389542 : Forces 13 101 14 [1,8,0,6,4,11,12,0,7,13,3,2] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step321892 : Forces 13 101 13 [1,8,0,6,4,11,12,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step389539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389541⟩, True.intro⟩, step389542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389543 : Forces 13 101 14 [1,8,0,6,4,11,0,12,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step389544 : Forces 13 101 14 [1,8,13,6,4,11,0,12,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step425683 : Forces 13 101 15 [1,8,0,6,4,11,13,12,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425684 : Forces 13 101 15 [1,8,14,6,4,11,13,12,7,0,3,2] [] Required := by
  refine collision 1 5 6 9 32 ?_
  decide +kernel

theorem step425685 : Forces 13 101 15 [1,8,0,6,4,11,13,12,7,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step389545 : Forces 13 101 14 [1,8,0,6,4,11,13,12,7,0,3,2] [] Required := by
  refine splitGap ?_ step425683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389546 : Forces 13 101 14 [1,8,0,6,4,11,0,12,7,13,3,2] [] Required := by
  refine priced 10 [(1,p 0x990730839439c834518828c2)] ?_
  decide +kernel

theorem step321893 : Forces 13 101 13 [1,8,0,6,4,11,0,12,7,0,3,2] [] Required := by
  refine splitGap ?_ step389543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389544⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389545⟩, True.intro⟩, True.intro⟩, step389546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321894 : Forces 13 101 13 [1,8,0,6,4,11,0,0,7,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step228383 : Forces 13 101 12 [1,8,0,6,4,11,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step321890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321891⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321892⟩, step321893⟩, True.intro⟩, step321894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321895 : Forces 13 101 13 [1,8,0,6,4,0,11,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step321896 : Forces 13 101 13 [1,8,12,6,4,0,11,0,7,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step389547 : Forces 13 101 14 [1,8,0,6,4,12,11,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step389548 : Forces 13 101 14 [1,8,13,6,4,12,11,0,7,0,3,2] [] Required := by
  refine collision 2 5 5 7 23 ?_
  decide +kernel

theorem step425686 : Forces 13 101 15 [1,8,0,6,4,12,11,13,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425687 : Forces 13 101 15 [1,8,14,6,4,12,11,13,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step425688 : Forces 13 101 15 [1,8,0,6,4,12,11,13,7,14,3,2] [] Required := by
  refine collision 6 8 8 11 24 ?_
  decide +kernel

theorem step389549 : Forces 13 101 14 [1,8,0,6,4,12,11,13,7,0,3,2] [] Required := by
  refine splitGap ?_ step425686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425687⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389550 : Forces 13 101 14 [1,8,0,6,4,12,11,0,7,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step321897 : Forces 13 101 13 [1,8,0,6,4,12,11,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step389547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389549⟩, True.intro⟩, step389550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389551 : Forces 13 101 14 [1,8,0,6,4,0,11,12,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step389552 : Forces 13 101 14 [1,8,13,6,4,0,11,12,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step389553 : Forces 13 101 14 [1,8,0,6,4,13,11,12,7,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step389554 : Forces 13 101 14 [1,8,0,6,4,0,11,12,7,13,3,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step321898 : Forces 13 101 13 [1,8,0,6,4,0,11,12,7,0,3,2] [] Required := by
  refine splitGap ?_ step389551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389552⟩, True.intro⟩, True.intro⟩, step389553⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389555 : Forces 13 101 14 [1,8,0,6,4,0,11,0,7,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step389556 : Forces 13 101 14 [1,8,13,6,4,0,11,0,7,12,3,2] [] Required := by
  refine collision 0 3 8 11 22 ?_
  decide +kernel

theorem step389557 : Forces 13 101 14 [1,8,0,6,4,13,11,0,7,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step389558 : Forces 13 101 14 [1,8,0,6,4,0,11,13,7,12,3,2] [] Required := by
  refine collision 6 8 8 12 24 ?_
  decide +kernel

theorem step321899 : Forces 13 101 13 [1,8,0,6,4,0,11,0,7,12,3,2] [] Required := by
  refine splitGap ?_ step389555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389556⟩, True.intro⟩, True.intro⟩, step389557⟩, True.intro⟩, step389558⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228384 : Forces 13 101 12 [1,8,0,6,4,0,11,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step321895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321896⟩, True.intro⟩, True.intro⟩, step321897⟩, True.intro⟩, step321898⟩, True.intro⟩, step321899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321900 : Forces 13 101 13 [1,8,0,6,4,0,0,11,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step321901 : Forces 13 101 13 [1,8,12,6,4,0,0,11,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step389559 : Forces 13 101 14 [1,8,0,6,4,12,0,11,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step389560 : Forces 13 101 14 [1,8,13,6,4,12,0,11,7,0,3,2] [] Required := by
  refine collision 0 3 3 6 22 ?_
  decide +kernel

theorem step425689 : Forces 13 101 15 [1,8,0,6,4,12,13,11,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425690 : Forces 13 101 15 [1,8,14,6,4,12,13,11,7,0,3,2] [] Required := by
  refine collision 2 5 6 8 24 ?_
  decide +kernel

theorem step425691 : Forces 13 101 15 [1,8,0,6,4,12,13,11,7,14,3,2] [] Required := by
  refine collision 6 8 8 11 24 ?_
  decide +kernel

theorem step389561 : Forces 13 101 14 [1,8,0,6,4,12,13,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step425689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425690⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389562 : Forces 13 101 14 [1,8,0,6,4,12,0,11,7,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step321902 : Forces 13 101 13 [1,8,0,6,4,12,0,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step389559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389560⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389561⟩, True.intro⟩, True.intro⟩, step389562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389563 : Forces 13 101 14 [1,8,0,6,4,0,12,11,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step389564 : Forces 13 101 14 [1,8,13,6,4,0,12,11,7,0,3,2] [] Required := by
  refine collision 2 5 6 8 23 ?_
  decide +kernel

theorem step389565 : Forces 13 101 14 [1,8,0,6,4,13,12,11,7,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step389566 : Forces 13 101 14 [1,8,0,6,4,0,12,11,7,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step321903 : Forces 13 101 13 [1,8,0,6,4,0,12,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step389563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389564⟩, True.intro⟩, True.intro⟩, step389565⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321904 : Forces 13 101 13 [1,8,0,6,4,0,0,11,7,12,3,2] [] Required := by
  refine priced 9 [(1,p 0x1344731439882c518828c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step228385 : Forces 13 101 12 [1,8,0,6,4,0,0,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step321900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321901⟩, True.intro⟩, True.intro⟩, step321902⟩, step321903⟩, True.intro⟩, True.intro⟩, step321904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228386 : Forces 13 101 12 [1,8,0,6,4,0,0,0,7,11,3,2] [] Required := by
  refine priced 10 [(1,p 0x653447314398834518828c2),(2,p 0x89e318c)] ?_
  decide +kernel

theorem step149748 : Forces 13 101 11 [1,8,0,6,4,0,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step228381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228382⟩, True.intro⟩, True.intro⟩, step228383⟩, step228384⟩, step228385⟩, True.intro⟩, step228386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87651 : Forces 13 101 10 [1,8,0,6,4,0,0,0,7,0,3,2] [] Required := by
  refine advance 3 5 ?_ step149748
  decide +kernel

theorem step42355 : Forces 13 101 9 [1,8,0,6,4,0,0,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87651
  decide +kernel

theorem step42356 : Forces 13 101 9 [1,0,8,6,4,0,0,0,7,0,3,2] [] Required := by
  refine priced 50 [(1,p 0x3262926534c8314398818c31a3082),(2,p 0x3262926534c8314398818c3162882),(1,p 0x193149329a6398a1cc4162882),(2,p 0x1931492a99e398a18c4162882)] ?_
  decide +kernel

theorem step42357 : Forces 13 101 9 [1,0,0,6,4,8,0,0,7,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x32629265324e61072873906962882),(1,p 0x52941ce70a1082)] ?_
  decide +kernel

theorem step87652 : Forces 13 101 10 [1,0,0,6,4,0,8,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step87653 : Forces 13 101 10 [1,9,0,6,4,0,8,0,7,0,3,2] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step87654 : Forces 13 101 10 [1,0,9,6,4,0,8,0,7,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932520e4c8314398818c3162882),(1,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step87655 : Forces 13 101 10 [1,0,0,6,4,9,8,0,7,0,3,2] [] Required := by
  refine priced 5002 [(166,p 0x19314932620e290612828941079a3082),(379,p 0x64c52499283884185922082),(95,p 0x3262924c841c48a1082)] ?_
  decide +kernel

theorem step87656 : Forces 13 101 10 [1,0,0,6,4,0,8,9,7,0,3,2] [] Required := by
  refine priced 10000 [(909,p 0x19314918a40b51c99062883106962882),(455,p 0x48a1082)] ?_
  decide +kernel

theorem step87657 : Forces 13 101 10 [1,0,0,6,4,0,8,0,7,9,3,2] [] Required := by
  refine priced 10 [(1,p 0x5c941c78e62873105922082),(1,p 0x26420e3c631448a1082),(1,p 0x10840631838a1082)] ?_
  decide +kernel

theorem step42358 : Forces 13 101 9 [1,0,0,6,4,0,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step87652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87653⟩, step87654⟩, True.intro⟩, True.intro⟩, step87655⟩, True.intro⟩, step87656⟩, True.intro⟩, step87657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42359 : Forces 13 101 9 [1,0,0,6,4,0,0,8,7,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step42360 : Forces 13 101 9 [1,0,0,6,4,0,0,0,7,8,3,2] [] Required := by
  refine priced 10000 [(789,p 0xca688e62873106962882),(264,p 0x9a278e628731058e1882),(789,p 0x4d134631438a1082),(526,p 0x44f18c60a1082)] ?_
  decide +kernel

theorem step19145 : Forces 13 101 8 [1,0,0,6,4,0,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step42354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42355⟩, step42356⟩, True.intro⟩, True.intro⟩, step42357⟩, step42358⟩, step42359⟩, True.intro⟩, step42360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19146 : Forces 13 101 8 [1,0,0,6,4,0,0,0,0,7,3,2] [] Required := by
  refine collision 3 5 9 11 10 ?_
  decide +kernel

theorem step19147 : Forces 13 101 8 [1,0,0,0,4,6,0,0,0,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc20e51e5962882),(1,p 0xcb29a641cc1ce51a4922082),(1,p 0x6534d11ce61638e1882)] ?_
  decide +kernel

end Pure13L101
